module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(32739/50000)), ((21139/200000),(290301/500000)), ((478257/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((478257/1000000),(881577/1000000)), ((465083/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((54019/200000),(788577/1000000)), ((5989/31250),(20851/31250)), ((21133/200000),(290259/500000)), ((213563/500000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(121213/200000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(955522099/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(40118268801/50000000000)⟩, ⟨areaIndex (1,4,9),false,(424824300497/500000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(43856567547/50000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(6143432453/50000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(478257/1000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955522099/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (40118268801/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (424824300497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43856567547/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (6143432453/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (478257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation6 : Relation := .six 0 8 1 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 3 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 8 1 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 2 4 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 7 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,5,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,8,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (4,5,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,5,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,5,9) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (4,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 0 3 4 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 8 1 3 4 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 8 0 2 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 9 2 3 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (2,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (2,4,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation48 : Relation := .fan (0,8,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (1,3,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 3 2 5 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 8 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 19],⟨areaIndex (2,3,8),false,(769523/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 30, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 30, 35, 34, 4],⟨areaIndex (2,4,9),true,(25531/250000)⟩⟩, .regular ⟨.polynomial 3,[35, 30, 34, 32, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 16, 43, 23, 4],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 17, 33, 24, 5],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 55, 30, 64, 48, 56, 11],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 7,[26, 4, 19, 44, 25, 37, 8],⟨areaIndex (3,8,9),true,(111563/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 35, 28, 53, 49, 2, 7],⟨areaIndex (1,5,7),true,(8189/62500)⟩⟩, .regular ⟨.polynomial 9,[39, 27, 34, 33, 6, 28, 11],⟨areaIndex (4,8,9),true,(59279/500000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 27, 63, 50, 70, 33, 16],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 60, 30],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (4,8,9),true,(59279/500000)⟩,
   ⟨areaIndex (1,5,7),true,(8189/62500)⟩, ⟨areaIndex (3,8,9),true,(111563/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(25531/250000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(769523/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[18, 7, 31],⟨areaIndex (1,3,8),false,(39301/50000)⟩⟩, .regular ⟨.polynomial 13,[9, 39, 26],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 6, 26],⟨areaIndex (3,5,9),true,(297563/1000000)⟩⟩, .regular ⟨.polynomial 15,[31, 5, 27],⟨areaIndex (4,5,9),true,(152279/500000)⟩⟩,
   .regular ⟨.polynomial 16,[48],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(347721/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (4,5,9),false,(708777/1000000)⟩⟩, .regular ⟨.polynomial 18,[70],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 19,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[57],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[33, 58, 75, 79, 73, 53, 45],⟨areaIndex (4,7,8),true,(112721/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(112721/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(708777/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(347721/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(152279/500000)⟩,
   ⟨areaIndex (3,5,9),true,(297563/1000000)⟩, ⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (1,3,8),false,(39301/50000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[32, 40, 73, 74, 83, 64, 15],⟨areaIndex (1,7,8),true,(97557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[33, 41, 74, 75, 77, 48, 45],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[33, 41, 73, 15, 88, 72, 70],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 1, 2, 68, 71, 60, 52],⟨areaIndex (2,7,9),true,(115007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[31, 39, 66, 3, 71, 50, 49],⟨areaIndex (3,4,7),true,(57279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 48, 23, 63, 91, 90, 89],⟨areaIndex (0,1,8),true,(115793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 49, 24, 64, 9],⟨areaIndex (2,3,8),false,(702849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 50, 25, 65, 68, 32],⟨areaIndex (2,4,8),false,(167159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 6, 59, 67, 94, 93, 2],⟨areaIndex (0,1,7),true,(120627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 7, 60, 68, 69, 27],⟨areaIndex (2,5,7),true,(13317/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[35, 51, 0, 65, 13, 58],⟨areaIndex (3,5,7),false,(690471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[36, 52, 1, 66, 68, 56, 20],⟨areaIndex (3,7,9),true,(114579/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(114579/1000000)⟩, ⟨areaIndex (3,5,7),false,(690471/1000000)⟩, ⟨areaIndex (2,5,7),true,(13317/125000)⟩,
   ⟨areaIndex (0,1,7),true,(120627/1000000)⟩, ⟨areaIndex (2,4,8),false,(167159/250000)⟩, ⟨areaIndex (2,3,8),false,(702849/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(115793/1000000)⟩, ⟨areaIndex (3,4,7),true,(57279/500000)⟩, ⟨areaIndex (2,7,9),true,(115007/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (1,7,8),true,(97557/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[37, 53, 2, 67, 37],⟨areaIndex (4,5,7),false,(682041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[38, 53, 31, 67, 20, 19],⟨areaIndex (2,8,9),false,(572977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[39, 54, 32, 68, 15, 16],⟨areaIndex (3,4,8),false,(267419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[40, 55, 33, 69, 72, 60, 24],⟨areaIndex (3,8,9),true,(157739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[8, 16, 67, 71, 72, 34],⟨areaIndex (2,5,7),true,(111987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[9, 17, 68, 72, 18, 2],⟨areaIndex (3,4,7),false,(258073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 53, 14, 69, 22, 91, 90],⟨areaIndex (0,5,7),true,(153379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[8, 57, 17, 62, 104, 103, 10],⟨areaIndex (0,1,8),true,(121773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 58, 20, 60, 101, 24, 100],⟨areaIndex (0,2,8),true,(11017/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 59, 21, 61, 23, 3],⟨areaIndex (3,4,8),false,(257741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[27, 58, 36, 62, 47, 43],⟨areaIndex (2,4,8),false,(636831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[28, 59, 37, 63, 79, 33],⟨areaIndex (2,5,8),true,(129273/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(129273/1000000)⟩, ⟨areaIndex (2,4,8),false,(636831/1000000)⟩, ⟨areaIndex (3,4,8),false,(257741/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(11017/62500)⟩, ⟨areaIndex (0,1,8),true,(121773/1000000)⟩, ⟨areaIndex (0,5,7),true,(153379/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(258073/1000000)⟩, ⟨areaIndex (2,5,7),true,(111987/1000000)⟩, ⟨areaIndex (3,8,9),true,(157739/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(267419/1000000)⟩, ⟨areaIndex (2,8,9),false,(572977/1000000)⟩, ⟨areaIndex (4,5,7),false,(682041/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 21,[23, 62],⟨areaIndex (1,3,5),true,(697407/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 101, 90],⟨areaIndex (0,1,3),true,(306627/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 97, 63],⟨areaIndex (0,5,9),true,(339379/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 91, 82],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[93, 92, 23],⟨areaIndex (1,3,4),true,(150279/500000)⟩⟩, .regular ⟨.polynomial 26,[84, 80, 29],⟨areaIndex (2,4,8),true,(298721/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 26, 67],⟨areaIndex (2,5,9),true,(159997/500000)⟩⟩, .regular ⟨.polynomial 28,[82, 27, 66],⟨areaIndex (2,8,9),true,(301007/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[75, 30, 70],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 30,[76, 17, 69],⟨areaIndex (3,5,9),true,(343739/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[74, 34, 72],⟨areaIndex (4,5,7),true,(298721/1000000)⟩⟩, .regular ⟨.polynomial 32,[121, 91, 39, 7, 68],⟨areaIndex (1,2,5),true,(167729/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(167729/1000000)⟩, ⟨areaIndex (4,5,7),true,(298721/1000000)⟩, ⟨areaIndex (3,5,9),true,(343739/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(301007/1000000)⟩, ⟨areaIndex (2,5,9),true,(159997/500000)⟩,
   ⟨areaIndex (2,4,8),true,(298721/1000000)⟩, ⟨areaIndex (1,3,4),true,(150279/500000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(339379/1000000)⟩, ⟨areaIndex (0,1,3),true,(306627/1000000)⟩, ⟨areaIndex (1,3,5),true,(697407/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[117, 87, 15, 91, 13],⟨areaIndex (0,2,7),true,(2987/31250)⟩⟩, .regular ⟨.polynomial 34,[9, 94, 105, 98, 44],⟨areaIndex (1,2,3),true,(63379/500000)⟩⟩,
   .regular ⟨.polynomial 2,[99, 7, 95, 94, 41],⟨areaIndex (2,4,9),true,(5647/50000)⟩⟩, .regular ⟨.polynomial 3,[95, 90, 94, 15, 16],⟨areaIndex (2,5,7),true,(120227/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 7, 105, 100, 70],⟨areaIndex (2,3,7),true,(103753/1000000)⟩⟩, .regular ⟨.polynomial 36,[97, 77, 10, 81, 46],⟨areaIndex (2,5,8),true,(16631/125000)⟩⟩,
   .regular ⟨.polynomial 37,[107, 7, 106, 9, 24],⟨areaIndex (1,5,7),true,(108111/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 40, 12, 108, 100, 0, 46],⟨areaIndex (1,7,9),true,(3907/40000)⟩⟩,
   .regular ⟨.polynomial 39,[122, 2, 90, 48, 118, 104, 69],⟨areaIndex (0,3,8),true,(121187/1000000)⟩⟩, .regular ⟨.polynomial 9,[15, 11, 13, 93, 6, 88, 48],⟨areaIndex (4,8,9),true,(31131/200000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 11, 58, 110, 130, 41, 76],⟨areaIndex (0,4,7),true,(4103/31250)⟩⟩, .regular ⟨.polynomial 40,[18, 85, 111, 90, 112, 87, 29],⟨areaIndex (1,5,8),true,(175337/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(175337/1000000)⟩, ⟨areaIndex (0,4,7),true,(4103/31250)⟩, ⟨areaIndex (4,8,9),true,(31131/200000)⟩,
   ⟨areaIndex (0,3,8),true,(121187/1000000)⟩, ⟨areaIndex (1,7,9),true,(3907/40000)⟩, ⟨areaIndex (1,5,7),true,(108111/500000)⟩,
   ⟨areaIndex (2,5,8),true,(16631/125000)⟩, ⟨areaIndex (2,3,7),true,(103753/1000000)⟩, ⟨areaIndex (2,5,7),true,(120227/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(5647/50000)⟩, ⟨areaIndex (1,2,3),true,(63379/500000)⟩, ⟨areaIndex (0,2,7),true,(2987/31250)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[129, 86, 123, 99, 52, 48, 73],⟨areaIndex (0,7,8),true,(57779/500000)⟩⟩, .regular ⟨.polynomial 42,[110, 86, 97, 45, 105, 37, 52],⟨areaIndex (4,7,9),true,(55803/500000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 123, 93],⟨areaIndex (0,3,5),true,(307187/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 122, 86],⟨areaIndex (0,8,9),true,(150779/500000)⟩⟩,
   .regular ⟨.polynomial 12,[82, 4, 95],⟨areaIndex (1,3,8),false,(360917/500000)⟩⟩, .regular ⟨.polynomial 44,[56, 11, 96],⟨areaIndex (2,3,8),false,(85119/125000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 105, 52],⟨areaIndex (2,3,8),true,(156023/500000)⟩⟩, .regular ⟨.polynomial 46,[80, 110, 15],⟨areaIndex (4,5,7),false,(13367/20000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 52, 93],⟨areaIndex (2,5,9),true,(164117/500000)⟩⟩, .regular ⟨.polynomial 15,[97, 11, 93],⟨areaIndex (4,5,9),true,(68331/200000)⟩⟩,
   .regular ⟨.polynomial 17,[0],⟨areaIndex (2,5,9),false,(131669/200000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(335883/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(335883/500000)⟩, ⟨areaIndex (2,5,9),false,(131669/200000)⟩, ⟨areaIndex (4,5,9),true,(68331/200000)⟩,
   ⟨areaIndex (2,5,9),true,(164117/500000)⟩, ⟨areaIndex (4,5,7),false,(13367/20000)⟩, ⟨areaIndex (2,3,8),true,(156023/500000)⟩,
   ⟨areaIndex (2,3,8),false,(85119/125000)⟩, ⟨areaIndex (1,3,8),false,(360917/500000)⟩, ⟨areaIndex (0,8,9),true,(150779/500000)⟩,
   ⟨areaIndex (0,3,5),true,(307187/1000000)⟩, ⟨areaIndex (4,7,9),true,(55803/500000)⟩, ⟨areaIndex (0,7,8),true,(57779/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 47 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [28, 37] ⟨areaIndex (2,4,9),true,(56813/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[95, 20, 137, 24, 135, 31, 107],⟨areaIndex (4,7,8),true,(28703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[94, 102, 135, 136, 53, 126, 19],⟨areaIndex (1,7,8),true,(2777/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[95, 103, 136, 137, 139, 58, 30],⟨areaIndex (3,7,8),true,(120549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[95, 14, 135, 17, 150, 36, 132],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 1, 2, 130, 133, 122, 33],⟨areaIndex (2,7,9),true,(119799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[94, 16, 22, 130, 46, 140, 14],⟨areaIndex (0,7,8),true,(119607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[94, 102, 23, 4, 38, 113, 112],⟨areaIndex (3,4,7),true,(117057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[71, 111, 26, 13, 154, 42, 152],⟨areaIndex (0,1,8),true,(7771/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[15, 5, 120, 28, 155, 43, 0],⟨areaIndex (0,1,7),true,(2539/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[16, 6, 121, 29, 34, 45, 22],⟨areaIndex (1,5,7),true,(60307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[96, 36, 31, 126, 74, 119],⟨areaIndex (3,5,7),false,(674941/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(674941/1000000)⟩, ⟨areaIndex (1,5,7),true,(60307/250000)⟩, ⟨areaIndex (0,1,7),true,(2539/20000)⟩,
   ⟨areaIndex (0,1,8),true,(7771/62500)⟩, ⟨areaIndex (3,4,7),true,(117057/1000000)⟩, ⟨areaIndex (0,7,8),true,(119607/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119799/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,8),true,(120549/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2777/25000)⟩, ⟨areaIndex (4,7,8),true,(28703/250000)⟩, ⟨areaIndex (2,4,9),true,(56813/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[97, 37, 32, 127, 129, 117, 38],⟨areaIndex (3,7,9),true,(119451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[98, 113, 31, 43, 80, 14],⟨areaIndex (2,8,9),false,(535719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[99, 114, 32, 44, 131, 119, 40],⟨areaIndex (3,8,9),true,(88981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[52, 13, 126, 130, 131, 33],⟨areaIndex (2,5,7),true,(60389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[53, 14, 127, 131, 77, 54],⟨areaIndex (3,4,7),false,(127133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 112, 11, 128, 81, 150, 50],⟨areaIndex (0,5,7),true,(8403/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 116, 14, 121, 52, 162, 8],⟨areaIndex (0,1,8),true,(127113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[23, 117, 17, 119, 81, 2],⟨areaIndex (3,4,8),false,(128111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[20, 116, 34, 120, 161, 84, 159],⟨areaIndex (0,2,8),true,(189433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[21, 117, 35, 121, 106, 20],⟨areaIndex (2,4,8),false,(310877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[22, 118, 36, 122, 89, 23],⟨areaIndex (2,8,9),false,(20737/40000)⟩⟩, .regular ⟨.polynomial 21,[20, 121],⟨areaIndex (1,3,5),true,(71093/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(71093/100000)⟩, ⟨areaIndex (2,8,9),false,(20737/40000)⟩, ⟨areaIndex (2,4,8),false,(310877/500000)⟩,
   ⟨areaIndex (0,2,8),true,(189433/1000000)⟩, ⟨areaIndex (3,4,8),false,(128111/500000)⟩, ⟨areaIndex (0,1,8),true,(127113/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(8403/50000)⟩, ⟨areaIndex (3,4,7),false,(127133/500000)⟩, ⟨areaIndex (2,5,7),true,(60389/500000)⟩,
   ⟨areaIndex (3,8,9),true,(88981/500000)⟩, ⟨areaIndex (2,8,9),false,(535719/1000000)⟩, ⟨areaIndex (3,7,9),true,(119451/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[14, 160, 149],⟨areaIndex (0,1,3),true,(6259/20000)⟩⟩, .regular ⟨.polynomial 23,[7, 156, 122],⟨areaIndex (0,5,9),true,(17703/50000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 157, 121],⟨areaIndex (0,8,9),true,(305607/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 151, 142],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 25,[153, 152, 20],⟨areaIndex (1,3,4),true,(303057/1000000)⟩⟩, .regular ⟨.polynomial 49,[119, 154, 18],⟨areaIndex (3,5,7),false,(655943/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[145, 141, 28],⟨areaIndex (2,4,8),true,(75203/250000)⟩⟩, .regular ⟨.polynomial 27,[15, 25, 128],⟨areaIndex (2,5,9),true,(333577/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[143, 26, 127],⟨areaIndex (2,8,9),true,(305799/1000000)⟩⟩, .regular ⟨.polynomial 29,[136, 29, 131],⟨areaIndex (3,5,7),true,(306549/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[137, 19, 130],⟨areaIndex (3,5,9),true,(181981/500000)⟩⟩, .regular ⟨.polynomial 31,[135, 33, 133],⟨areaIndex (4,5,7),true,(75203/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(75203/250000)⟩, ⟨areaIndex (3,5,9),true,(181981/500000)⟩, ⟨areaIndex (3,5,7),true,(306549/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(305799/1000000)⟩, ⟨areaIndex (2,5,9),true,(333577/1000000)⟩, ⟨areaIndex (2,4,8),true,(75203/250000)⟩,
   ⟨areaIndex (3,5,7),false,(655943/1000000)⟩, ⟨areaIndex (1,3,4),true,(303057/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,8,9),true,(305607/1000000)⟩, ⟨areaIndex (0,5,9),true,(17703/50000)⟩, ⟨areaIndex (0,1,3),true,(6259/20000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[182, 152, 100, 8, 129],⟨areaIndex (1,2,5),true,(84193/500000)⟩⟩, .regular ⟨.polynomial 33,[178, 148, 16, 152, 15],⟨areaIndex (0,2,7),true,(9987/100000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 155, 166, 159, 105],⟨areaIndex (1,2,3),true,(127389/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 147, 48, 10, 129],⟨areaIndex (0,3,4),true,(30853/250000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 6, 165, 160, 130],⟨areaIndex (2,3,7),true,(104621/1000000)⟩⟩, .regular ⟨.polynomial 36,[157, 137, 9, 141, 41],⟨areaIndex (2,5,8),true,(71129/500000)⟩⟩,
   .regular ⟨.polynomial 51,[140, 3, 153, 18, 0, 167, 49],⟨areaIndex (2,5,7),true,(1974/15625)⟩⟩, .regular ⟨.polynomial 38,[8, 38, 11, 168, 160, 32, 106],⟨areaIndex (1,7,9),true,(104977/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 2, 150, 108, 178, 164, 129],⟨areaIndex (0,3,8),true,(122559/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 9, 54, 169, 189, 37, 135],⟨areaIndex (0,4,7),true,(3373/25000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 15, 14, 152, 163, 146, 109],⟨areaIndex (4,8,9),true,(164449/1000000)⟩⟩, .regular ⟨.polynomial 40,[18, 145, 171, 150, 172, 147, 30],⟨areaIndex (1,5,8),true,(44719/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(44719/250000)⟩, ⟨areaIndex (4,8,9),true,(164449/1000000)⟩, ⟨areaIndex (0,4,7),true,(3373/25000)⟩,
   ⟨areaIndex (0,3,8),true,(122559/1000000)⟩, ⟨areaIndex (1,7,9),true,(104977/1000000)⟩, ⟨areaIndex (2,5,7),true,(1974/15625)⟩,
   ⟨areaIndex (2,5,8),true,(71129/500000)⟩, ⟨areaIndex (2,3,7),true,(104621/1000000)⟩, ⟨areaIndex (0,3,4),true,(30853/250000)⟩,
   ⟨areaIndex (1,2,3),true,(127389/1000000)⟩, ⟨areaIndex (0,2,7),true,(9987/100000)⟩, ⟨areaIndex (1,2,5),true,(84193/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[169, 145, 156, 42, 164, 35, 111],⟨areaIndex (4,7,9),true,(4633/40000)⟩⟩, .regular ⟨.polynomial 11,[4, 182, 152],⟨areaIndex (0,3,5),true,(308559/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[140, 2, 153],⟨areaIndex (1,3,8),false,(143659/200000)⟩⟩, .regular ⟨.polynomial 44,[114, 9, 154],⟨areaIndex (2,3,8),false,(335871/500000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 163, 48],⟨areaIndex (2,3,8),true,(31817/100000)⟩⟩, .regular ⟨.polynomial 13,[10, 47, 150],⟨areaIndex (2,5,9),true,(67827/200000)⟩⟩,
   .regular ⟨.polynomial 15,[154, 7, 150],⟨areaIndex (4,5,9),true,(350449/1000000)⟩⟩, .regular ⟨.polynomial 17,[0],⟨areaIndex (2,5,9),false,(649551/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (4,5,9),false,(132173/200000)⟩⟩, .support 47 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [24, 35] ⟨areaIndex (2,4,9),true,(119941/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[152, 17, 194, 20, 192, 27, 164],⟨areaIndex (4,7,8),true,(115033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[151, 159, 192, 193, 49, 183, 48],⟨areaIndex (1,7,8),true,(22967/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(22967/200000)⟩, ⟨areaIndex (4,7,8),true,(115033/1000000)⟩, ⟨areaIndex (2,4,9),true,(119941/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(132173/200000)⟩, ⟨areaIndex (2,5,9),false,(649551/1000000)⟩, ⟨areaIndex (4,5,9),true,(350449/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(67827/200000)⟩, ⟨areaIndex (2,3,8),true,(31817/100000)⟩, ⟨areaIndex (2,3,8),false,(335871/500000)⟩,
   ⟨areaIndex (1,3,8),false,(143659/200000)⟩, ⟨areaIndex (0,3,5),true,(308559/1000000)⟩, ⟨areaIndex (4,7,9),true,(4633/40000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[152, 160, 193, 194, 196, 52, 26],⟨areaIndex (3,7,8),true,(121479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[152, 12, 192, 15, 207, 33, 189],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 1, 2, 187, 190, 179, 29],⟨areaIndex (2,7,9),true,(120551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[151, 14, 19, 187, 44, 197, 36],⟨areaIndex (0,7,8),true,(120921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[151, 159, 20, 4, 35, 170, 169],⟨areaIndex (3,4,7),true,(117347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[128, 168, 23, 12, 211, 40, 209],⟨areaIndex (0,1,8),true,(127497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[14, 5, 177, 25, 212, 41, 0],⟨areaIndex (0,1,7),true,(128823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 6, 178, 26, 30, 43, 19],⟨areaIndex (1,5,7),true,(61283/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[153, 32, 25, 183, 185, 173, 33],⟨areaIndex (3,7,9),true,(7599/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[154, 169, 27, 38, 186, 174, 34],⟨areaIndex (3,8,9),true,(185457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[48, 11, 181, 185, 131, 50],⟨areaIndex (3,4,7),false,(15799/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[48, 166, 8, 182, 135, 204, 45],⟨areaIndex (0,5,7),true,(173197/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(173197/1000000)⟩, ⟨areaIndex (3,4,7),false,(15799/62500)⟩, ⟨areaIndex (3,8,9),true,(185457/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(7599/62500)⟩, ⟨areaIndex (1,5,7),true,(61283/250000)⟩, ⟨areaIndex (0,1,7),true,(128823/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(127497/1000000)⟩, ⟨areaIndex (3,4,7),true,(117347/1000000)⟩, ⟨areaIndex (0,7,8),true,(120921/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120551/1000000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(121479/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[42, 170, 11, 175, 47, 216, 5],⟨areaIndex (0,1,8),true,(129263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[43, 171, 12, 176, 135, 2],⟨areaIndex (3,4,8),false,(255071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 170, 27, 174, 215, 138, 213],⟨areaIndex (0,2,8),true,(193499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[18, 171, 28, 175, 160, 17],⟨areaIndex (2,4,8),false,(30829/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[19, 172, 29, 176, 143, 20],⟨areaIndex (2,8,9),false,(254899/500000)⟩⟩, .regular ⟨.polynomial 21,[17, 175],⟨areaIndex (1,3,5),true,(142937/200000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 214, 203],⟨areaIndex (0,1,3),true,(314823/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 210, 176],⟨areaIndex (0,5,9),true,(359197/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 211, 175],⟨areaIndex (0,8,9),true,(306921/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 205, 196],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[207, 206, 17],⟨areaIndex (1,3,4),true,(303347/1000000)⟩⟩, .regular ⟨.polynomial 49,[173, 208, 15],⟨areaIndex (3,5,7),false,(652039/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(652039/1000000)⟩, ⟨areaIndex (1,3,4),true,(303347/1000000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(306921/1000000)⟩, ⟨areaIndex (0,5,9),true,(359197/1000000)⟩, ⟨areaIndex (0,1,3),true,(314823/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(142937/200000)⟩, ⟨areaIndex (2,8,9),false,(254899/500000)⟩, ⟨areaIndex (2,4,8),false,(30829/50000)⟩,
   ⟨areaIndex (0,2,8),true,(193499/1000000)⟩, ⟨areaIndex (3,4,8),false,(255071/1000000)⟩, ⟨areaIndex (0,1,8),true,(129263/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[199, 195, 25],⟨areaIndex (2,4,8),true,(301033/1000000)⟩⟩, .regular ⟨.polynomial 27,[42, 22, 182],⟨areaIndex (2,5,9),true,(339887/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[197, 23, 181],⟨areaIndex (2,8,9),true,(306551/1000000)⟩⟩, .regular ⟨.polynomial 29,[190, 26, 185],⟨areaIndex (3,5,7),true,(307479/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[191, 18, 184],⟨areaIndex (3,5,9),true,(371457/1000000)⟩⟩, .regular ⟨.polynomial 31,[189, 30, 187],⟨areaIndex (4,5,7),true,(301033/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[236, 206, 154, 8, 183],⟨areaIndex (1,2,5),true,(33691/200000)⟩⟩, .regular ⟨.polynomial 33,[232, 202, 16, 206, 15],⟨areaIndex (0,2,7),true,(50661/500000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 209, 220, 213, 159],⟨areaIndex (1,2,3),true,(3983/31250)⟩⟩, .regular ⟨.polynomial 50,[14, 201, 43, 10, 183],⟨areaIndex (0,3,4),true,(62049/500000)⟩⟩,
   .regular ⟨.polynomial 35,[1, 6, 219, 214, 184],⟨areaIndex (2,3,7),true,(104761/1000000)⟩⟩, .regular ⟨.polynomial 36,[211, 191, 9, 195, 38],⟨areaIndex (2,5,8),true,(145493/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(145493/1000000)⟩, ⟨areaIndex (2,3,7),true,(104761/1000000)⟩, ⟨areaIndex (0,3,4),true,(62049/500000)⟩,
   ⟨areaIndex (1,2,3),true,(3983/31250)⟩, ⟨areaIndex (0,2,7),true,(50661/500000)⟩, ⟨areaIndex (1,2,5),true,(33691/200000)⟩,
   ⟨areaIndex (4,5,7),true,(301033/1000000)⟩, ⟨areaIndex (3,5,9),true,(371457/1000000)⟩, ⟨areaIndex (3,5,7),true,(307479/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(306551/1000000)⟩, ⟨areaIndex (2,5,9),true,(339887/1000000)⟩, ⟨areaIndex (2,4,8),true,(301033/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 51,[194, 3, 207, 18, 0, 221, 45],⟨areaIndex (2,5,7),true,(1998/15625)⟩⟩, .regular ⟨.polynomial 38,[8, 35, 11, 222, 214, 29, 160],⟨areaIndex (1,7,9),true,(53531/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 2, 204, 162, 232, 218, 183],⟨areaIndex (0,3,8),true,(197/1600)⟩⟩, .regular ⟨.polynomial 10,[20, 9, 49, 223, 243, 34, 189],⟨areaIndex (0,4,7),true,(27143/200000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 15, 14, 206, 217, 200, 163],⟨areaIndex (4,8,9),true,(20959/125000)⟩⟩, .regular ⟨.polynomial 40,[18, 199, 225, 204, 226, 201, 30],⟨areaIndex (1,5,8),true,(2813/15625)⟩⟩,
   .regular ⟨.polynomial 42,[223, 199, 210, 39, 218, 33, 165],⟨areaIndex (4,7,9),true,(58767/500000)⟩⟩, .regular ⟨.polynomial 11,[4, 236, 206],⟨areaIndex (0,3,5),true,(2473/8000)⟩⟩,
   .regular ⟨.polynomial 12,[194, 2, 207],⟨areaIndex (1,3,8),false,(717139/1000000)⟩⟩, .regular ⟨.polynomial 44,[168, 9, 208],⟨areaIndex (2,3,8),false,(668507/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 217, 45],⟨areaIndex (2,3,8),true,(7981/25000)⟩⟩, .regular ⟨.polynomial 13,[10, 44, 204],⟨areaIndex (2,5,9),true,(341423/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(341423/1000000)⟩, ⟨areaIndex (2,3,8),true,(7981/25000)⟩, ⟨areaIndex (2,3,8),false,(668507/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(717139/1000000)⟩, ⟨areaIndex (0,3,5),true,(2473/8000)⟩, ⟨areaIndex (4,7,9),true,(58767/500000)⟩,
   ⟨areaIndex (1,5,8),true,(2813/15625)⟩, ⟨areaIndex (4,8,9),true,(20959/125000)⟩, ⟨areaIndex (0,4,7),true,(27143/200000)⟩,
   ⟨areaIndex (0,3,8),true,(197/1600)⟩, ⟨areaIndex (1,7,9),true,(53531/500000)⟩, ⟨areaIndex (2,5,7),true,(1998/15625)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[208, 7, 204],⟨areaIndex (4,5,9),true,(44209/125000)⟩⟩, .regular ⟨.polynomial 16,[51],⟨areaIndex (2,4,5),false,(880059/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(80791/125000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (4,5,9),false,(658577/1000000)⟩⟩,
   .support 47 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [25, 36] ⟨areaIndex (2,4,9),true,(121787/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[207, 18, 249, 21, 247, 28, 219],⟨areaIndex (4,7,8),true,(115057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[206, 214, 247, 248, 47, 238, 46],⟨areaIndex (1,7,8),true,(14441/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[207, 215, 248, 249, 251, 50, 27],⟨areaIndex (3,7,8),true,(973/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[207, 13, 247, 16, 262, 34, 244],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 1, 2, 242, 245, 234, 30],⟨areaIndex (2,7,9),true,(120693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[206, 15, 20, 242, 45, 252, 37],⟨areaIndex (0,7,8),true,(121431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[206, 214, 21, 4, 36, 225, 224],⟨areaIndex (3,4,7),true,(5869/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5869/50000)⟩, ⟨areaIndex (0,7,8),true,(121431/1000000)⟩, ⟨areaIndex (2,7,9),true,(120693/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (3,7,8),true,(973/8000)⟩, ⟨areaIndex (1,7,8),true,(14441/125000)⟩,
   ⟨areaIndex (4,7,8),true,(115057/1000000)⟩, ⟨areaIndex (2,4,9),true,(121787/1000000)⟩, ⟨areaIndex (4,5,9),false,(658577/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(80791/125000)⟩, ⟨areaIndex (2,4,5),false,(880059/1000000)⟩, ⟨areaIndex (4,5,9),true,(44209/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[183, 223, 24, 13, 27, 210],⟨areaIndex (1,3,8),false,(35837/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[15, 5, 232, 26, 267, 42, 48],⟨areaIndex (0,1,7),true,(129541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[16, 6, 233, 27, 31, 44, 20],⟨areaIndex (1,5,7),true,(123129/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 33, 26, 238, 240, 228, 34],⟨areaIndex (3,7,9),true,(4897/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 224, 28, 39, 241, 229, 35],⟨areaIndex (3,8,9),true,(188249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[49, 11, 236, 240, 186, 51],⟨areaIndex (3,4,7),false,(63041/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[49, 221, 8, 237, 190, 259, 46],⟨areaIndex (0,5,7),true,(43873/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[43, 225, 11, 230, 48, 271, 5],⟨areaIndex (0,1,8),true,(2597/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[44, 226, 12, 231, 190, 2],⟨areaIndex (3,4,8),false,(254677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 225, 28, 229, 270, 193, 268],⟨areaIndex (0,2,8),true,(97379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[18, 226, 29, 230, 20, 17],⟨areaIndex (2,4,8),false,(614309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[19, 227, 30, 231, 198, 20],⟨areaIndex (2,8,9),false,(506999/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(506999/1000000)⟩, ⟨areaIndex (2,4,8),false,(614309/1000000)⟩, ⟨areaIndex (0,2,8),true,(97379/500000)⟩,
   ⟨areaIndex (3,4,8),false,(254677/1000000)⟩, ⟨areaIndex (0,1,8),true,(2597/20000)⟩, ⟨areaIndex (0,5,7),true,(43873/250000)⟩,
   ⟨areaIndex (3,4,7),false,(63041/250000)⟩, ⟨areaIndex (3,8,9),true,(188249/1000000)⟩, ⟨areaIndex (3,7,9),true,(4897/40000)⟩,
   ⟨areaIndex (1,5,7),true,(123129/500000)⟩, ⟨areaIndex (0,1,7),true,(129541/1000000)⟩, ⟨areaIndex (1,3,8),false,(35837/50000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[17, 230],⟨areaIndex (1,3,5),true,(357689/500000)⟩⟩, .regular ⟨.polynomial 22,[11, 269, 258],⟨areaIndex (0,1,3),true,(315541/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 265, 231],⟨areaIndex (0,5,9),true,(90373/250000)⟩⟩, .regular ⟨.polynomial 48,[16, 266, 230],⟨areaIndex (0,8,9),true,(307431/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 260, 251],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 25,[262, 261, 17],⟨areaIndex (1,3,4),true,(15169/50000)⟩⟩,
   .regular ⟨.polynomial 49,[228, 263, 15],⟨areaIndex (3,5,7),false,(650913/1000000)⟩⟩, .regular ⟨.polynomial 26,[254, 250, 25],⟨areaIndex (2,4,8),true,(301057/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[43, 22, 237],⟨areaIndex (2,5,9),true,(68313/200000)⟩⟩, .regular ⟨.polynomial 28,[252, 23, 236],⟨areaIndex (2,8,9),true,(306693/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[245, 26, 240],⟨areaIndex (3,5,7),true,(2461/8000)⟩⟩, .regular ⟨.polynomial 30,[246, 18, 239],⟨areaIndex (3,5,9),true,(374249/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(374249/1000000)⟩, ⟨areaIndex (3,5,7),true,(2461/8000)⟩, ⟨areaIndex (2,8,9),true,(306693/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(68313/200000)⟩, ⟨areaIndex (2,4,8),true,(301057/1000000)⟩, ⟨areaIndex (3,5,7),false,(650913/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(15169/50000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,8,9),true,(307431/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(90373/250000)⟩, ⟨areaIndex (0,1,3),true,(315541/1000000)⟩, ⟨areaIndex (1,3,5),true,(357689/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[244, 30, 242],⟨areaIndex (4,5,7),true,(301057/1000000)⟩⟩, .regular ⟨.polynomial 32,[291, 261, 209, 8, 238],⟨areaIndex (1,2,5),true,(168463/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[287, 257, 16, 261, 15],⟨areaIndex (0,2,7),true,(101887/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 264, 275, 268, 214],⟨areaIndex (1,2,3),true,(127463/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 5, 273, 268, 238],⟨areaIndex (2,3,7),true,(52391/500000)⟩⟩, .regular ⟨.polynomial 36,[265, 245, 8, 249, 37],⟨areaIndex (2,5,8),true,(29247/200000)⟩⟩,
   .regular ⟨.polynomial 51,[248, 2, 261, 17, 0, 275, 29],⟨areaIndex (2,5,7),true,(8021/62500)⟩⟩, .regular ⟨.polynomial 38,[7, 34, 10, 276, 268, 28, 214],⟨areaIndex (1,7,9),true,(107713/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 7, 48, 276, 296, 32, 242],⟨areaIndex (0,4,7),true,(135997/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 13, 12, 259, 270, 253, 216],⟨areaIndex (4,8,9),true,(168781/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 252, 278, 257, 279, 254, 28],⟨areaIndex (1,5,8),true,(180487/1000000)⟩⟩, .regular ⟨.polynomial 42,[276, 252, 263, 37, 271, 31, 218],⟨areaIndex (4,7,9),true,(7387/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(7387/62500)⟩, ⟨areaIndex (1,5,8),true,(180487/1000000)⟩, ⟨areaIndex (4,8,9),true,(168781/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(135997/1000000)⟩, ⟨areaIndex (1,7,9),true,(107713/1000000)⟩, ⟨areaIndex (2,5,7),true,(8021/62500)⟩,
   ⟨areaIndex (2,5,8),true,(29247/200000)⟩, ⟨areaIndex (2,3,7),true,(52391/500000)⟩, ⟨areaIndex (1,2,3),true,(127463/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101887/1000000)⟩, ⟨areaIndex (1,2,5),true,(168463/1000000)⟩, ⟨areaIndex (4,5,7),true,(301057/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[246, 1, 259],⟨areaIndex (1,3,8),false,(179171/250000)⟩⟩, .regular ⟨.polynomial 44,[220, 7, 260],⟨areaIndex (2,3,8),false,(133553/200000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 269, 42],⟨areaIndex (2,3,8),true,(319407/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 41, 256],⟨areaIndex (2,5,9),true,(342029/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[260, 6, 256],⟨areaIndex (4,5,9),true,(354781/1000000)⟩⟩, .regular ⟨.polynomial 16,[48],⟨areaIndex (2,4,5),false,(878213/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(645219/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (4,5,9),false,(657971/1000000)⟩⟩,
   .support 47 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [22, 33] ⟨areaIndex (2,4,9),true,(30631/250000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[259, 16, 301, 18, 299, 25, 271],⟨areaIndex (4,7,8),true,(115059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[258, 266, 299, 300, 44, 290, 43],⟨areaIndex (1,7,8),true,(115749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[259, 267, 300, 301, 303, 47, 24],⟨areaIndex (3,7,8),true,(121647/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(121647/1000000)⟩, ⟨areaIndex (1,7,8),true,(115749/1000000)⟩, ⟨areaIndex (4,7,8),true,(115059/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(30631/250000)⟩, ⟨areaIndex (4,5,9),false,(657971/1000000)⟩, ⟨areaIndex (2,5,9),false,(645219/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(878213/1000000)⟩, ⟨areaIndex (4,5,9),true,(354781/1000000)⟩, ⟨areaIndex (2,5,9),true,(342029/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(319407/1000000)⟩, ⟨areaIndex (2,3,8),false,(133553/200000)⟩, ⟨areaIndex (1,3,8),false,(179171/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[259, 12, 299, 15, 314, 31, 296],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 1, 2, 294, 297, 286, 27],⟨areaIndex (2,7,9),true,(120729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[258, 14, 18, 294, 42, 304, 34],⟨areaIndex (0,7,8),true,(121597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[258, 266, 19, 4, 33, 277, 276],⟨areaIndex (3,4,7),true,(14673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[235, 275, 22, 13, 24, 262],⟨areaIndex (1,3,8),false,(715929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[15, 5, 284, 24, 319, 39, 45],⟨areaIndex (0,1,7),true,(5191/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[16, 6, 285, 25, 28, 41, 19],⟨areaIndex (1,5,7),true,(123259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 30, 24, 290, 292, 280, 31],⟨areaIndex (3,7,9),true,(122783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 276, 26, 36, 293, 281, 32],⟨areaIndex (3,8,9),true,(189413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[46, 11, 288, 292, 238, 48],⟨areaIndex (3,4,7),false,(125953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[46, 273, 8, 289, 242, 311, 43],⟨areaIndex (0,5,7),true,(11023/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[40, 277, 11, 282, 45, 323, 5],⟨areaIndex (0,1,8),true,(2601/20000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2601/20000)⟩, ⟨areaIndex (0,5,7),true,(11023/62500)⟩, ⟨areaIndex (3,4,7),false,(125953/500000)⟩,
   ⟨areaIndex (3,8,9),true,(189413/1000000)⟩, ⟨areaIndex (3,7,9),true,(122783/1000000)⟩, ⟨areaIndex (1,5,7),true,(123259/500000)⟩,
   ⟨areaIndex (0,1,7),true,(5191/40000)⟩, ⟨areaIndex (1,3,8),false,(715929/1000000)⟩, ⟨areaIndex (3,4,7),true,(14673/125000)⟩,
   ⟨areaIndex (0,7,8),true,(121597/1000000)⟩, ⟨areaIndex (2,7,9),true,(120729/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[41, 278, 12, 283, 242, 2],⟨areaIndex (3,4,8),false,(31819/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 277, 27, 281, 19, 16],⟨areaIndex (2,4,8),false,(153159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[18, 278, 28, 282, 249, 19],⟨areaIndex (2,8,9),false,(20243/40000)⟩⟩, .regular ⟨.polynomial 21,[16, 281],⟨areaIndex (1,3,5),true,(715599/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 320, 309],⟨areaIndex (0,1,3),true,(12631/40000)⟩⟩, .regular ⟨.polynomial 23,[6, 316, 282],⟨areaIndex (0,5,9),true,(5662/15625)⟩⟩,
   .regular ⟨.polynomial 48,[15, 317, 281],⟨areaIndex (0,8,9),true,(307597/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 311, 302],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 25,[313, 312, 16],⟨areaIndex (1,3,4),true,(37923/125000)⟩⟩, .regular ⟨.polynomial 49,[279, 314, 14],⟨areaIndex (3,5,7),false,(650653/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[305, 301, 24],⟨areaIndex (2,4,8),true,(301059/1000000)⟩⟩, .regular ⟨.polynomial 27,[40, 21, 288],⟨areaIndex (2,5,9),true,(68413/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(68413/200000)⟩, ⟨areaIndex (2,4,8),true,(301059/1000000)⟩, ⟨areaIndex (3,5,7),false,(650653/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(37923/125000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(307597/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(5662/15625)⟩, ⟨areaIndex (0,1,3),true,(12631/40000)⟩, ⟨areaIndex (1,3,5),true,(715599/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(20243/40000)⟩, ⟨areaIndex (2,4,8),false,(153159/250000)⟩, ⟨areaIndex (3,4,8),false,(31819/125000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[303, 22, 287],⟨areaIndex (2,8,9),true,(306729/1000000)⟩⟩, .regular ⟨.polynomial 29,[296, 25, 291],⟨areaIndex (3,5,7),true,(307647/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[297, 17, 290],⟨areaIndex (3,5,9),true,(375413/1000000)⟩⟩, .regular ⟨.polynomial 31,[295, 29, 293],⟨areaIndex (4,5,7),true,(301059/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[342, 312, 260, 8, 289],⟨areaIndex (1,2,5),true,(10529/62500)⟩⟩, .regular ⟨.polynomial 34,[9, 314, 325, 318, 264],⟨areaIndex (1,2,3),true,(15933/125000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 4, 323, 318, 288],⟨areaIndex (2,3,7),true,(20957/200000)⟩⟩, .regular ⟨.polynomial 36,[315, 295, 7, 299, 35],⟨areaIndex (2,5,8),true,(146441/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[298, 2, 311, 16, 0, 325, 27],⟨areaIndex (2,5,7),true,(128537/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 32, 9, 326, 318, 26, 264],⟨areaIndex (1,7,9),true,(107939/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 11, 10, 308, 319, 302, 265],⟨areaIndex (4,8,9),true,(169219/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 301, 327, 306, 328, 303, 25],⟨areaIndex (1,5,8),true,(180673/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(180673/1000000)⟩, ⟨areaIndex (4,8,9),true,(169219/1000000)⟩, ⟨areaIndex (1,7,9),true,(107939/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(128537/1000000)⟩, ⟨areaIndex (2,5,8),true,(146441/1000000)⟩, ⟨areaIndex (2,3,7),true,(20957/200000)⟩,
   ⟨areaIndex (1,2,3),true,(15933/125000)⟩, ⟨areaIndex (1,2,5),true,(10529/62500)⟩, ⟨areaIndex (4,5,7),true,(301059/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(375413/1000000)⟩, ⟨areaIndex (3,5,7),true,(307647/1000000)⟩, ⟨areaIndex (2,8,9),true,(306729/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[325, 301, 312, 34, 320, 28, 267],⟨areaIndex (4,7,9),true,(11847/100000)⟩⟩, .regular ⟨.polynomial 44,[268, 5, 308],⟨areaIndex (2,3,8),false,(667559/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 317, 38],⟨areaIndex (2,3,8),true,(39929/125000)⟩⟩, .regular ⟨.polynomial 13,[6, 37, 304],⟨areaIndex (2,5,9),true,(171133/500000)⟩⟩,
   .regular ⟨.polynomial 15,[308, 5, 304],⟨areaIndex (4,5,9),true,(355219/1000000)⟩⟩, .regular ⟨.polynomial 16,[44],⟨areaIndex (2,4,5),false,(219369/250000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(644781/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (4,5,9),false,(328867/500000)⟩⟩,
   .support 47 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [19, 30] ⟨areaIndex (2,4,9),true,(769/6250)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[305, 313, 346, 347, 39, 337, 38],⟨areaIndex (1,7,8),true,(3619/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[306, 314, 347, 348, 350, 42, 20],⟨areaIndex (3,7,8),true,(2433/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[42, 0, 1, 340, 343, 332, 22],⟨areaIndex (2,7,9),true,(120763/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(120763/1000000)⟩, ⟨areaIndex (3,7,8),true,(2433/20000)⟩, ⟨areaIndex (1,7,8),true,(3619/31250)⟩,
   ⟨areaIndex (2,4,9),true,(769/6250)⟩, ⟨areaIndex (4,5,9),false,(328867/500000)⟩, ⟨areaIndex (2,5,9),false,(644781/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(219369/250000)⟩, ⟨areaIndex (4,5,9),true,(355219/1000000)⟩, ⟨areaIndex (2,5,9),true,(171133/500000)⟩,
   ⟨areaIndex (2,3,8),true,(39929/125000)⟩, ⟨areaIndex (2,3,8),false,(667559/1000000)⟩, ⟨areaIndex (4,7,9),true,(11847/100000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[304, 11, 14, 340, 36, 350, 29],⟨areaIndex (0,7,8),true,(24331/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[304, 312, 15, 3, 28, 323, 322],⟨areaIndex (3,4,7),true,(23477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[281, 321, 18, 11, 20, 308],⟨areaIndex (1,3,8),false,(89463/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 4, 330, 20, 365, 34, 39],⟨areaIndex (0,1,7),true,(129851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 5, 331, 21, 23, 36, 16],⟨areaIndex (1,5,7),true,(246603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 25, 20, 336, 338, 326, 26],⟨areaIndex (3,7,9),true,(122931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[12, 322, 22, 31, 339, 327, 27],⟨areaIndex (3,8,9),true,(94947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[41, 57, 334, 338, 284, 42],⟨areaIndex (3,4,7),false,(251739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[41, 319, 8, 335, 288, 357, 38],⟨areaIndex (0,5,7),true,(176681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[35, 323, 10, 328, 40, 369, 5],⟨areaIndex (0,1,8),true,(130109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[36, 324, 11, 329, 288, 2],⟨areaIndex (3,4,8),false,(254507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[15, 323, 24, 327, 17, 14],⟨areaIndex (2,4,8),false,(611939/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(611939/1000000)⟩, ⟨areaIndex (3,4,8),false,(254507/1000000)⟩, ⟨areaIndex (0,1,8),true,(130109/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(176681/1000000)⟩, ⟨areaIndex (3,4,7),false,(251739/1000000)⟩, ⟨areaIndex (3,8,9),true,(94947/500000)⟩,
   ⟨areaIndex (3,7,9),true,(122931/1000000)⟩, ⟨areaIndex (1,5,7),true,(246603/1000000)⟩, ⟨areaIndex (0,1,7),true,(129851/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(89463/125000)⟩, ⟨areaIndex (3,4,7),true,(23477/200000)⟩, ⟨areaIndex (0,7,8),true,(24331/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[16, 324, 25, 328, 295, 17],⟨areaIndex (2,8,9),false,(505711/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 327],⟨areaIndex (1,3,5),true,(357829/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 366, 355],⟨areaIndex (0,1,3),true,(315851/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 362, 328],⟨areaIndex (0,5,9),true,(362681/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 363, 327],⟨areaIndex (0,8,9),true,(61531/200000)⟩⟩, .regular ⟨.polynomial 25,[358, 357, 15],⟨areaIndex (1,3,4),true,(60677/200000)⟩⟩,
   .regular ⟨.polynomial 49,[324, 359, 13],⟨areaIndex (3,5,7),false,(81321/125000)⟩⟩, .regular ⟨.polynomial 27,[34, 19, 332],⟨areaIndex (2,5,9),true,(3423/10000)⟩⟩,
   .regular ⟨.polynomial 28,[347, 20, 331],⟨areaIndex (2,8,9),true,(306763/1000000)⟩⟩, .regular ⟨.polynomial 29,[340, 22, 335],⟨areaIndex (3,5,7),true,(6153/20000)⟩⟩,
   .regular ⟨.polynomial 30,[341, 15, 334],⟨areaIndex (3,5,9),true,(187947/500000)⟩⟩, .regular ⟨.polynomial 35,[41, 1, 364, 359, 329],⟨areaIndex (2,3,7),true,(52393/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(52393/500000)⟩, ⟨areaIndex (3,5,9),true,(187947/500000)⟩, ⟨areaIndex (3,5,7),true,(6153/20000)⟩,
   ⟨areaIndex (2,8,9),true,(306763/1000000)⟩, ⟨areaIndex (2,5,9),true,(3423/10000)⟩, ⟨areaIndex (3,5,7),false,(81321/125000)⟩,
   ⟨areaIndex (1,3,4),true,(60677/200000)⟩, ⟨areaIndex (0,8,9),true,(61531/200000)⟩, ⟨areaIndex (0,5,9),true,(362681/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(315851/1000000)⟩, ⟨areaIndex (1,3,5),true,(357829/500000)⟩, ⟨areaIndex (2,8,9),false,(505711/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 36,[356, 336, 4, 340, 28],⟨areaIndex (2,5,8),true,(146527/1000000)⟩⟩, .regular ⟨.polynomial 51,[339, 43, 352, 11, 0, 366, 22],⟨areaIndex (2,5,7),true,(32149/250000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 73, 6, 367, 359, 21, 305],⟨areaIndex (1,7,9),true,(108033/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 52, 7, 349, 360, 343, 306],⟨areaIndex (4,8,9),true,(169403/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 342, 368, 347, 369, 344, 20],⟨areaIndex (1,5,8),true,(180793/1000000)⟩⟩, .regular ⟨.polynomial 42,[366, 342, 353, 29, 361, 23, 308],⟨areaIndex (4,7,9),true,(118587/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[309, 5, 349],⟨areaIndex (2,3,8),false,(667473/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 358, 32],⟨areaIndex (2,3,8),true,(79859/250000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 32, 345],⟨areaIndex (2,5,9),true,(342359/1000000)⟩⟩, .regular ⟨.polynomial 15,[349, 5, 345],⟨areaIndex (4,5,9),true,(355403/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37],⟨areaIndex (2,4,5),false,(5481/6250)⟩⟩, .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(644597/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(644597/1000000)⟩, ⟨areaIndex (2,4,5),false,(5481/6250)⟩, ⟨areaIndex (4,5,9),true,(355403/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(342359/1000000)⟩, ⟨areaIndex (2,3,8),true,(79859/250000)⟩, ⟨areaIndex (2,3,8),false,(667473/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(118587/1000000)⟩, ⟨areaIndex (1,5,8),true,(180793/1000000)⟩, ⟨areaIndex (4,8,9),true,(169403/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(108033/1000000)⟩, ⟨areaIndex (2,5,7),true,(32149/250000)⟩, ⟨areaIndex (2,5,8),true,(146527/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[3],⟨areaIndex (4,5,9),false,(657641/1000000)⟩⟩, .support 47 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [16, 25] ⟨areaIndex (2,4,9),true,(123263/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[346, 354, 387, 388, 34, 378, 33],⟨areaIndex (1,7,8),true,(115827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[36, 40, 0, 380, 383, 372, 18],⟨areaIndex (2,7,9),true,(15097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[344, 10, 13, 380, 30, 390, 23],⟨areaIndex (0,7,8),true,(60837/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[320, 360, 16, 9, 59, 347],⟨areaIndex (1,3,8),false,(71561/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 43, 369, 18, 404, 27, 32],⟨areaIndex (0,1,7),true,(1039/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[12, 44, 370, 19, 62, 29, 14],⟨areaIndex (1,5,7),true,(3083/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 64, 18, 375, 377, 365, 21],⟨areaIndex (3,7,9),true,(123/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 361, 20, 70, 378, 366, 22],⟨areaIndex (3,8,9),true,(190117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[34, 96, 373, 377, 323, 35],⟨areaIndex (3,4,7),false,(25167/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[34, 358, 7, 374, 327, 396, 31],⟨areaIndex (0,5,7),true,(176799/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(176799/1000000)⟩, ⟨areaIndex (3,4,7),false,(25167/100000)⟩, ⟨areaIndex (3,8,9),true,(190117/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(123/1000)⟩, ⟨areaIndex (1,5,7),true,(3083/12500)⟩, ⟨areaIndex (0,1,7),true,(1039/8000)⟩,
   ⟨areaIndex (1,3,8),false,(71561/100000)⟩, ⟨areaIndex (0,7,8),true,(60837/500000)⟩, ⟨areaIndex (2,7,9),true,(15097/125000)⟩,
   ⟨areaIndex (1,7,8),true,(115827/1000000)⟩, ⟨areaIndex (2,4,9),true,(123263/1000000)⟩, ⟨areaIndex (4,5,9),false,(657641/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[29, 362, 49, 367, 33, 408, 5],⟨areaIndex (0,1,8),true,(8133/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[30, 363, 50, 368, 327, 2],⟨areaIndex (3,4,8),false,(254491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[13, 362, 22, 366, 15, 12],⟨areaIndex (2,4,8),false,(1223/2000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[14, 363, 23, 367, 334, 15],⟨areaIndex (2,8,9),false,(12639/25000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 366],⟨areaIndex (1,3,5),true,(715677/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 405, 394],⟨areaIndex (0,1,3),true,(2527/8000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 401, 367],⟨areaIndex (0,5,9),true,(362799/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 402, 366],⟨areaIndex (0,8,9),true,(153837/500000)⟩⟩,
   .regular ⟨.polynomial 49,[362, 397, 12],⟨areaIndex (3,5,7),false,(650531/1000000)⟩⟩, .regular ⟨.polynomial 27,[31, 17, 370],⟨areaIndex (2,5,9),true,(85593/250000)⟩⟩,
   .regular ⟨.polynomial 28,[385, 18, 369],⟨areaIndex (2,8,9),true,(38347/125000)⟩⟩, .regular ⟨.polynomial 30,[378, 13, 371],⟨areaIndex (3,5,9),true,(376117/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(376117/1000000)⟩, ⟨areaIndex (2,8,9),true,(38347/125000)⟩, ⟨areaIndex (2,5,9),true,(85593/250000)⟩,
   ⟨areaIndex (3,5,7),false,(650531/1000000)⟩, ⟨areaIndex (0,8,9),true,(153837/500000)⟩, ⟨areaIndex (0,5,9),true,(362799/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(2527/8000)⟩, ⟨areaIndex (1,3,5),true,(715677/1000000)⟩, ⟨areaIndex (2,8,9),false,(12639/25000)⟩,
   ⟨areaIndex (2,4,8),false,(1223/2000)⟩, ⟨areaIndex (3,4,8),false,(254491/1000000)⟩, ⟨areaIndex (0,1,8),true,(8133/62500)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 36,[392, 372, 2, 376, 23],⟨areaIndex (2,5,8),true,(73279/500000)⟩⟩, .regular ⟨.polynomial 51,[375, 79, 388, 8, 0, 402, 19],⟨areaIndex (2,5,7),true,(6431/50000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 109, 4, 403, 395, 18, 341],⟨areaIndex (1,7,9),true,(13509/125000)⟩⟩, .regular ⟨.polynomial 52,[3, 88, 5, 385, 396, 379, 342],⟨areaIndex (4,8,9),true,(33897/200000)⟩⟩,
   .regular ⟨.polynomial 40,[46, 378, 404, 383, 405, 380, 17],⟨areaIndex (1,5,8),true,(180843/1000000)⟩⟩, .regular ⟨.polynomial 42,[402, 378, 389, 25, 397, 20, 344],⟨areaIndex (4,7,9),true,(118641/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[345, 5, 385],⟨areaIndex (2,3,8),false,(333721/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 27, 380],⟨areaIndex (2,5,9),true,(85599/250000)⟩⟩,
   .regular ⟨.polynomial 15,[384, 4, 380],⟨areaIndex (4,5,9),true,(71097/200000)⟩⟩, .regular ⟨.polynomial 16,[31],⟨areaIndex (2,4,5),false,(876737/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(128903/200000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (4,5,9),false,(164401/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(164401/250000)⟩, ⟨areaIndex (2,5,9),false,(128903/200000)⟩, ⟨areaIndex (2,4,5),false,(876737/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(71097/200000)⟩, ⟨areaIndex (2,5,9),true,(85599/250000)⟩, ⟨areaIndex (2,3,8),false,(333721/500000)⟩,
   ⟨areaIndex (4,7,9),true,(118641/1000000)⟩, ⟨areaIndex (1,5,8),true,(180843/1000000)⟩, ⟨areaIndex (4,8,9),true,(33897/200000)⟩,
   ⟨areaIndex (1,7,9),true,(13509/125000)⟩, ⟨areaIndex (2,5,7),true,(6431/50000)⟩, ⟨areaIndex (2,5,8),true,(73279/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 47 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [13, 21] ⟨areaIndex (2,4,9),true,(617/5000)⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[381, 389, 422, 423, 30, 413, 29],⟨areaIndex (1,7,8),true,(23167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[32, 75, 0, 415, 418, 407, 15],⟨areaIndex (2,7,9),true,(60391/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[379, 9, 12, 415, 26, 425, 19],⟨areaIndex (0,7,8),true,(121681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[355, 395, 15, 44, 94, 382],⟨areaIndex (1,3,8),false,(89447/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 78, 404, 53, 439, 23, 28],⟨areaIndex (0,1,7),true,(129883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[11, 79, 405, 54, 97, 25, 13],⟨areaIndex (1,5,7),true,(123327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 99, 17, 410, 412, 400, 19],⟨areaIndex (3,7,9),true,(123031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 396, 19, 105, 413, 401, 20],⟨areaIndex (3,8,9),true,(95109/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[30, 131, 408, 412, 358, 31],⟨areaIndex (3,4,7),false,(251629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[30, 393, 7, 409, 362, 431, 27],⟨areaIndex (0,5,7),true,(88423/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[26, 397, 84, 402, 29, 443, 5],⟨areaIndex (0,1,8),true,(26027/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(26027/200000)⟩, ⟨areaIndex (0,5,7),true,(88423/500000)⟩, ⟨areaIndex (3,4,7),false,(251629/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(95109/500000)⟩, ⟨areaIndex (3,7,9),true,(123031/1000000)⟩, ⟨areaIndex (1,5,7),true,(123327/500000)⟩,
   ⟨areaIndex (0,1,7),true,(129883/1000000)⟩, ⟨areaIndex (1,3,8),false,(89447/125000)⟩, ⟨areaIndex (0,7,8),true,(121681/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60391/500000)⟩, ⟨areaIndex (1,7,8),true,(23167/200000)⟩, ⟨areaIndex (2,4,9),true,(617/5000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[27, 398, 85, 403, 362, 2],⟨areaIndex (3,4,8),false,(127241/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[13, 397, 21, 401, 15, 12],⟨areaIndex (2,4,8),false,(122261/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[14, 398, 22, 402, 369, 15],⟨areaIndex (2,8,9),false,(505493/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 401],⟨areaIndex (1,3,5),true,(143137/200000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 435, 401],⟨areaIndex (0,5,9),true,(181423/500000)⟩⟩, .regular ⟨.polynomial 48,[13, 436, 400],⟨areaIndex (0,8,9),true,(307681/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 15, 403],⟨areaIndex (2,5,9),true,(171201/500000)⟩⟩, .regular ⟨.polynomial 28,[418, 16, 402],⟨areaIndex (2,8,9),true,(153391/500000)⟩⟩,
   .regular ⟨.polynomial 30,[411, 11, 404],⟨areaIndex (3,5,9),true,(188109/500000)⟩⟩, .regular ⟨.polynomial 36,[425, 405, 2, 409, 21],⟨areaIndex (2,5,8),true,(14657/100000)⟩⟩,
   .regular ⟨.polynomial 51,[408, 112, 421, 6, 0, 435, 17],⟨areaIndex (2,5,7),true,(128629/1000000)⟩⟩, .regular ⟨.polynomial 38,[2, 142, 4, 436, 428, 16, 374],⟨areaIndex (1,7,9),true,(10809/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(10809/100000)⟩, ⟨areaIndex (2,5,7),true,(128629/1000000)⟩, ⟨areaIndex (2,5,8),true,(14657/100000)⟩,
   ⟨areaIndex (3,5,9),true,(188109/500000)⟩, ⟨areaIndex (2,8,9),true,(153391/500000)⟩, ⟨areaIndex (2,5,9),true,(171201/500000)⟩,
   ⟨areaIndex (0,8,9),true,(307681/1000000)⟩, ⟨areaIndex (0,5,9),true,(181423/500000)⟩, ⟨areaIndex (1,3,5),true,(143137/200000)⟩,
   ⟨areaIndex (2,8,9),false,(505493/1000000)⟩, ⟨areaIndex (2,4,8),false,(122261/200000)⟩, ⟨areaIndex (3,4,8),false,(127241/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 52,[3, 121, 5, 418, 429, 412, 375],⟨areaIndex (4,8,9),true,(169521/1000000)⟩⟩, .regular ⟨.polynomial 42,[434, 410, 421, 22, 429, 17, 376],⟨areaIndex (4,7,9),true,(23733/200000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 23, 411],⟨areaIndex (2,5,9),true,(342411/1000000)⟩⟩, .regular ⟨.polynomial 16,[26],⟨areaIndex (2,4,5),false,(4383/5000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (4,5,9),false,(657589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[409, 417, 450, 451, 23, 441, 22],⟨areaIndex (1,7,8),true,(115837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 103, 0, 443, 446, 435, 10],⟨areaIndex (2,7,9),true,(7549/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[407, 5, 7, 443, 19, 453, 13],⟨areaIndex (0,7,8),true,(30421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[4, 124, 9, 435, 437, 425, 11],⟨areaIndex (3,7,9),true,(123047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[5, 421, 11, 130, 438, 426, 12],⟨areaIndex (3,8,9),true,(47567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[20, 156, 433, 437, 383, 21],⟨areaIndex (3,4,7),false,(25161/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[20, 418, 4, 434, 387, 456, 18],⟨areaIndex (0,5,7),true,(88433/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(88433/500000)⟩, ⟨areaIndex (3,4,7),false,(25161/100000)⟩, ⟨areaIndex (3,8,9),true,(47567/250000)⟩,
   ⟨areaIndex (3,7,9),true,(123047/1000000)⟩, ⟨areaIndex (0,7,8),true,(30421/250000)⟩, ⟨areaIndex (2,7,9),true,(7549/62500)⟩,
   ⟨areaIndex (1,7,8),true,(115837/1000000)⟩, ⟨areaIndex (4,5,9),false,(657589/1000000)⟩, ⟨areaIndex (2,4,5),false,(4383/5000)⟩,
   ⟨areaIndex (2,5,9),true,(342411/1000000)⟩, ⟨areaIndex (4,7,9),true,(23733/200000)⟩, ⟨areaIndex (4,8,9),true,(169521/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[7, 420, 11, 424, 440, 9],⟨areaIndex (2,5,8),true,(5863/40000)⟩⟩, .regular ⟨.polynomial 21,[7, 423],⟨areaIndex (1,3,5),true,(715687/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[462, 457, 5],⟨areaIndex (0,3,9),true,(309047/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 458, 424],⟨areaIndex (0,5,9),true,(181433/500000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 459, 423],⟨areaIndex (0,8,9),true,(76921/250000)⟩⟩, .regular ⟨.polynomial 0,[392, 4, 432],⟨areaIndex (2,3,8),false,(26697/40000)⟩⟩,
   .regular ⟨.polynomial 30,[433, 8, 426],⟨areaIndex (3,5,9),true,(94067/250000)⟩⟩, .regular ⟨.polynomial 40,[97, 429, 455, 434, 456, 431, 8],⟨areaIndex (1,5,8),true,(90443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[2, 117, 443, 92, 135, 6, 0],⟨areaIndex (1,5,7),true,(49333/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(49333/200000)⟩, ⟨areaIndex (1,5,8),true,(90443/500000)⟩, ⟨areaIndex (3,5,9),true,(94067/250000)⟩,
   ⟨areaIndex (2,3,8),false,(26697/40000)⟩, ⟨areaIndex (0,8,9),true,(76921/250000)⟩, ⟨areaIndex (0,5,9),true,(181433/500000)⟩,
   ⟨areaIndex (0,3,9),true,(309047/1000000)⟩, ⟨areaIndex (1,3,5),true,(715687/1000000)⟩, ⟨areaIndex (2,5,8),true,(5863/40000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(309047/1000000)⟩, ⟨areaIndex (0,5,9),true,(181433/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(76921/250000)⟩, ⟨areaIndex (1,5,7),true,(49333/200000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (3,5,7),true,(6153/20000)⟩, ⟨areaIndex (3,5,9),true,(94067/250000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmStage0
