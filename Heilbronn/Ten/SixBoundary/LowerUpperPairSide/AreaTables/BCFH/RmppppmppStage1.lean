module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppppmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(575303/1000000)), ((21139/200000),(16757/31250)), ((347/500),(881577/1000000)), ((299/500),(907/1000)), ((347/500),(881577/1000000)), ((299/500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((25481/100000),(82497/125000)), ((54183/250000),(643511/1000000)), ((210423/1000000),(268269/500000)), ((134931/250000),(441973/500000)), ((418487/500000),(1)), ((119863/1000000),(141387/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(87311289/125000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(171459447593/250000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(764083/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(147581810637/200000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(734906616959/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(23536465379/31250000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(150540829/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(9861/62500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (87311289/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (171459447593/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (764083/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (147581810637/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (734906616959/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (23536465379/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (150540829/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (9861/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 2 3 5 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 2 4 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 4 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (3,5,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 7 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation39 : Relation := .six 2 5 0 4 7 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 38, 22],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 31, 24],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 32, 24],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 52, 59, 57, 19],⟨areaIndex (0,2,5),true,(123129/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 44, 60, 49, 20],⟨areaIndex (1,2,5),true,(107789/1000000)⟩⟩, .regular ⟨.polynomial 5,[62, 37, 59, 47, 12],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 40, 48, 41, 6],⟨areaIndex (1,2,3),true,(106753/1000000)⟩⟩, .regular ⟨.polynomial 7,[43, 36, 41, 40, 9],⟨areaIndex (2,4,9),true,(52157/500000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 33, 56, 44, 5],⟨areaIndex (0,3,4),true,(14827/100000)⟩⟩, .regular ⟨.polynomial 9,[4, 31, 49, 39, 10],⟨areaIndex (1,5,8),true,(115503/500000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 33, 40, 37, 12],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 0, 59, 41, 8],⟨areaIndex (0,5,8),true,(2597/25000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2597/25000)⟩, ⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (1,5,8),true,(115503/500000)⟩,
   ⟨areaIndex (0,3,4),true,(14827/100000)⟩, ⟨areaIndex (2,4,9),true,(52157/500000)⟩, ⟨areaIndex (1,2,3),true,(106753/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(107789/1000000)⟩, ⟨areaIndex (0,2,5),true,(123129/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 60, 35, 66, 42, 3, 10],⟨areaIndex (0,4,5),true,(302509/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 50, 2, 57, 43, 52, 10],⟨areaIndex (1,5,7),true,(19523/100000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 45, 40, 10, 65, 47, 16],⟨areaIndex (0,4,7),true,(11997/125000)⟩⟩, .regular ⟨.polynomial 15,[6, 45, 40, 11, 63, 50, 16],⟨areaIndex (0,3,8),true,(213/1600)⟩⟩,
   .regular ⟨.polynomial 16,[57, 47, 42, 11, 55, 51, 17],⟨areaIndex (1,3,7),true,(100463/1000000)⟩⟩, .regular ⟨.polynomial 17,[57, 45, 6, 61, 55, 48, 16],⟨areaIndex (2,4,7),true,(19523/100000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 38, 45, 46, 53, 39, 19],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 19,[74, 4, 58],⟨areaIndex (0,1,4),true,(35247/125000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 8, 43],⟨areaIndex (0,3,5),true,(66001/200000)⟩⟩, .regular ⟨.polynomial 21,[44, 2, 41],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 43, 42],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,2,5),true,(302509/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(302509/1000000)⟩, ⟨areaIndex (4,5,7),true,(70683/250000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩,
   ⟨areaIndex (0,3,5),true,(66001/200000)⟩, ⟨areaIndex (0,1,4),true,(35247/125000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩,
   ⟨areaIndex (2,4,7),true,(19523/100000)⟩, ⟨areaIndex (1,3,7),true,(100463/1000000)⟩, ⟨areaIndex (0,3,8),true,(213/1600)⟩,
   ⟨areaIndex (0,4,7),true,(11997/125000)⟩, ⟨areaIndex (1,5,7),true,(19523/100000)⟩, ⟨areaIndex (0,4,5),true,(302509/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[42, 8, 76, 80, 73, 63, 50],⟨areaIndex (4,7,8),true,(115967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[41, 8, 11, 79, 76, 60, 50],⟨areaIndex (3,7,9),true,(13419/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[40, 55, 74, 80, 18, 63, 52],⟨areaIndex (3,4,7),true,(103169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[39, 17, 16, 76, 79, 0, 6],⟨areaIndex (3,7,8),true,(29239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 47, 75, 76, 86, 72, 71],⟨areaIndex (1,2,7),true,(57819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[35, 58, 67, 0, 71, 66, 55],⟨areaIndex (3,4,7),true,(104249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[34, 8, 17, 70, 73, 23, 60],⟨areaIndex (2,7,9),true,(115127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[35, 21, 22, 70, 25, 68, 67],⟨areaIndex (2,3,8),true,(295661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 56, 63, 0, 9, 12],⟨areaIndex (0,5,8),true,(13253/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[9, 57, 64, 1, 28, 46, 44],⟨areaIndex (0,8,9),false,(187903/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[10, 58, 65, 2, 43, 41],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,8,9),false,(187903/250000)⟩, ⟨areaIndex (0,5,8),true,(13253/100000)⟩,
   ⟨areaIndex (2,3,8),true,(295661/1000000)⟩, ⟨areaIndex (2,7,9),true,(115127/1000000)⟩, ⟨areaIndex (3,4,7),true,(104249/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57819/500000)⟩, ⟨areaIndex (3,7,8),true,(29239/250000)⟩, ⟨areaIndex (3,4,7),true,(103169/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(13419/100000)⟩, ⟨areaIndex (4,7,8),true,(115967/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[11, 59, 66, 3, 29, 40],⟨areaIndex (1,3,8),false,(573113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[12, 60, 67, 4, 73, 38],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[13, 61, 68, 5, 71, 65],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[40, 16, 70, 21, 96, 19, 95],⟨areaIndex (0,1,7),true,(22587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[41, 17, 71, 22, 94, 16],⟨areaIndex (0,2,7),true,(35051/250000)⟩⟩, .regular ⟨.polynomial 25,[69, 12],⟨areaIndex (2,3,5),true,(358403/500000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 16],⟨areaIndex (2,4,5),true,(715817/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 9, 66],⟨areaIndex (0,3,5),true,(71731/200000)⟩⟩,
   .regular ⟨.polynomial 28,[95, 90, 17],⟨areaIndex (0,3,9),true,(32019/100000)⟩⟩, .regular ⟨.polynomial 29,[15, 82, 73],⟨areaIndex (1,2,8),true,(150819/500000)⟩⟩,
   .regular ⟨.polynomial 0,[49, 84, 7],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩, .regular ⟨.polynomial 30,[86, 84, 21],⟨areaIndex (1,4,8),true,(301967/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(301967/1000000)⟩, ⟨areaIndex (1,5,8),false,(50281/100000)⟩, ⟨areaIndex (1,2,8),true,(150819/500000)⟩,
   ⟨areaIndex (0,3,9),true,(32019/100000)⟩, ⟨areaIndex (0,3,5),true,(71731/200000)⟩, ⟨areaIndex (2,4,5),true,(715817/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(358403/500000)⟩, ⟨areaIndex (0,2,7),true,(35051/250000)⟩, ⟨areaIndex (0,1,7),true,(22587/200000)⟩,
   ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,4,8),false,(483577/1000000)⟩, ⟨areaIndex (1,3,8),false,(573113/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[79, 16, 67],⟨areaIndex (2,5,9),true,(301127/1000000)⟩⟩, .regular ⟨.polynomial 32,[72, 20, 69],⟨areaIndex (3,5,7),true,(75739/250000)⟩⟩,
   .regular ⟨.polynomial 5,[107, 42, 104, 92, 57],⟨areaIndex (0,2,9),true,(11961/125000)⟩⟩, .regular ⟨.polynomial 7,[87, 2, 85, 8, 26],⟨areaIndex (2,4,9),true,(112713/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[106, 77, 100, 88, 14],⟨areaIndex (0,3,4),true,(78121/500000)⟩⟩, .regular ⟨.polynomial 33,[29, 76, 9, 83, 28],⟨areaIndex (0,5,8),true,(70671/500000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 77, 84, 81, 29],⟨areaIndex (4,5,8),true,(25501/250000)⟩⟩, .regular ⟨.polynomial 34,[9, 0, 7, 85, 17],⟨areaIndex (1,5,8),true,(118923/500000)⟩⟩,
   .regular ⟨.polynomial 35,[92, 42, 83, 26, 14, 95, 57],⟨areaIndex (1,3,7),true,(57021/500000)⟩⟩, .regular ⟨.polynomial 13,[14, 94, 2, 27, 87, 96, 19],⟨areaIndex (1,5,7),true,(6741/31250)⟩⟩,
   .regular ⟨.polynomial 14,[5, 89, 27, 34, 109, 15, 33],⟨areaIndex (0,4,7),true,(124187/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 89, 84, 35, 107, 17, 60],⟨areaIndex (0,3,8),true,(156977/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(156977/1000000)⟩, ⟨areaIndex (0,4,7),true,(124187/1000000)⟩, ⟨areaIndex (1,5,7),true,(6741/31250)⟩,
   ⟨areaIndex (1,3,7),true,(57021/500000)⟩, ⟨areaIndex (1,5,8),true,(118923/500000)⟩, ⟨areaIndex (4,5,8),true,(25501/250000)⟩,
   ⟨areaIndex (0,5,8),true,(70671/500000)⟩, ⟨areaIndex (0,3,4),true,(78121/500000)⟩, ⟨areaIndex (2,4,9),true,(112713/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(11961/125000)⟩, ⟨areaIndex (3,5,7),true,(75739/250000)⟩, ⟨areaIndex (2,5,9),true,(301127/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[100, 88, 5, 30, 12, 91, 13],⟨areaIndex (2,4,7),true,(207673/1000000)⟩⟩, .regular ⟨.polynomial 19,[21, 2, 100],⟨areaIndex (0,1,4),true,(165061/500000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 8, 85],⟨areaIndex (0,3,5),true,(391319/1000000)⟩⟩, .regular ⟨.polynomial 36,[111, 9, 8],⟨areaIndex (0,4,5),true,(168173/500000)⟩⟩,
   .regular ⟨.polynomial 37,[67, 16, 9],⟨areaIndex (1,5,8),false,(238803/500000)⟩⟩, .regular ⟨.polynomial 22,[10, 39, 85],⟨areaIndex (4,5,7),true,(310971/1000000)⟩⟩,
   .support 38 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [20, 29] ⟨areaIndex (1,2,3),true,(33163/250000)⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(168173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[85, 11, 119, 28, 116, 20, 93],⟨areaIndex (4,7,8),true,(59401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[84, 8, 10, 28, 24, 103, 93],⟨areaIndex (3,7,9),true,(146519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[81, 15, 16, 118, 121, 39, 20],⟨areaIndex (3,7,8),true,(60107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 89, 117, 118, 128, 25, 113],⟨areaIndex (1,2,7),true,(23763/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23763/200000)⟩, ⟨areaIndex (3,7,8),true,(60107/500000)⟩, ⟨areaIndex (3,7,9),true,(146519/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59401/500000)⟩, ⟨areaIndex (0,2,5),true,(168173/500000)⟩, ⟨areaIndex (1,2,3),true,(33163/250000)⟩,
   ⟨areaIndex (4,5,7),true,(310971/1000000)⟩, ⟨areaIndex (1,5,8),false,(238803/500000)⟩, ⟨areaIndex (0,4,5),true,(168173/500000)⟩,
   ⟨areaIndex (0,3,5),true,(391319/1000000)⟩, ⟨areaIndex (0,1,4),true,(165061/500000)⟩, ⟨areaIndex (2,4,7),true,(207673/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[36, 100, 109, 0, 113, 108, 97],⟨areaIndex (3,4,7),true,(6531/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[76, 7, 15, 112, 115, 21, 24],⟨areaIndex (2,7,9),true,(119779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[77, 19, 18, 26, 7, 110, 32],⟨areaIndex (2,3,8),true,(325033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[50, 98, 105, 0, 7, 12],⟨areaIndex (0,5,8),true,(7743/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[51, 99, 106, 1, 25, 88, 86],⟨areaIndex (0,8,9),false,(751473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[52, 100, 107, 2, 10, 81],⟨areaIndex (1,3,8),false,(285229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[79, 12, 109, 17, 135, 16, 134],⟨areaIndex (0,1,7),true,(59007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[80, 13, 110, 18, 133, 11],⟨areaIndex (0,2,7),true,(38111/250000)⟩⟩,
   .regular ⟨.polynomial 25,[108, 9],⟨areaIndex (2,3,5),true,(11251/15625)⟩⟩, .regular ⟨.polynomial 26,[109, 12],⟨areaIndex (2,4,5),true,(179663/250000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 6, 105],⟨areaIndex (0,3,5),true,(404837/1000000)⟩⟩, .regular ⟨.polynomial 28,[134, 129, 13],⟨areaIndex (0,3,9),true,(332519/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(332519/1000000)⟩, ⟨areaIndex (0,3,5),true,(404837/1000000)⟩, ⟨areaIndex (2,4,5),true,(179663/250000)⟩,
   ⟨areaIndex (2,3,5),true,(11251/15625)⟩, ⟨areaIndex (0,2,7),true,(38111/250000)⟩, ⟨areaIndex (0,1,7),true,(59007/500000)⟩,
   ⟨areaIndex (1,3,8),false,(285229/500000)⟩, ⟨areaIndex (0,8,9),false,(751473/1000000)⟩, ⟨areaIndex (0,5,8),true,(7743/50000)⟩,
   ⟨areaIndex (2,3,8),true,(325033/1000000)⟩, ⟨areaIndex (2,7,9),true,(119779/1000000)⟩, ⟨areaIndex (3,4,7),true,(6531/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[12, 121, 112],⟨areaIndex (1,2,8),true,(60963/200000)⟩⟩, .regular ⟨.polynomial 30,[124, 122, 16],⟨areaIndex (1,4,8),true,(152401/500000)⟩⟩,
   .regular ⟨.polynomial 31,[117, 12, 105],⟨areaIndex (2,5,9),true,(305779/1000000)⟩⟩, .regular ⟨.polynomial 32,[110, 16, 107],⟨areaIndex (3,5,7),true,(153107/500000)⟩⟩,
   .regular ⟨.polynomial 5,[145, 36, 142, 130, 95],⟨areaIndex (0,2,9),true,(19339/200000)⟩⟩, .regular ⟨.polynomial 7,[125, 2, 123, 7, 64],⟨areaIndex (2,4,9),true,(113611/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 113, 7, 120, 65],⟨areaIndex (0,5,8),true,(79509/500000)⟩⟩, .regular ⟨.polynomial 10,[9, 114, 121, 118, 66],⟨areaIndex (4,5,8),true,(20459/200000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 0, 6, 122, 54],⟨areaIndex (1,5,8),true,(48067/200000)⟩⟩, .regular ⟨.polynomial 35,[129, 35, 120, 21, 12, 132, 94],⟨areaIndex (1,3,7),true,(3671/31250)⟩⟩,
   .regular ⟨.polynomial 13,[12, 131, 2, 22, 124, 133, 56],⟨areaIndex (1,5,7),true,(216999/1000000)⟩⟩, .regular ⟨.polynomial 14,[42, 126, 22, 27, 146, 13, 70],⟨areaIndex (0,4,7),true,(64229/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(64229/500000)⟩, ⟨areaIndex (1,5,7),true,(216999/1000000)⟩, ⟨areaIndex (1,3,7),true,(3671/31250)⟩,
   ⟨areaIndex (1,5,8),true,(48067/200000)⟩, ⟨areaIndex (4,5,8),true,(20459/200000)⟩, ⟨areaIndex (0,5,8),true,(79509/500000)⟩,
   ⟨areaIndex (2,4,9),true,(113611/1000000)⟩, ⟨areaIndex (0,2,9),true,(19339/200000)⟩, ⟨areaIndex (3,5,7),true,(153107/500000)⟩,
   ⟨areaIndex (2,5,9),true,(305779/1000000)⟩, ⟨areaIndex (1,4,8),true,(152401/500000)⟩, ⟨areaIndex (1,2,8),true,(60963/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[43, 126, 121, 28, 144, 15, 97],⟨areaIndex (0,3,8),true,(16089/100000)⟩⟩, .regular ⟨.polynomial 39,[1, 127, 28, 29, 145, 128, 98],⟨areaIndex (0,7,8),true,(95791/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[138, 126, 6, 26, 12, 129, 33],⟨areaIndex (2,4,7),true,(6873/31250)⟩⟩, .regular ⟨.polynomial 19,[20, 3, 138],⟨areaIndex (0,1,4),true,(21217/62500)⟩⟩,
   .regular ⟨.polynomial 20,[3, 9, 123],⟨areaIndex (0,3,5),true,(103227/250000)⟩⟩, .regular ⟨.polynomial 36,[149, 10, 9],⟨areaIndex (0,4,5),true,(354313/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[105, 16, 10],⟨areaIndex (1,5,8),false,(5931/12500)⟩⟩, .regular ⟨.polynomial 22,[11, 34, 123],⟨areaIndex (4,5,7),true,(314097/1000000)⟩⟩,
   .support 38 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 26] ⟨areaIndex (1,2,3),true,(3371/25000)⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(354313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[123, 12, 157, 27, 154, 20, 131],⟨areaIndex (4,7,8),true,(119153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[122, 8, 11, 27, 23, 141, 131],⟨areaIndex (3,7,9),true,(30551/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(30551/200000)⟩, ⟨areaIndex (4,7,8),true,(119153/1000000)⟩, ⟨areaIndex (0,2,5),true,(354313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3371/25000)⟩, ⟨areaIndex (4,5,7),true,(314097/1000000)⟩, ⟨areaIndex (1,5,8),false,(5931/12500)⟩,
   ⟨areaIndex (0,4,5),true,(354313/1000000)⟩, ⟨areaIndex (0,3,5),true,(103227/250000)⟩, ⟨areaIndex (0,1,4),true,(21217/62500)⟩,
   ⟨areaIndex (2,4,7),true,(6873/31250)⟩, ⟨areaIndex (0,7,8),true,(95791/1000000)⟩, ⟨areaIndex (0,3,8),true,(16089/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[119, 16, 17, 156, 159, 35, 20],⟨areaIndex (3,7,8),true,(120911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 127, 155, 11, 166, 24, 151],⟨areaIndex (1,2,7),true,(119213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[113, 6, 15, 149, 152, 20, 23],⟨areaIndex (2,7,9),true,(3013/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[114, 19, 18, 25, 168, 126, 125],⟨areaIndex (0,2,8),false,(731957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[115, 20, 19, 26, 7, 148, 31],⟨areaIndex (2,3,8),true,(328343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[88, 136, 143, 0, 7, 12],⟨areaIndex (0,5,8),true,(163343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[89, 137, 144, 1, 25, 126, 124],⟨areaIndex (0,8,9),false,(75137/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[90, 138, 145, 2, 10, 119],⟨areaIndex (1,3,8),false,(570233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[117, 12, 147, 17, 173, 16, 172],⟨areaIndex (0,1,7),true,(119001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[118, 13, 148, 18, 171, 11],⟨areaIndex (0,2,7),true,(80803/500000)⟩⟩,
   .regular ⟨.polynomial 25,[146, 9],⟨areaIndex (2,3,5),true,(720761/1000000)⟩⟩, .regular ⟨.polynomial 26,[147, 12],⟨areaIndex (2,4,5),true,(719003/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(719003/1000000)⟩, ⟨areaIndex (2,3,5),true,(720761/1000000)⟩, ⟨areaIndex (0,2,7),true,(80803/500000)⟩,
   ⟨areaIndex (0,1,7),true,(119001/1000000)⟩, ⟨areaIndex (1,3,8),false,(570233/1000000)⟩, ⟨areaIndex (0,8,9),false,(75137/100000)⟩,
   ⟨areaIndex (0,5,8),true,(163343/1000000)⟩, ⟨areaIndex (2,3,8),true,(328343/1000000)⟩, ⟨areaIndex (0,2,8),false,(731957/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(3013/25000)⟩, ⟨areaIndex (1,2,7),true,(119213/1000000)⟩, ⟨areaIndex (3,7,8),true,(120911/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 27,[23, 6, 143],⟨areaIndex (0,3,5),true,(417233/1000000)⟩⟩, .regular ⟨.polynomial 28,[172, 167, 13],⟨areaIndex (0,3,9),true,(67751/200000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 159, 150],⟨areaIndex (1,2,8),true,(305213/1000000)⟩⟩, .regular ⟨.polynomial 30,[162, 160, 16],⟨areaIndex (1,4,8),true,(305153/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[155, 13, 143],⟨areaIndex (2,5,9),true,(7663/25000)⟩⟩, .regular ⟨.polynomial 32,[148, 16, 145],⟨areaIndex (3,5,7),true,(306911/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[183, 36, 180, 168, 133],⟨areaIndex (0,2,9),true,(96803/1000000)⟩⟩, .regular ⟨.polynomial 40,[184, 157, 21, 4, 15],⟨areaIndex (1,2,5),true,(18319/100000)⟩⟩,
   .regular ⟨.polynomial 7,[164, 3, 162, 8, 103],⟨areaIndex (2,4,9),true,(7109/62500)⟩⟩, .regular ⟨.polynomial 33,[23, 152, 8, 159, 104],⟨areaIndex (0,5,8),true,(164673/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 38, 170, 160, 131],⟨areaIndex (1,5,8),true,(60223/250000)⟩⟩, .regular ⟨.polynomial 10,[11, 154, 161, 158, 106],⟨areaIndex (4,5,8),true,(102331/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(102331/1000000)⟩, ⟨areaIndex (1,5,8),true,(60223/250000)⟩, ⟨areaIndex (0,5,8),true,(164673/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(7109/62500)⟩, ⟨areaIndex (1,2,5),true,(18319/100000)⟩, ⟨areaIndex (0,2,9),true,(96803/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(306911/1000000)⟩, ⟨areaIndex (2,5,9),true,(7663/25000)⟩, ⟨areaIndex (1,4,8),true,(305153/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(305213/1000000)⟩, ⟨areaIndex (0,3,9),true,(67751/200000)⟩, ⟨areaIndex (0,3,5),true,(417233/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 35,[168, 37, 159, 22, 13, 171, 133],⟨areaIndex (1,3,7),true,(368/3125)⟩⟩, .regular ⟨.polynomial 13,[13, 170, 1, 23, 163, 172, 95],⟨areaIndex (1,5,7),true,(217159/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[81, 165, 61, 28, 185, 14, 109],⟨areaIndex (0,4,7),true,(32641/250000)⟩⟩, .regular ⟨.polynomial 15,[82, 165, 160, 29, 183, 16, 136],⟨areaIndex (0,3,8),true,(162859/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 166, 29, 30, 184, 167, 137],⟨areaIndex (0,7,8),true,(4951/50000)⟩⟩, .regular ⟨.polynomial 17,[177, 165, 5, 27, 13, 168, 34],⟨areaIndex (2,4,7),true,(55387/250000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 3, 177],⟨areaIndex (0,1,4),true,(68513/200000)⟩⟩, .regular ⟨.polynomial 20,[3, 9, 162],⟨areaIndex (0,3,5),true,(105133/250000)⟩⟩,
   .regular ⟨.polynomial 36,[188, 10, 8],⟨areaIndex (0,4,5),true,(90001/250000)⟩⟩, .regular ⟨.polynomial 37,[144, 17, 9],⟨areaIndex (1,5,8),false,(474093/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 35, 162],⟨areaIndex (4,5,7),true,(78621/250000)⟩⟩, .support 38 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [20, 27] ⟨areaIndex (1,2,3),true,(135083/1000000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(135083/1000000)⟩, ⟨areaIndex (4,5,7),true,(78621/250000)⟩, ⟨areaIndex (1,5,8),false,(474093/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(90001/250000)⟩, ⟨areaIndex (0,3,5),true,(105133/250000)⟩, ⟨areaIndex (0,1,4),true,(68513/200000)⟩,
   ⟨areaIndex (2,4,7),true,(55387/250000)⟩, ⟨areaIndex (0,7,8),true,(4951/50000)⟩, ⟨areaIndex (0,3,8),true,(162859/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(32641/250000)⟩, ⟨areaIndex (1,5,7),true,(217159/1000000)⟩, ⟨areaIndex (1,3,7),true,(368/3125)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(90001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[162, 12, 196, 28, 193, 21, 170],⟨areaIndex (4,7,8),true,(29799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[161, 8, 11, 28, 24, 180, 170],⟨areaIndex (3,7,9),true,(3869/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[158, 15, 17, 195, 198, 74, 21],⟨areaIndex (3,7,8),true,(121079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 166, 194, 11, 205, 25, 190],⟨areaIndex (1,2,7),true,(59633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[152, 17, 18, 25, 206, 164, 163],⟨areaIndex (0,2,8),false,(1171/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[153, 18, 19, 26, 6, 186, 31],⟨areaIndex (2,3,8),true,(82213/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[126, 174, 181, 0, 6, 11],⟨areaIndex (0,5,8),true,(2598/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[127, 175, 182, 1, 25, 164, 162],⟨areaIndex (0,8,9),false,(751359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[128, 176, 183, 2, 9, 157],⟨areaIndex (1,3,8),false,(17819/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[155, 11, 185, 16, 211, 15, 210],⟨areaIndex (0,1,7),true,(119327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[156, 12, 186, 17, 209, 10],⟨areaIndex (0,2,7),true,(40921/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(40921/250000)⟩, ⟨areaIndex (0,1,7),true,(119327/1000000)⟩, ⟨areaIndex (1,3,8),false,(17819/31250)⟩,
   ⟨areaIndex (0,8,9),false,(751359/1000000)⟩, ⟨areaIndex (0,5,8),true,(2598/15625)⟩, ⟨areaIndex (2,3,8),true,(82213/250000)⟩,
   ⟨areaIndex (0,2,8),false,(1171/1600)⟩, ⟨areaIndex (1,2,7),true,(59633/500000)⟩, ⟨areaIndex (3,7,8),true,(121079/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3869/25000)⟩, ⟨areaIndex (4,7,8),true,(29799/250000)⟩, ⟨areaIndex (0,2,5),true,(90001/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[184, 8],⟨areaIndex (2,3,5),true,(720929/1000000)⟩⟩, .regular ⟨.polynomial 26,[185, 11],⟨areaIndex (2,4,5),true,(359523/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 6, 181],⟨areaIndex (0,3,5),true,(422131/1000000)⟩⟩, .regular ⟨.polynomial 28,[210, 205, 12],⟨areaIndex (0,3,9),true,(8519/25000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 197, 188],⟨areaIndex (1,2,8),true,(152633/500000)⟩⟩, .regular ⟨.polynomial 30,[200, 198, 15],⟨areaIndex (1,4,8),true,(76299/250000)⟩⟩,
   .regular ⟨.polynomial 32,[185, 14, 182],⟨areaIndex (3,5,7),true,(307079/1000000)⟩⟩, .regular ⟨.polynomial 5,[220, 34, 217, 205, 170],⟨areaIndex (0,2,9),true,(96819/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[221, 194, 19, 3, 14],⟨areaIndex (1,2,5),true,(18561/100000)⟩⟩, .regular ⟨.polynomial 33,[20, 188, 6, 195, 140],⟨areaIndex (0,5,8),true,(166763/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 34, 206, 196, 167],⟨areaIndex (1,5,8),true,(241181/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 190, 197, 194, 142],⟨areaIndex (4,5,8),true,(20467/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20467/200000)⟩, ⟨areaIndex (1,5,8),true,(241181/1000000)⟩, ⟨areaIndex (0,5,8),true,(166763/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(18561/100000)⟩, ⟨areaIndex (0,2,9),true,(96819/1000000)⟩, ⟨areaIndex (3,5,7),true,(307079/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(76299/250000)⟩, ⟨areaIndex (1,2,8),true,(152633/500000)⟩, ⟨areaIndex (0,3,9),true,(8519/25000)⟩,
   ⟨areaIndex (0,3,5),true,(422131/1000000)⟩, ⟨areaIndex (2,4,5),true,(359523/500000)⟩, ⟨areaIndex (2,3,5),true,(720929/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[204, 34, 195, 19, 11, 207, 169],⟨areaIndex (1,3,7),true,(23561/200000)⟩⟩, .regular ⟨.polynomial 13,[11, 206, 1, 20, 199, 208, 131],⟨areaIndex (1,5,7),true,(10859/50000)⟩⟩,
   .regular ⟨.polynomial 14,[117, 201, 97, 25, 221, 12, 145],⟨areaIndex (0,4,7),true,(16403/125000)⟩⟩, .regular ⟨.polynomial 15,[118, 201, 196, 26, 219, 14, 172],⟨areaIndex (0,3,8),true,(163477/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 202, 26, 27, 220, 203, 173],⟨areaIndex (0,7,8),true,(20003/200000)⟩⟩, .regular ⟨.polynomial 17,[213, 201, 5, 24, 11, 204, 31],⟨areaIndex (2,4,7),true,(887/4000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 3, 213],⟨areaIndex (0,1,4),true,(343551/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 9, 198],⟨areaIndex (0,3,5),true,(10581/25000)⟩⟩,
   .regular ⟨.polynomial 36,[224, 10, 8],⟨areaIndex (0,4,5),true,(181049/500000)⟩⟩, .regular ⟨.polynomial 37,[180, 15, 9],⟨areaIndex (1,5,8),false,(237023/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 32, 198],⟨areaIndex (4,5,7),true,(314531/1000000)⟩⟩, .support 38 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 25] ⟨areaIndex (1,2,3),true,(67557/500000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(67557/500000)⟩, ⟨areaIndex (4,5,7),true,(314531/1000000)⟩, ⟨areaIndex (1,5,8),false,(237023/500000)⟩,
   ⟨areaIndex (0,4,5),true,(181049/500000)⟩, ⟨areaIndex (0,3,5),true,(10581/25000)⟩, ⟨areaIndex (0,1,4),true,(343551/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(887/4000)⟩, ⟨areaIndex (0,7,8),true,(20003/200000)⟩, ⟨areaIndex (0,3,8),true,(163477/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(16403/125000)⟩, ⟨areaIndex (1,5,7),true,(10859/50000)⟩, ⟨areaIndex (1,3,7),true,(23561/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(181049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[198, 12, 232, 26, 229, 19, 206],⟨areaIndex (4,7,8),true,(119201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[197, 8, 11, 26, 22, 216, 206],⟨areaIndex (3,7,9),true,(155321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[33, 211, 10, 27, 130, 219, 208],⟨areaIndex (3,4,7),true,(10451/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[195, 16, 18, 232, 235, 0, 21],⟨areaIndex (3,7,8),true,(121133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 203, 231, 12, 242, 24, 227],⟨areaIndex (1,2,7),true,(119273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[189, 18, 19, 24, 243, 201, 200],⟨areaIndex (0,2,8),false,(146373/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[190, 19, 20, 25, 7, 223, 30],⟨areaIndex (2,3,8),true,(20559/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[163, 211, 218, 0, 7, 12],⟨areaIndex (0,5,8),true,(167319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[164, 212, 219, 1, 25, 201, 199],⟨areaIndex (0,8,9),false,(751357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[165, 213, 220, 2, 10, 194],⟨areaIndex (1,3,8),false,(114041/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[192, 12, 222, 17, 248, 16, 247],⟨areaIndex (0,1,7),true,(119431/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(119431/1000000)⟩, ⟨areaIndex (1,3,8),false,(114041/200000)⟩, ⟨areaIndex (0,8,9),false,(751357/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(167319/1000000)⟩, ⟨areaIndex (2,3,8),true,(20559/62500)⟩, ⟨areaIndex (0,2,8),false,(146373/200000)⟩,
   ⟨areaIndex (1,2,7),true,(119273/1000000)⟩, ⟨areaIndex (3,7,8),true,(121133/1000000)⟩, ⟨areaIndex (3,4,7),true,(10451/100000)⟩,
   ⟨areaIndex (3,7,9),true,(155321/1000000)⟩, ⟨areaIndex (4,7,8),true,(119201/1000000)⟩, ⟨areaIndex (0,2,5),true,(181049/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[193, 13, 223, 18, 246, 11],⟨areaIndex (0,2,7),true,(164293/1000000)⟩⟩, .regular ⟨.polynomial 25,[221, 8],⟨areaIndex (2,3,5),true,(720983/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[222, 12],⟨areaIndex (2,4,5),true,(719051/1000000)⟩⟩, .regular ⟨.polynomial 27,[23, 6, 218],⟨areaIndex (0,3,5),true,(105949/250000)⟩⟩,
   .regular ⟨.polynomial 28,[247, 242, 13],⟨areaIndex (0,3,9),true,(341321/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 234, 225],⟨areaIndex (1,2,8),true,(305273/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[237, 235, 16],⟨areaIndex (1,4,8),true,(305201/1000000)⟩⟩, .regular ⟨.polynomial 32,[222, 14, 219],⟨areaIndex (3,5,7),true,(307133/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[32, 18, 220],⟨areaIndex (4,5,7),true,(39317/125000)⟩⟩, .regular ⟨.polynomial 40,[258, 231, 20, 3, 14],⟨areaIndex (1,2,5),true,(18649/100000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 225, 6, 232, 177],⟨areaIndex (0,5,8),true,(16749/100000)⟩⟩, .regular ⟨.polynomial 9,[1, 35, 243, 233, 204],⟨areaIndex (1,5,8),true,(60321/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(60321/250000)⟩, ⟨areaIndex (0,5,8),true,(16749/100000)⟩, ⟨areaIndex (1,2,5),true,(18649/100000)⟩,
   ⟨areaIndex (4,5,7),true,(39317/125000)⟩, ⟨areaIndex (3,5,7),true,(307133/1000000)⟩, ⟨areaIndex (1,4,8),true,(305201/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(305273/1000000)⟩, ⟨areaIndex (0,3,9),true,(341321/1000000)⟩, ⟨areaIndex (0,3,5),true,(105949/250000)⟩,
   ⟨areaIndex (2,4,5),true,(719051/1000000)⟩, ⟨areaIndex (2,3,5),true,(720983/1000000)⟩, ⟨areaIndex (0,2,7),true,(164293/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[240, 34, 231, 18, 10, 243, 205],⟨areaIndex (1,3,7),true,(58907/500000)⟩⟩, .regular ⟨.polynomial 14,[152, 236, 21, 24, 256, 10, 180],⟨areaIndex (0,4,7),true,(8217/62500)⟩⟩,
   .regular ⟨.polynomial 15,[153, 236, 231, 25, 254, 12, 207],⟨areaIndex (0,3,8),true,(20463/125000)⟩⟩, .regular ⟨.polynomial 39,[1, 237, 25, 26, 255, 238, 208],⟨areaIndex (0,7,8),true,(100379/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[248, 236, 40, 22, 9, 239, 30],⟨areaIndex (2,4,7),true,(110887/500000)⟩⟩, .regular ⟨.polynomial 20,[2, 6, 232],⟨areaIndex (0,3,5),true,(212097/500000)⟩⟩,
   .regular ⟨.polynomial 36,[258, 7, 42],⟨areaIndex (0,4,5),true,(14513/40000)⟩⟩, .regular ⟨.polynomial 37,[214, 12, 43],⟨areaIndex (1,5,8),false,(474041/1000000)⟩⟩,
   .support 38 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [14, 21] ⟨areaIndex (1,2,3),true,(67559/500000)⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (0,2,5),true,(14513/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[231, 9, 265, 22, 262, 15, 239],⟨areaIndex (4,7,8),true,(59601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[230, 6, 9, 22, 18, 249, 239],⟨areaIndex (3,7,9),true,(38867/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(38867/250000)⟩, ⟨areaIndex (4,7,8),true,(59601/500000)⟩, ⟨areaIndex (0,2,5),true,(14513/40000)⟩,
   ⟨areaIndex (1,2,3),true,(67559/500000)⟩, ⟨areaIndex (1,5,8),false,(474041/1000000)⟩, ⟨areaIndex (0,4,5),true,(14513/40000)⟩,
   ⟨areaIndex (0,3,5),true,(212097/500000)⟩, ⟨areaIndex (2,4,7),true,(110887/500000)⟩, ⟨areaIndex (0,7,8),true,(100379/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(20463/125000)⟩, ⟨areaIndex (0,4,7),true,(8217/62500)⟩, ⟨areaIndex (1,3,7),true,(58907/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[29, 244, 8, 23, 163, 252, 241],⟨areaIndex (3,4,7),true,(104523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[228, 49, 14, 265, 268, 0, 17],⟨areaIndex (3,7,8),true,(121153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[28, 236, 264, 10, 275, 20, 260],⟨areaIndex (1,2,7),true,(59637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[222, 51, 15, 20, 6, 255, 25],⟨areaIndex (2,3,8),true,(164483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[195, 243, 250, 0, 6, 10],⟨areaIndex (0,5,8),true,(167687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[222, 20, 252, 12, 275, 7],⟨areaIndex (0,2,7),true,(82243/500000)⟩⟩,
   .regular ⟨.polynomial 25,[250, 4],⟨areaIndex (2,3,5),true,(721003/1000000)⟩⟩, .regular ⟨.polynomial 26,[251, 8],⟨areaIndex (2,4,5),true,(179763/250000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 3, 247],⟨areaIndex (0,3,5),true,(424391/1000000)⟩⟩, .regular ⟨.polynomial 28,[276, 271, 9],⟨areaIndex (0,3,9),true,(85367/250000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 263, 254],⟨areaIndex (1,2,8),true,(152637/500000)⟩⟩, .regular ⟨.polynomial 30,[266, 264, 12],⟨areaIndex (1,4,8),true,(152601/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(152601/500000)⟩, ⟨areaIndex (1,2,8),true,(152637/500000)⟩, ⟨areaIndex (0,3,9),true,(85367/250000)⟩,
   ⟨areaIndex (0,3,5),true,(424391/1000000)⟩, ⟨areaIndex (2,4,5),true,(179763/250000)⟩, ⟨areaIndex (2,3,5),true,(721003/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(82243/500000)⟩, ⟨areaIndex (0,5,8),true,(167687/1000000)⟩, ⟨areaIndex (2,3,8),true,(164483/500000)⟩,
   ⟨areaIndex (1,2,7),true,(59637/500000)⟩, ⟨areaIndex (3,7,8),true,(121153/1000000)⟩, ⟨areaIndex (3,4,7),true,(104523/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[251, 10, 248],⟨areaIndex (3,5,7),true,(307153/1000000)⟩⟩, .regular ⟨.polynomial 40,[286, 259, 15, 2, 42],⟨areaIndex (1,2,5),true,(93397/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 253, 5, 260, 205],⟨areaIndex (0,5,8),true,(41937/250000)⟩⟩, .regular ⟨.polynomial 9,[1, 63, 271, 261, 232],⟨areaIndex (1,5,8),true,(241319/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 255, 262, 259, 207],⟨areaIndex (4,5,8),true,(1599/15625)⟩⟩, .regular ⟨.polynomial 13,[9, 270, 0, 14, 263, 272, 195],⟨areaIndex (1,5,7),true,(217183/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[181, 265, 17, 20, 285, 10, 209],⟨areaIndex (0,4,7),true,(131561/1000000)⟩⟩, .regular ⟨.polynomial 15,[182, 265, 260, 21, 283, 12, 236],⟨areaIndex (0,3,8),true,(163783/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 266, 21, 22, 284, 267, 237],⟨areaIndex (0,7,8),true,(50253/500000)⟩⟩, .regular ⟨.polynomial 17,[277, 265, 4, 18, 9, 268, 25],⟨areaIndex (2,4,7),true,(221777/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 7, 261],⟨areaIndex (0,3,5),true,(424531/1000000)⟩⟩, .regular ⟨.polynomial 36,[287, 8, 6],⟨areaIndex (0,4,5),true,(90771/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(90771/250000)⟩, ⟨areaIndex (0,3,5),true,(424531/1000000)⟩, ⟨areaIndex (2,4,7),true,(221777/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(50253/500000)⟩, ⟨areaIndex (0,3,8),true,(163783/1000000)⟩, ⟨areaIndex (0,4,7),true,(131561/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(217183/1000000)⟩, ⟨areaIndex (4,5,8),true,(1599/15625)⟩, ⟨areaIndex (1,5,8),true,(241319/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(41937/250000)⟩, ⟨areaIndex (1,2,5),true,(93397/500000)⟩, ⟨areaIndex (3,5,7),true,(307153/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[243, 12, 7],⟨areaIndex (1,5,8),false,(474039/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 26, 261],⟨areaIndex (4,5,7),true,(157269/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (0,2,5),true,(90771/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[258, 5, 8, 21, 17, 277, 267],⟨areaIndex (3,7,9),true,(77753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[57, 272, 7, 22, 191, 280, 269],⟨areaIndex (3,4,7),true,(104527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[256, 12, 14, 293, 296, 0, 16],⟨areaIndex (3,7,8),true,(3029/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[249, 13, 14, 18, 303, 261, 260],⟨areaIndex (0,2,8),false,(731863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[250, 14, 15, 19, 34, 283, 24],⟨areaIndex (2,3,8),true,(164487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[223, 271, 278, 0, 5, 9],⟨areaIndex (0,5,8),true,(83909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[250, 7, 280, 11, 303, 6],⟨areaIndex (0,2,7),true,(20569/125000)⟩⟩,
   .regular ⟨.polynomial 25,[278, 4],⟨areaIndex (2,3,5),true,(72101/100000)⟩⟩, .regular ⟨.polynomial 27,[15, 2, 274],⟨areaIndex (0,3,5),true,(424601/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(424601/1000000)⟩, ⟨areaIndex (2,3,5),true,(72101/100000)⟩, ⟨areaIndex (0,2,7),true,(20569/125000)⟩,
   ⟨areaIndex (0,5,8),true,(83909/500000)⟩, ⟨areaIndex (2,3,8),true,(164487/500000)⟩, ⟨areaIndex (0,2,8),false,(731863/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3029/25000)⟩, ⟨areaIndex (3,4,7),true,(104527/1000000)⟩, ⟨areaIndex (3,7,9),true,(77753/500000)⟩,
   ⟨areaIndex (0,2,5),true,(90771/250000)⟩, ⟨areaIndex (4,5,7),true,(157269/500000)⟩, ⟨areaIndex (1,5,8),false,(474039/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 28,[303, 298, 8],⟨areaIndex (0,3,9),true,(170753/500000)⟩⟩, .regular ⟨.polynomial 32,[276, 7, 273],⟨areaIndex (3,5,7),true,(7679/25000)⟩⟩,
   .regular ⟨.polynomial 40,[311, 284, 11, 27, 7],⟨areaIndex (1,2,5),true,(93451/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 278, 3, 285, 230],⟨areaIndex (0,5,8),true,(167839/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 23, 296, 286, 257],⟨areaIndex (1,5,8),true,(60333/250000)⟩⟩, .regular ⟨.polynomial 14,[204, 288, 12, 14, 308, 33, 232],⟨areaIndex (0,4,7),true,(16449/125000)⟩⟩,
   .regular ⟨.polynomial 15,[205, 288, 283, 15, 306, 7, 259],⟨areaIndex (0,3,8),true,(163811/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 289, 44, 16, 307, 290, 260],⟨areaIndex (0,7,8),true,(100551/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[300, 288, 27, 41, 32, 291, 19],⟨areaIndex (2,4,7),true,(110889/500000)⟩⟩, .regular ⟨.polynomial 20,[2, 5, 284],⟨areaIndex (0,3,5),true,(8493/20000)⟩⟩,
   .regular ⟨.polynomial 36,[310, 6, 29],⟨areaIndex (0,4,5),true,(14527/40000)⟩⟩, .regular ⟨.polynomial 23,[0],⟨areaIndex (0,2,5),true,(14527/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(14527/40000)⟩, ⟨areaIndex (0,4,5),true,(14527/40000)⟩, ⟨areaIndex (0,3,5),true,(8493/20000)⟩,
   ⟨areaIndex (2,4,7),true,(110889/500000)⟩, ⟨areaIndex (0,7,8),true,(100551/1000000)⟩, ⟨areaIndex (0,3,8),true,(163811/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(16449/125000)⟩, ⟨areaIndex (1,5,8),true,(60333/250000)⟩, ⟨areaIndex (0,5,8),true,(167839/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(93451/500000)⟩, ⟨areaIndex (3,5,7),true,(7679/25000)⟩, ⟨areaIndex (0,3,9),true,(170753/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[279, 3, 6, 14, 11, 298, 288],⟨areaIndex (3,7,9),true,(38879/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[18, 293, 5, 15, 212, 301, 290],⟨areaIndex (3,4,7),true,(104529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[277, 33, 10, 314, 317, 0, 12],⟨areaIndex (3,7,8),true,(60581/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[270, 34, 10, 39, 54, 303, 16],⟨areaIndex (2,3,8),true,(20561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[243, 291, 298, 0, 4, 6],⟨areaIndex (0,5,8),true,(167863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[270, 27, 300, 8, 323, 5],⟨areaIndex (0,2,7),true,(6583/40000)⟩⟩,
   .regular ⟨.polynomial 25,[298, 3],⟨areaIndex (2,3,5),true,(180253/250000)⟩⟩, .regular ⟨.polynomial 27,[12, 2, 294],⟨areaIndex (0,3,5),true,(212337/500000)⟩⟩,
   .regular ⟨.polynomial 28,[323, 318, 7],⟨areaIndex (0,3,9),true,(85379/250000)⟩⟩, .regular ⟨.polynomial 40,[330, 303, 9, 46, 26],⟨areaIndex (1,2,5),true,(9347/50000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 297, 2, 304, 249],⟨areaIndex (0,5,8),true,(167871/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 42, 315, 305, 276],⟨areaIndex (1,5,8),true,(30167/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(30167/125000)⟩, ⟨areaIndex (0,5,8),true,(167871/1000000)⟩, ⟨areaIndex (1,2,5),true,(9347/50000)⟩,
   ⟨areaIndex (0,3,9),true,(85379/250000)⟩, ⟨areaIndex (0,3,5),true,(212337/500000)⟩, ⟨areaIndex (2,3,5),true,(180253/250000)⟩,
   ⟨areaIndex (0,2,7),true,(6583/40000)⟩, ⟨areaIndex (0,5,8),true,(167863/1000000)⟩, ⟨areaIndex (2,3,8),true,(20561/62500)⟩,
   ⟨areaIndex (3,7,8),true,(60581/500000)⟩, ⟨areaIndex (3,4,7),true,(104529/1000000)⟩, ⟨areaIndex (3,7,9),true,(38879/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 14,[223, 307, 10, 12, 327, 52, 251],⟨areaIndex (0,4,7),true,(131603/1000000)⟩⟩, .regular ⟨.polynomial 15,[224, 307, 302, 13, 325, 6, 278],⟨areaIndex (0,3,8),true,(163821/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 3, 301],⟨areaIndex (0,3,5),true,(106173/250000)⟩⟩, .regular ⟨.polynomial 36,[327, 4, 46],⟨areaIndex (0,4,5),true,(363207/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (0,2,5),true,(363207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[296, 20, 4, 11, 8, 315, 305],⟨areaIndex (3,7,9),true,(155519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[285, 49, 6, 54, 69, 318, 11],⟨areaIndex (2,3,8),true,(328977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[258, 306, 313, 0, 2, 4],⟨areaIndex (0,5,8),true,(4197/25000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 0, 307],⟨areaIndex (0,3,5),true,(424701/1000000)⟩⟩, .regular ⟨.polynomial 28,[336, 331, 3],⟨areaIndex (0,3,9),true,(341519/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 309, 1, 316, 261],⟨areaIndex (0,5,8),true,(83941/500000)⟩⟩, .regular ⟨.polynomial 36,[335, 0, 54],⟨areaIndex (0,4,5),true,(181609/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(181609/500000)⟩, ⟨areaIndex (0,5,8),true,(83941/500000)⟩, ⟨areaIndex (0,3,9),true,(341519/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(424701/1000000)⟩, ⟨areaIndex (0,5,8),true,(4197/25000)⟩, ⟨areaIndex (2,3,8),true,(328977/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(155519/1000000)⟩, ⟨areaIndex (0,2,5),true,(363207/1000000)⟩, ⟨areaIndex (0,4,5),true,(363207/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(106173/250000)⟩, ⟨areaIndex (0,3,8),true,(163821/1000000)⟩, ⟨areaIndex (0,4,7),true,(131603/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[0],⟨areaIndex (0,2,5),true,(181609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[290, 47, 320, 28, 343, 0],⟨areaIndex (0,2,7),true,(82293/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(82293/500000)⟩, ⟨areaIndex (0,2,5),true,(181609/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(82293/500000)⟩, ⟨areaIndex (0,3,9),true,(341519/1000000)⟩, ⟨areaIndex (1,2,8),true,(152637/500000)⟩,
   ⟨areaIndex (1,4,8),true,(152601/500000)⟩, ⟨areaIndex (1,5,7),true,(217183/1000000)⟩, ⟨areaIndex (2,4,7),true,(110889/500000)⟩,
   ⟨areaIndex (4,5,7),true,(157269/500000)⟩, ⟨areaIndex (4,5,8),true,(1599/15625)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppStage1
