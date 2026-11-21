module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmphStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((697543/2000000),(7221/12500)), ((21139/200000),(143679/500000)), ((60981/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(143679/500000)), ((38007/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((24177/62500),(8181/10000)), ((181137/1000000),(590137/1000000)), ((501557/1000000),(907/1000)), ((456719/1000000),(427423/500000)), ((71/100),(1)), ((119863/1000000),(280439/500000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(858764771/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(1302457/2000000)⟩, ⟨areaIndex (0,3,5),false,(1302457/2000000)⟩, ⟨areaIndex (0,3,4),false,(249613714519/400000000000)⟩,
   ⟨areaIndex (0,2,5),false,(1148216134689/2000000000000)⟩, ⟨areaIndex (0,2,3),false,(21700023441/25000000000)⟩, ⟨areaIndex (0,1,5),false,(187135719303/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(143679/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(303761314371/500000000000)⟩, ⟨areaIndex (1,3,4),true,(356321/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(79893635817/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(4096090793/12500000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(3338573187/12500000000)⟩, ⟨areaIndex (0,2,3),true,(118572416999/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93169149119/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(150386285481/400000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (858764771/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1302457/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1302457/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (249613714519/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1148216134689/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (21700023441/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (187135719303/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (143679/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303761314371/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (356321/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (79893635817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (4096090793/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3338573187/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (118572416999/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (93169149119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (150386285481/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 0 2 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 4 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 1 3 4

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 3 4 5 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 0 2 3 5

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 2 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 5 0 2 3 4

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 7 0 1 3 4

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,1,3,5)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (0,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,2,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 1 2 3 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[43, 41, 15],⟨areaIndex (0,4,9),true,(345787/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 35, 22],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 46, 54, 51, 14],⟨areaIndex (0,2,5),true,(116537/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 36, 55, 40, 5],⟨areaIndex (0,1,4),true,(21413/200000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 26, 51, 39, 7],⟨areaIndex (0,3,7),true,(18921/125000)⟩⟩, .regular ⟨.polynomial 5,[58, 26, 50, 42, 13],⟨areaIndex (1,3,8),true,(32447/200000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 27, 51, 37, 14],⟨areaIndex (2,3,8),true,(17411/100000)⟩⟩, .regular ⟨.polynomial 7,[3, 30, 51, 44, 15],⟨areaIndex (1,4,5),true,(122161/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 31, 52, 39, 16],⟨areaIndex (2,4,5),true,(14323/100000)⟩⟩, .regular ⟨.polynomial 9,[33, 62, 50, 49, 57, 44, 10],⟨areaIndex (0,2,7),true,(1544/15625)⟩⟩,
   .regular ⟨.polynomial 10,[25, 63, 51, 47, 9, 45, 11],⟨areaIndex (0,4,7),true,(94751/500000)⟩⟩, .regular ⟨.polynomial 11,[24, 64, 52, 47, 53, 46, 12],⟨areaIndex (0,5,7),true,(166791/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(166791/1000000)⟩, ⟨areaIndex (0,4,7),true,(94751/500000)⟩, ⟨areaIndex (0,2,7),true,(1544/15625)⟩,
   ⟨areaIndex (2,4,5),true,(14323/100000)⟩, ⟨areaIndex (1,4,5),true,(122161/1000000)⟩, ⟨areaIndex (2,3,8),true,(17411/100000)⟩,
   ⟨areaIndex (1,3,8),true,(32447/200000)⟩, ⟨areaIndex (0,3,7),true,(18921/125000)⟩, ⟨areaIndex (0,1,4),true,(21413/200000)⟩,
   ⟨areaIndex (0,2,5),true,(116537/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,4,9),true,(345787/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 6, 37, 49, 39, 47, 17],⟨areaIndex (4,7,8),true,(77313/500000)⟩⟩, .regular ⟨.polynomial 13,[59, 40, 32, 62, 58, 4, 13],⟨areaIndex (0,5,8),true,(67539/500000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 39, 35, 53, 8, 42, 12],⟨areaIndex (2,3,7),true,(127081/1000000)⟩⟩, .regular ⟨.polynomial 15,[68, 2, 62, 47, 11, 33, 18],⟨areaIndex (0,7,8),true,(22043/200000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 0, 41],⟨areaIndex (0,2,8),true,(302031/1000000)⟩⟩, .regular ⟨.polynomial 17,[62, 3, 36],⟨areaIndex (0,3,5),true,(160539/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 59, 33],⟨areaIndex (0,4,9),true,(187751/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 60, 32],⟨areaIndex (0,5,9),true,(352791/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 55, 5],⟨areaIndex (1,2,3),true,(313081/1000000)⟩⟩, .regular ⟨.polynomial 21,[49, 46, 8],⟨areaIndex (2,4,8),true,(170313/500000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 40, 9],⟨areaIndex (3,4,7),true,(170313/500000)⟩⟩, .support 23 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [49, 29] ⟨areaIndex (0,2,9),true,(6337/62500)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(6337/62500)⟩, ⟨areaIndex (3,4,7),true,(170313/500000)⟩, ⟨areaIndex (2,4,8),true,(170313/500000)⟩,
   ⟨areaIndex (1,2,3),true,(313081/1000000)⟩, ⟨areaIndex (0,5,9),true,(352791/1000000)⟩, ⟨areaIndex (0,4,9),true,(187751/500000)⟩,
   ⟨areaIndex (0,3,5),true,(160539/500000)⟩, ⟨areaIndex (0,2,8),true,(302031/1000000)⟩, ⟨areaIndex (0,7,8),true,(22043/200000)⟩,
   ⟨areaIndex (2,3,7),true,(127081/1000000)⟩, ⟨areaIndex (0,5,8),true,(67539/500000)⟩, ⟨areaIndex (4,7,8),true,(77313/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(313081/1000000)⟩⟩, .regular ⟨.polynomial 25,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[17],⟨areaIndex (2,3,4),false,(85677/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[34, 46, 13, 72, 37, 36],⟨areaIndex (0,2,8),false,(28083/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[35, 47, 14, 73, 36, 72],⟨areaIndex (0,4,8),false,(432521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[36, 48, 15, 74, 25, 32, 21],⟨areaIndex (1,4,8),false,(9471/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[37, 49, 16, 75, 79, 3, 21],⟨areaIndex (2,4,8),false,(553469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[37, 44, 72, 19, 85, 6, 69],⟨areaIndex (1,2,7),true,(124429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[37, 17, 67, 0, 83, 15, 77],⟨areaIndex (0,7,8),true,(69051/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[6, 54, 11, 26, 87, 86, 29],⟨areaIndex (0,1,8),true,(52089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[7, 55, 12, 27, 83, 81],⟨areaIndex (0,4,8),true,(15927/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 56, 13, 28, 32, 17, 79],⟨areaIndex (0,5,8),true,(186231/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(186231/1000000)⟩, ⟨areaIndex (0,4,8),true,(15927/100000)⟩, ⟨areaIndex (0,1,8),true,(52089/250000)⟩,
   ⟨areaIndex (0,7,8),true,(69051/500000)⟩, ⟨areaIndex (1,2,7),true,(124429/1000000)⟩, ⟨areaIndex (2,4,8),false,(553469/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(9471/15625)⟩, ⟨areaIndex (0,4,8),false,(432521/1000000)⟩, ⟨areaIndex (0,2,8),false,(28083/40000)⟩,
   ⟨areaIndex (2,3,4),false,(85677/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(313081/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[5, 23, 61, 64, 67, 29],⟨areaIndex (2,3,7),true,(145869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[6, 24, 62, 65, 66, 57, 54],⟨areaIndex (3,7,9),true,(124253/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[83, 3, 59],⟨areaIndex (0,3,4),true,(34527/100000)⟩⟩, .regular ⟨.polynomial 28,[84, 3, 58],⟨areaIndex (0,3,5),true,(372231/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35, 81, 2],⟨areaIndex (0,3,9),true,(368621/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 76, 4],⟨areaIndex (1,2,3),true,(181649/500000)⟩⟩,
   .regular ⟨.polynomial 3,[95, 34, 94, 79, 44],⟨areaIndex (0,1,4),true,(113317/1000000)⟩⟩, .regular ⟨.polynomial 4,[96, 20, 4, 78, 46],⟨areaIndex (0,3,7),true,(5597/31250)⟩⟩,
   .regular ⟨.polynomial 31,[89, 64, 3, 65, 52],⟨areaIndex (3,8,9),true,(19303/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 68, 89, 82, 53],⟨areaIndex (1,4,5),true,(30773/250000)⟩⟩,
   .regular ⟨.polynomial 32,[90, 60, 27, 62, 17],⟨areaIndex (4,5,9),true,(1574/15625)⟩⟩, .regular ⟨.polynomial 33,[99, 77, 7, 22, 49],⟨areaIndex (0,2,5),true,(91439/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(91439/500000)⟩, ⟨areaIndex (4,5,9),true,(1574/15625)⟩, ⟨areaIndex (1,4,5),true,(30773/250000)⟩,
   ⟨areaIndex (3,8,9),true,(19303/200000)⟩, ⟨areaIndex (0,3,7),true,(5597/31250)⟩, ⟨areaIndex (0,1,4),true,(113317/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(181649/500000)⟩, ⟨areaIndex (0,3,9),true,(368621/1000000)⟩, ⟨areaIndex (0,3,5),true,(372231/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(34527/100000)⟩, ⟨areaIndex (3,7,9),true,(124253/1000000)⟩, ⟨areaIndex (2,3,7),true,(145869/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[64, 7, 62, 8, 1, 93, 56],⟨areaIndex (5,8,9),true,(62711/500000)⟩⟩, .regular ⟨.polynomial 9,[73, 102, 90, 7, 25, 84, 50],⟨areaIndex (0,2,7),true,(111061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 103, 91, 87, 31, 85, 51],⟨areaIndex (0,4,7),true,(48357/250000)⟩⟩, .regular ⟨.polynomial 11,[64, 104, 92, 87, 31, 86, 52],⟨areaIndex (0,5,7),true,(8827/50000)⟩⟩,
   .regular ⟨.polynomial 12,[80, 46, 77, 89, 30, 87, 57],⟨areaIndex (4,7,8),true,(40721/250000)⟩⟩, .regular ⟨.polynomial 13,[13, 31, 72, 102, 98, 44, 26],⟨areaIndex (0,5,8),true,(96263/500000)⟩⟩,
   .regular ⟨.polynomial 14,[91, 79, 75, 22, 48, 82, 24],⟨areaIndex (2,3,7),true,(76661/500000)⟩⟩, .regular ⟨.polynomial 35,[105, 71, 15, 33, 7, 76, 29],⟨areaIndex (0,4,8),true,(8287/40000)⟩⟩,
   .regular ⟨.polynomial 36,[87, 69, 79, 80, 47, 18, 30],⟨areaIndex (4,7,9),true,(100317/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 24, 82],⟨areaIndex (0,2,8),true,(342163/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[103, 2, 79],⟨areaIndex (0,3,4),true,(15727/40000)⟩⟩, .regular ⟨.polynomial 17,[104, 5, 78],⟨areaIndex (0,3,5),true,(189263/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(189263/500000)⟩, ⟨areaIndex (0,3,4),true,(15727/40000)⟩, ⟨areaIndex (0,2,8),true,(342163/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(100317/1000000)⟩, ⟨areaIndex (0,4,8),true,(8287/40000)⟩, ⟨areaIndex (2,3,7),true,(76661/500000)⟩,
   ⟨areaIndex (0,5,8),true,(96263/500000)⟩, ⟨areaIndex (4,7,8),true,(40721/250000)⟩, ⟨areaIndex (0,5,7),true,(8827/50000)⟩,
   ⟨areaIndex (0,4,7),true,(48357/250000)⟩, ⟨areaIndex (0,2,7),true,(111061/1000000)⟩, ⟨areaIndex (5,8,9),true,(62711/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[16, 101, 22],⟨areaIndex (0,3,9),true,(396357/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 102, 4],⟨areaIndex (0,4,9),true,(77349/200000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 103, 75],⟨areaIndex (0,5,9),true,(18127/50000)⟩⟩, .regular ⟨.polynomial 20,[31, 98, 8],⟨areaIndex (1,2,3),true,(370751/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[92, 89, 11],⟨areaIndex (2,4,8),true,(87221/250000)⟩⟩, .regular ⟨.polynomial 22,[86, 83, 12],⟨areaIndex (3,4,7),true,(87221/250000)⟩⟩,
   .regular ⟨.polynomial 39,[85, 21, 17],⟨areaIndex (3,5,9),true,(314937/1000000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(370751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[40, 93, 35, 18, 7, 97, 23],⟨areaIndex (3,7,9),true,(6687/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[76, 88, 15, 114, 26, 72, 23],⟨areaIndex (1,4,8),false,(605119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[77, 89, 16, 115, 9, 3],⟨areaIndex (3,8,9),true,(101577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[77, 84, 112, 19, 125, 3, 109],⟨areaIndex (1,2,7),true,(16583/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(16583/125000)⟩, ⟨areaIndex (3,8,9),true,(101577/1000000)⟩, ⟨areaIndex (1,4,8),false,(605119/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6687/50000)⟩, ⟨areaIndex (1,2,5),true,(370751/1000000)⟩, ⟨areaIndex (3,5,9),true,(314937/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(87221/250000)⟩, ⟨areaIndex (2,4,8),true,(87221/250000)⟩, ⟨areaIndex (1,2,3),true,(370751/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(18127/50000)⟩, ⟨areaIndex (0,4,9),true,(77349/200000)⟩, ⟨areaIndex (0,3,9),true,(396357/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[77, 17, 107, 0, 38, 14, 117],⟨areaIndex (0,7,8),true,(75937/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[46, 94, 8, 66, 127, 126, 30],⟨areaIndex (0,1,8),true,(106177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[47, 95, 9, 67, 26, 14, 118],⟨areaIndex (0,5,8),true,(13689/62500)⟩⟩, .regular ⟨.polynomial 28,[120, 0, 94],⟨areaIndex (0,3,5),true,(12657/31250)⟩⟩,
   .regular ⟨.polynomial 29,[32, 117, 7],⟨areaIndex (0,3,9),true,(101461/250000)⟩⟩, .regular ⟨.polynomial 40,[96, 6, 28],⟨areaIndex (3,5,9),true,(319999/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[131, 32, 130, 115, 80],⟨areaIndex (0,1,4),true,(113671/1000000)⟩⟩, .regular ⟨.polynomial 4,[132, 13, 20, 114, 82],⟨areaIndex (0,3,7),true,(187557/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[125, 2, 3, 99, 87],⟨areaIndex (3,8,9),true,(20731/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 104, 125, 118, 89],⟨areaIndex (1,4,5),true,(24629/200000)⟩⟩,
   .regular ⟨.polynomial 32,[126, 96, 20, 98, 53],⟨areaIndex (4,5,9),true,(51577/500000)⟩⟩, .regular ⟨.polynomial 33,[135, 113, 7, 15, 85],⟨areaIndex (0,2,5),true,(54209/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(54209/250000)⟩, ⟨areaIndex (4,5,9),true,(51577/500000)⟩, ⟨areaIndex (1,4,5),true,(24629/200000)⟩,
   ⟨areaIndex (3,8,9),true,(20731/200000)⟩, ⟨areaIndex (0,3,7),true,(187557/1000000)⟩, ⟨areaIndex (0,1,4),true,(113671/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(319999/1000000)⟩, ⟨areaIndex (0,3,9),true,(101461/250000)⟩, ⟨areaIndex (0,3,5),true,(12657/31250)⟩,
   ⟨areaIndex (0,5,8),true,(13689/62500)⟩, ⟨areaIndex (0,1,8),true,(106177/500000)⟩, ⟨areaIndex (0,7,8),true,(75937/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[100, 7, 98, 8, 1, 129, 92],⟨areaIndex (5,8,9),true,(17027/125000)⟩⟩, .regular ⟨.polynomial 10,[28, 138, 126, 122, 23, 120, 86],⟨areaIndex (0,4,7),true,(198821/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[99, 139, 127, 122, 23, 121, 87],⟨areaIndex (0,5,7),true,(44457/250000)⟩⟩, .regular ⟨.polynomial 12,[115, 81, 112, 124, 22, 122, 92],⟨areaIndex (4,7,8),true,(163991/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[138, 6, 119, 140, 29, 20, 90],⟨areaIndex (0,2,4),true,(135693/500000)⟩⟩, .regular ⟨.polynomial 43,[142, 117, 30, 17, 10, 34, 92],⟨areaIndex (0,2,7),true,(11691/100000)⟩⟩,
   .regular ⟨.polynomial 14,[127, 115, 111, 18, 84, 118, 20],⟨areaIndex (2,3,7),true,(154847/1000000)⟩⟩, .regular ⟨.polynomial 35,[141, 107, 15, 26, 7, 112, 65],⟨areaIndex (0,4,8),true,(11333/50000)⟩⟩,
   .regular ⟨.polynomial 36,[123, 105, 115, 116, 83, 23, 66],⟨areaIndex (4,7,9),true,(20363/200000)⟩⟩, .regular ⟨.polynomial 16,[3, 20, 118],⟨areaIndex (0,2,8),true,(45223/125000)⟩⟩,
   .regular ⟨.polynomial 37,[139, 2, 115],⟨areaIndex (0,3,4),true,(20633/50000)⟩⟩, .regular ⟨.polynomial 38,[15, 136, 26],⟨areaIndex (0,3,9),true,(414297/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(414297/1000000)⟩, ⟨areaIndex (0,3,4),true,(20633/50000)⟩, ⟨areaIndex (0,2,8),true,(45223/125000)⟩,
   ⟨areaIndex (4,7,9),true,(20363/200000)⟩, ⟨areaIndex (0,4,8),true,(11333/50000)⟩, ⟨areaIndex (2,3,7),true,(154847/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11691/100000)⟩, ⟨areaIndex (0,2,4),true,(135693/500000)⟩, ⟨areaIndex (4,7,8),true,(163991/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(44457/250000)⟩, ⟨areaIndex (0,4,7),true,(198821/1000000)⟩, ⟨areaIndex (5,8,9),true,(17027/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[10, 137, 3],⟨areaIndex (0,4,9),true,(98409/250000)⟩⟩, .regular ⟨.polynomial 19,[10, 138, 110],⟨areaIndex (0,5,9),true,(90957/250000)⟩⟩,
   .regular ⟨.polynomial 20,[26, 133, 7],⟨areaIndex (1,2,3),true,(380511/1000000)⟩⟩, .regular ⟨.polynomial 21,[127, 124, 11],⟨areaIndex (2,4,8),true,(349991/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[121, 118, 12],⟨areaIndex (3,4,7),true,(349991/1000000)⟩⟩, .regular ⟨.polynomial 39,[120, 20, 16],⟨areaIndex (3,5,9),true,(332871/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(380511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[75, 128, 30, 13, 7, 132, 22],⟨areaIndex (3,7,9),true,(68667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[111, 123, 29, 149, 25, 107, 22],⟨areaIndex (1,4,8),false,(30253/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[112, 124, 30, 150, 9, 3],⟨areaIndex (3,8,9),true,(1067/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[112, 119, 147, 19, 160, 3, 144],⟨areaIndex (1,2,7),true,(67029/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[112, 16, 142, 0, 33, 13, 152],⟨areaIndex (0,7,8),true,(155649/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(155649/1000000)⟩, ⟨areaIndex (1,2,7),true,(67029/500000)⟩, ⟨areaIndex (3,8,9),true,(1067/10000)⟩,
   ⟨areaIndex (1,4,8),false,(30253/50000)⟩, ⟨areaIndex (3,7,9),true,(68667/500000)⟩, ⟨areaIndex (1,2,5),true,(380511/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(332871/1000000)⟩, ⟨areaIndex (3,4,7),true,(349991/1000000)⟩, ⟨areaIndex (2,4,8),true,(349991/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(380511/1000000)⟩, ⟨areaIndex (0,5,9),true,(90957/250000)⟩, ⟨areaIndex (0,4,9),true,(98409/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[81, 129, 8, 101, 162, 161, 29],⟨areaIndex (0,1,8),true,(26599/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[82, 130, 9, 102, 25, 33, 153],⟨areaIndex (0,5,8),true,(14619/62500)⟩⟩,
   .regular ⟨.polynomial 28,[155, 0, 129],⟨areaIndex (0,3,5),true,(6561/15625)⟩⟩, .regular ⟨.polynomial 29,[31, 152, 7],⟨areaIndex (0,3,9),true,(417891/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[131, 6, 27],⟨areaIndex (3,5,9),true,(83979/250000)⟩⟩, .regular ⟨.polynomial 3,[166, 31, 165, 150, 115],⟨areaIndex (0,1,4),true,(113691/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[167, 13, 19, 149, 117],⟨areaIndex (0,3,7),true,(190049/1000000)⟩⟩, .regular ⟨.polynomial 41,[160, 2, 3, 134, 122],⟨areaIndex (3,8,9),true,(1682/15625)⟩⟩,
   .regular ⟨.polynomial 7,[2, 139, 160, 153, 124],⟨areaIndex (1,4,5),true,(30787/250000)⟩⟩, .regular ⟨.polynomial 8,[28, 140, 161, 148, 125],⟨areaIndex (2,4,5),true,(143871/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[162, 132, 21, 134, 89],⟨areaIndex (4,5,9),true,(20927/200000)⟩⟩, .regular ⟨.polynomial 33,[171, 149, 8, 16, 121],⟨areaIndex (0,2,5),true,(113273/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(113273/500000)⟩, ⟨areaIndex (4,5,9),true,(20927/200000)⟩, ⟨areaIndex (2,4,5),true,(143871/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(30787/250000)⟩, ⟨areaIndex (3,8,9),true,(1682/15625)⟩, ⟨areaIndex (0,3,7),true,(190049/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(113691/1000000)⟩, ⟨areaIndex (3,5,9),true,(83979/250000)⟩, ⟨areaIndex (0,3,9),true,(417891/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6561/15625)⟩, ⟨areaIndex (0,5,8),true,(14619/62500)⟩, ⟨areaIndex (0,1,8),true,(26599/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[136, 8, 134, 9, 1, 165, 128],⟨areaIndex (5,8,9),true,(2809/20000)⟩⟩, .regular ⟨.polynomial 10,[28, 174, 162, 158, 24, 156, 122],⟨areaIndex (0,4,7),true,(50133/250000)⟩⟩,
   .regular ⟨.polynomial 11,[135, 175, 163, 158, 24, 157, 123],⟨areaIndex (0,5,7),true,(88999/500000)⟩⟩, .regular ⟨.polynomial 12,[151, 117, 148, 160, 23, 158, 128],⟨areaIndex (4,7,8),true,(164139/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[174, 7, 155, 176, 29, 21, 126],⟨areaIndex (0,2,4),true,(1131/4000)⟩⟩, .regular ⟨.polynomial 43,[178, 153, 30, 18, 11, 34, 128],⟨areaIndex (0,2,7),true,(120641/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[163, 151, 147, 19, 120, 154, 21],⟨areaIndex (2,3,7),true,(155077/1000000)⟩⟩, .regular ⟨.polynomial 35,[177, 143, 16, 27, 7, 148, 101],⟨areaIndex (0,4,8),true,(58473/250000)⟩⟩,
   .regular ⟨.polynomial 36,[159, 141, 151, 152, 10, 24, 102],⟨areaIndex (4,7,9),true,(1281/12500)⟩⟩, .regular ⟨.polynomial 16,[3, 21, 154],⟨areaIndex (0,2,8),true,(36929/100000)⟩⟩,
   .regular ⟨.polynomial 37,[175, 2, 151],⟨areaIndex (0,3,4),true,(104973/250000)⟩⟩, .regular ⟨.polynomial 38,[16, 172, 27],⟨areaIndex (0,3,9),true,(420383/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(420383/1000000)⟩, ⟨areaIndex (0,3,4),true,(104973/250000)⟩, ⟨areaIndex (0,2,8),true,(36929/100000)⟩,
   ⟨areaIndex (4,7,9),true,(1281/12500)⟩, ⟨areaIndex (0,4,8),true,(58473/250000)⟩, ⟨areaIndex (2,3,7),true,(155077/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(120641/1000000)⟩, ⟨areaIndex (0,2,4),true,(1131/4000)⟩, ⟨areaIndex (4,7,8),true,(164139/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(88999/500000)⟩, ⟨areaIndex (0,4,7),true,(50133/250000)⟩, ⟨areaIndex (5,8,9),true,(2809/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[10, 173, 3],⟨areaIndex (0,4,9),true,(99003/250000)⟩⟩, .regular ⟨.polynomial 20,[26, 168, 6],⟨areaIndex (1,2,3),true,(76427/200000)⟩⟩,
   .regular ⟨.polynomial 21,[162, 159, 10],⟨areaIndex (2,4,8),true,(350139/1000000)⟩⟩, .regular ⟨.polynomial 22,[156, 153, 11],⟨areaIndex (3,4,7),true,(350139/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[155, 20, 15],⟨areaIndex (3,5,9),true,(170549/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(76427/200000)⟩⟩,
   .regular ⟨.polynomial 26,[20],⟨areaIndex (2,3,4),false,(856129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[111, 164, 31, 13, 7, 168, 23],⟨areaIndex (3,7,9),true,(138883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[147, 159, 30, 185, 26, 143, 23],⟨areaIndex (1,4,8),false,(605057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[148, 160, 31, 186, 9, 4],⟨areaIndex (3,8,9),true,(13593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[148, 155, 183, 19, 196, 4, 180],⟨areaIndex (1,2,7),true,(13429/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[148, 16, 178, 0, 34, 13, 188],⟨areaIndex (0,7,8),true,(19599/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(19599/125000)⟩, ⟨areaIndex (1,2,7),true,(13429/100000)⟩, ⟨areaIndex (3,8,9),true,(13593/125000)⟩,
   ⟨areaIndex (1,4,8),false,(605057/1000000)⟩, ⟨areaIndex (3,7,9),true,(138883/1000000)⟩, ⟨areaIndex (2,3,4),false,(856129/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(76427/200000)⟩, ⟨areaIndex (3,5,9),true,(170549/500000)⟩, ⟨areaIndex (3,4,7),true,(350139/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(350139/1000000)⟩, ⟨areaIndex (1,2,3),true,(76427/200000)⟩, ⟨areaIndex (0,4,9),true,(99003/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 8, 172, 17, 24, 33, 188],⟨areaIndex (0,5,7),true,(22891/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[6, 166, 10, 138, 199, 198, 31],⟨areaIndex (0,1,8),true,(42587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 167, 11, 139, 26, 35, 190],⟨areaIndex (0,5,8),true,(241203/1000000)⟩⟩, .regular ⟨.polynomial 28,[192, 0, 166],⟨areaIndex (0,3,5),true,(427203/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[33, 189, 8],⟨areaIndex (0,3,9),true,(105483/250000)⟩⟩, .regular ⟨.polynomial 40,[168, 7, 28],⟨areaIndex (3,5,9),true,(171097/500000)⟩⟩,
   .regular ⟨.polynomial 3,[203, 33, 202, 187, 152],⟨areaIndex (0,1,4),true,(28423/250000)⟩⟩, .regular ⟨.polynomial 4,[204, 15, 20, 186, 154],⟨areaIndex (0,3,7),true,(190863/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[197, 2, 3, 171, 159],⟨areaIndex (3,8,9),true,(54561/500000)⟩⟩, .regular ⟨.polynomial 8,[28, 176, 197, 184, 161],⟨areaIndex (2,4,5),true,(29113/200000)⟩⟩,
   .regular ⟨.polynomial 32,[198, 168, 21, 170, 125],⟨areaIndex (4,5,9),true,(52573/500000)⟩⟩, .regular ⟨.polynomial 33,[207, 185, 7, 17, 157],⟨areaIndex (0,2,5),true,(57513/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(57513/250000)⟩, ⟨areaIndex (4,5,9),true,(52573/500000)⟩, ⟨areaIndex (2,4,5),true,(29113/200000)⟩,
   ⟨areaIndex (3,8,9),true,(54561/500000)⟩, ⟨areaIndex (0,3,7),true,(190863/1000000)⟩, ⟨areaIndex (0,1,4),true,(28423/250000)⟩,
   ⟨areaIndex (3,5,9),true,(171097/500000)⟩, ⟨areaIndex (0,3,9),true,(105483/250000)⟩, ⟨areaIndex (0,3,5),true,(427203/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(241203/1000000)⟩, ⟨areaIndex (0,1,8),true,(42587/200000)⟩, ⟨areaIndex (0,5,7),true,(22891/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[172, 7, 170, 8, 1, 201, 164],⟨areaIndex (5,8,9),true,(17777/125000)⟩⟩, .regular ⟨.polynomial 10,[28, 210, 198, 194, 24, 192, 158],⟨areaIndex (0,4,7),true,(201201/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[186, 152, 183, 195, 23, 193, 163],⟨areaIndex (4,7,8),true,(164159/1000000)⟩⟩, .regular ⟨.polynomial 42,[209, 42, 190, 211, 28, 21, 161],⟨areaIndex (0,2,4),true,(143109/500000)⟩⟩,
   .regular ⟨.polynomial 43,[213, 188, 29, 17, 9, 33, 163],⟨areaIndex (0,2,7),true,(121863/1000000)⟩⟩, .regular ⟨.polynomial 14,[198, 186, 182, 18, 155, 189, 20],⟨areaIndex (2,3,7),true,(155113/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[212, 178, 14, 27, 6, 183, 136],⟨areaIndex (0,4,8),true,(118569/500000)⟩⟩, .regular ⟨.polynomial 36,[194, 176, 186, 187, 9, 23, 137],⟨areaIndex (4,7,9),true,(20597/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 20, 189],⟨areaIndex (0,2,8),true,(74331/200000)⟩⟩, .regular ⟨.polynomial 37,[210, 2, 186],⟨areaIndex (0,3,4),true,(211569/500000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 207, 26],⟨areaIndex (0,3,9),true,(211373/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 208, 3],⟨areaIndex (0,4,9),true,(198593/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(198593/500000)⟩, ⟨areaIndex (0,3,9),true,(211373/500000)⟩, ⟨areaIndex (0,3,4),true,(211569/500000)⟩,
   ⟨areaIndex (0,2,8),true,(74331/200000)⟩, ⟨areaIndex (4,7,9),true,(20597/200000)⟩, ⟨areaIndex (0,4,8),true,(118569/500000)⟩,
   ⟨areaIndex (2,3,7),true,(155113/1000000)⟩, ⟨areaIndex (0,2,7),true,(121863/1000000)⟩, ⟨areaIndex (0,2,4),true,(143109/500000)⟩,
   ⟨areaIndex (4,7,8),true,(164159/1000000)⟩, ⟨areaIndex (0,4,7),true,(201201/1000000)⟩, ⟨areaIndex (5,8,9),true,(17777/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[25, 203, 6],⟨areaIndex (1,2,3),true,(382403/1000000)⟩⟩, .regular ⟨.polynomial 21,[197, 194, 10],⟨areaIndex (2,4,8),true,(350159/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[191, 188, 11],⟨areaIndex (3,4,7),true,(350159/1000000)⟩⟩, .regular ⟨.polynomial 39,[190, 18, 14],⟨areaIndex (3,5,9),true,(172169/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(382403/1000000)⟩⟩, .regular ⟨.polynomial 26,[19],⟨areaIndex (2,3,4),false,(170887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[146, 199, 30, 13, 7, 203, 21],⟨areaIndex (3,7,9),true,(69739/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[182, 194, 28, 220, 8, 3],⟨areaIndex (3,8,9),true,(13693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[182, 189, 217, 31, 230, 3, 214],⟨areaIndex (1,2,7),true,(16791/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[182, 15, 212, 0, 31, 12, 222],⟨areaIndex (0,7,8),true,(157147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 7, 206, 16, 22, 30, 222],⟨areaIndex (0,5,7),true,(185541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[5, 200, 9, 172, 233, 232, 28],⟨areaIndex (0,1,8),true,(213179/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(213179/1000000)⟩, ⟨areaIndex (0,5,7),true,(185541/1000000)⟩, ⟨areaIndex (0,7,8),true,(157147/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(16791/125000)⟩, ⟨areaIndex (3,8,9),true,(13693/125000)⟩, ⟨areaIndex (3,7,9),true,(69739/500000)⟩,
   ⟨areaIndex (2,3,4),false,(170887/200000)⟩, ⟨areaIndex (1,2,5),true,(382403/1000000)⟩, ⟨areaIndex (3,5,9),true,(172169/500000)⟩,
   ⟨areaIndex (3,4,7),true,(350159/1000000)⟩, ⟨areaIndex (2,4,8),true,(350159/1000000)⟩, ⟨areaIndex (1,2,3),true,(382403/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[6, 201, 10, 173, 24, 32, 224],⟨areaIndex (0,5,8),true,(122439/500000)⟩⟩, .regular ⟨.polynomial 28,[226, 0, 200],⟨areaIndex (0,3,5),true,(215439/500000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 223, 7],⟨areaIndex (0,3,9),true,(423341/1000000)⟩⟩, .regular ⟨.polynomial 40,[202, 7, 26],⟨areaIndex (3,5,9),true,(8619/25000)⟩⟩,
   .regular ⟨.polynomial 44,[237, 228, 236, 18, 191],⟨areaIndex (0,1,4),true,(114117/1000000)⟩⟩, .regular ⟨.polynomial 4,[238, 14, 19, 220, 188],⟨areaIndex (0,3,7),true,(191209/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[231, 2, 3, 205, 193],⟨areaIndex (3,8,9),true,(10969/100000)⟩⟩, .regular ⟨.polynomial 7,[2, 210, 231, 224, 195],⟨areaIndex (1,4,5),true,(30803/250000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 211, 232, 219, 196],⟨areaIndex (2,4,5),true,(73041/500000)⟩⟩, .regular ⟨.polynomial 32,[233, 203, 21, 205, 160],⟨areaIndex (4,5,9),true,(105399/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[242, 220, 8, 17, 192],⟨areaIndex (0,2,5),true,(231587/1000000)⟩⟩, .regular ⟨.polynomial 34,[207, 8, 205, 9, 1, 236, 199],⟨areaIndex (5,8,9),true,(35753/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(35753/250000)⟩, ⟨areaIndex (0,2,5),true,(231587/1000000)⟩, ⟨areaIndex (4,5,9),true,(105399/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(73041/500000)⟩, ⟨areaIndex (1,4,5),true,(30803/250000)⟩, ⟨areaIndex (3,8,9),true,(10969/100000)⟩,
   ⟨areaIndex (0,3,7),true,(191209/1000000)⟩, ⟨areaIndex (0,1,4),true,(114117/1000000)⟩, ⟨areaIndex (3,5,9),true,(8619/25000)⟩,
   ⟨areaIndex (0,3,9),true,(423341/1000000)⟩, ⟨areaIndex (0,3,5),true,(215439/500000)⟩, ⟨areaIndex (0,5,8),true,(122439/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[28, 245, 233, 229, 24, 227, 193],⟨areaIndex (0,4,7),true,(100813/500000)⟩⟩, .regular ⟨.polynomial 12,[221, 187, 218, 230, 23, 228, 198],⟨areaIndex (4,7,8),true,(164161/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[244, 6, 225, 246, 28, 21, 196],⟨areaIndex (0,2,4),true,(4494/15625)⟩⟩, .regular ⟨.polynomial 43,[248, 223, 29, 18, 10, 33, 198],⟨areaIndex (0,2,7),true,(122447/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[233, 221, 217, 19, 190, 224, 55],⟨areaIndex (2,3,7),true,(155119/1000000)⟩⟩, .regular ⟨.polynomial 35,[247, 213, 15, 27, 6, 218, 171],⟨areaIndex (0,4,8),true,(238723/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[229, 211, 221, 222, 9, 23, 172],⟨areaIndex (4,7,9),true,(2579/25000)⟩⟩, .regular ⟨.polynomial 16,[3, 21, 224],⟨areaIndex (0,2,8),true,(186297/500000)⟩⟩,
   .regular ⟨.polynomial 37,[245, 2, 221],⟨areaIndex (0,3,4),true,(424723/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 242, 26],⟨areaIndex (0,3,9),true,(423687/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 243, 3],⟨areaIndex (0,4,9),true,(198893/500000)⟩⟩, .regular ⟨.polynomial 20,[26, 238, 6],⟨areaIndex (1,2,3),true,(382447/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(382447/1000000)⟩, ⟨areaIndex (0,4,9),true,(198893/500000)⟩, ⟨areaIndex (0,3,9),true,(423687/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(424723/1000000)⟩, ⟨areaIndex (0,2,8),true,(186297/500000)⟩, ⟨areaIndex (4,7,9),true,(2579/25000)⟩,
   ⟨areaIndex (0,4,8),true,(238723/1000000)⟩, ⟨areaIndex (2,3,7),true,(155119/1000000)⟩, ⟨areaIndex (0,2,7),true,(122447/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(4494/15625)⟩, ⟨areaIndex (4,7,8),true,(164161/1000000)⟩, ⟨areaIndex (0,4,7),true,(100813/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[232, 229, 10],⟨areaIndex (2,4,8),true,(350161/1000000)⟩⟩, .regular ⟨.polynomial 22,[226, 223, 11],⟨areaIndex (3,4,7),true,(350161/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[225, 19, 14],⟨areaIndex (3,5,9),true,(172851/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(382447/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19],⟨areaIndex (2,3,4),false,(426959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[181, 234, 31, 13, 7, 238, 22],⟨areaIndex (3,7,9),true,(27943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[217, 229, 29, 255, 25, 213, 22],⟨areaIndex (1,4,8),false,(604987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[218, 230, 30, 256, 9, 4],⟨areaIndex (3,8,9),true,(54937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[218, 225, 253, 33, 266, 4, 250],⟨areaIndex (1,2,7),true,(26867/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[218, 16, 248, 0, 33, 13, 258],⟨areaIndex (0,7,8),true,(9833/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 8, 242, 17, 23, 32, 258],⟨areaIndex (0,5,7),true,(186627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[6, 236, 10, 208, 269, 268, 30],⟨areaIndex (0,1,8),true,(213339/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(213339/1000000)⟩, ⟨areaIndex (0,5,7),true,(186627/1000000)⟩, ⟨areaIndex (0,7,8),true,(9833/62500)⟩,
   ⟨areaIndex (1,2,7),true,(26867/200000)⟩, ⟨areaIndex (3,8,9),true,(54937/500000)⟩, ⟨areaIndex (1,4,8),false,(604987/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(27943/200000)⟩, ⟨areaIndex (2,3,4),false,(426959/500000)⟩, ⟨areaIndex (1,2,5),true,(382447/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(172851/500000)⟩, ⟨areaIndex (3,4,7),true,(350161/1000000)⟩, ⟨areaIndex (2,4,8),true,(350161/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 237, 11, 209, 25, 34, 260],⟨areaIndex (0,5,8),true,(49329/200000)⟩⟩, .regular ⟨.polynomial 28,[262, 0, 236],⟨areaIndex (0,3,5),true,(86529/200000)⟩⟩,
   .regular ⟨.polynomial 29,[32, 259, 8],⟨areaIndex (0,3,9),true,(105981/250000)⟩⟩, .regular ⟨.polynomial 40,[238, 7, 27],⟨areaIndex (3,5,9),true,(172943/500000)⟩⟩,
   .regular ⟨.polynomial 44,[273, 264, 272, 19, 227],⟨areaIndex (0,1,4),true,(114343/1000000)⟩⟩, .regular ⟨.polynomial 4,[274, 15, 20, 256, 224],⟨areaIndex (0,3,7),true,(1531/8000)⟩⟩,
   .regular ⟨.polynomial 41,[267, 2, 3, 241, 229],⟨areaIndex (3,8,9),true,(54967/500000)⟩⟩, .regular ⟨.polynomial 7,[2, 246, 267, 260, 231],⟨areaIndex (1,4,5),true,(24649/200000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 247, 268, 255, 232],⟨areaIndex (2,4,5),true,(14629/100000)⟩⟩, .regular ⟨.polynomial 32,[269, 239, 22, 241, 196],⟨areaIndex (4,5,9),true,(13191/125000)⟩⟩,
   .regular ⟨.polynomial 33,[278, 256, 8, 18, 228],⟨areaIndex (0,2,5),true,(232289/1000000)⟩⟩, .regular ⟨.polynomial 34,[243, 8, 241, 9, 1, 272, 235],⟨areaIndex (5,8,9),true,(143381/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(143381/1000000)⟩, ⟨areaIndex (0,2,5),true,(232289/1000000)⟩, ⟨areaIndex (4,5,9),true,(13191/125000)⟩,
   ⟨areaIndex (2,4,5),true,(14629/100000)⟩, ⟨areaIndex (1,4,5),true,(24649/200000)⟩, ⟨areaIndex (3,8,9),true,(54967/500000)⟩,
   ⟨areaIndex (0,3,7),true,(1531/8000)⟩, ⟨areaIndex (0,1,4),true,(114343/1000000)⟩, ⟨areaIndex (3,5,9),true,(172943/500000)⟩,
   ⟨areaIndex (0,3,9),true,(105981/250000)⟩, ⟨areaIndex (0,3,5),true,(86529/200000)⟩, ⟨areaIndex (0,5,8),true,(49329/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 10,[29, 281, 269, 265, 25, 263, 229],⟨areaIndex (0,4,7),true,(100899/500000)⟩⟩, .regular ⟨.polynomial 12,[257, 223, 254, 266, 24, 264, 234],⟨areaIndex (4,7,8),true,(82081/500000)⟩⟩,
   .regular ⟨.polynomial 42,[280, 6, 261, 282, 29, 22, 232],⟨areaIndex (0,2,4),true,(288263/1000000)⟩⟩, .regular ⟨.polynomial 43,[284, 259, 30, 18, 10, 34, 234],⟨areaIndex (0,2,7),true,(15341/125000)⟩⟩,
   .regular ⟨.polynomial 14,[269, 257, 253, 19, 226, 260, 21],⟨areaIndex (2,3,7),true,(77569/500000)⟩⟩, .regular ⟨.polynomial 35,[283, 249, 15, 28, 6, 254, 207],⟨areaIndex (0,4,8),true,(119739/500000)⟩⟩,
   .regular ⟨.polynomial 36,[265, 247, 257, 258, 9, 24, 208],⟨areaIndex (4,7,9),true,(10323/100000)⟩⟩, .regular ⟨.polynomial 16,[3, 21, 260],⟨areaIndex (0,2,8),true,(5829/15625)⟩⟩,
   .regular ⟨.polynomial 37,[281, 2, 257],⟨areaIndex (0,3,4),true,(212739/500000)⟩⟩, .regular ⟨.polynomial 38,[15, 278, 27],⟨areaIndex (0,3,9),true,(42409/100000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 279, 3],⟨areaIndex (0,4,9),true,(99507/250000)⟩⟩, .regular ⟨.polynomial 20,[26, 274, 6],⟨areaIndex (1,2,3),true,(382473/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(382473/1000000)⟩, ⟨areaIndex (0,4,9),true,(99507/250000)⟩, ⟨areaIndex (0,3,9),true,(42409/100000)⟩,
   ⟨areaIndex (0,3,4),true,(212739/500000)⟩, ⟨areaIndex (0,2,8),true,(5829/15625)⟩, ⟨areaIndex (4,7,9),true,(10323/100000)⟩,
   ⟨areaIndex (0,4,8),true,(119739/500000)⟩, ⟨areaIndex (2,3,7),true,(77569/500000)⟩, ⟨areaIndex (0,2,7),true,(15341/125000)⟩,
   ⟨areaIndex (0,2,4),true,(288263/1000000)⟩, ⟨areaIndex (4,7,8),true,(82081/500000)⟩, ⟨areaIndex (0,4,7),true,(100899/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[268, 265, 10],⟨areaIndex (2,4,8),true,(175081/500000)⟩⟩, .regular ⟨.polynomial 22,[262, 259, 11],⟨areaIndex (3,4,7),true,(175081/500000)⟩⟩,
   .regular ⟨.polynomial 39,[261, 19, 14],⟨areaIndex (3,5,9),true,(69263/200000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(382473/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19],⟨areaIndex (2,3,4),false,(85371/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[217, 270, 31, 13, 7, 274, 22],⟨areaIndex (3,7,9),true,(139817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[253, 265, 29, 291, 25, 249, 22],⟨areaIndex (1,4,8),false,(12099/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[254, 266, 30, 292, 9, 4],⟨areaIndex (3,8,9),true,(110019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[254, 261, 289, 33, 302, 4, 286],⟨areaIndex (1,2,7),true,(67169/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[254, 16, 284, 0, 33, 13, 294],⟨areaIndex (0,7,8),true,(157429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 8, 278, 17, 23, 32, 294],⟨areaIndex (0,5,7),true,(187131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[6, 272, 10, 244, 305, 304, 30],⟨areaIndex (0,1,8),true,(42683/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(42683/200000)⟩, ⟨areaIndex (0,5,7),true,(187131/1000000)⟩, ⟨areaIndex (0,7,8),true,(157429/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(67169/500000)⟩, ⟨areaIndex (3,8,9),true,(110019/1000000)⟩, ⟨areaIndex (1,4,8),false,(12099/20000)⟩,
   ⟨areaIndex (3,7,9),true,(139817/1000000)⟩, ⟨areaIndex (2,3,4),false,(85371/100000)⟩, ⟨areaIndex (1,2,5),true,(382473/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(69263/200000)⟩, ⟨areaIndex (3,4,7),true,(175081/500000)⟩, ⟨areaIndex (2,4,8),true,(175081/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[7, 273, 11, 245, 25, 34, 296],⟨areaIndex (0,5,8),true,(61871/250000)⟩⟩, .regular ⟨.polynomial 28,[298, 0, 272],⟨areaIndex (0,3,5),true,(108371/250000)⟩⟩,
   .regular ⟨.polynomial 29,[32, 295, 8],⟨areaIndex (0,3,9),true,(6628/15625)⟩⟩, .regular ⟨.polynomial 40,[274, 7, 27],⟨areaIndex (3,5,9),true,(433/1250)⟩⟩,
   .regular ⟨.polynomial 44,[309, 300, 308, 19, 263],⟨areaIndex (0,1,4),true,(114451/1000000)⟩⟩, .regular ⟨.polynomial 4,[310, 15, 20, 292, 260],⟨areaIndex (0,3,7),true,(95727/500000)⟩⟩,
   .regular ⟨.polynomial 41,[303, 2, 3, 277, 265],⟨areaIndex (3,8,9),true,(22009/200000)⟩⟩, .regular ⟨.polynomial 7,[2, 282, 303, 296, 267],⟨areaIndex (1,4,5),true,(123261/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 283, 304, 291, 268],⟨areaIndex (2,4,5),true,(73193/500000)⟩⟩, .regular ⟨.polynomial 32,[305, 275, 22, 277, 232],⟨areaIndex (4,5,9),true,(5279/50000)⟩⟩,
   .regular ⟨.polynomial 33,[314, 292, 8, 18, 264],⟨areaIndex (0,2,5),true,(14539/62500)⟩⟩, .regular ⟨.polynomial 34,[279, 8, 277, 9, 1, 308, 271],⟨areaIndex (5,8,9),true,(71777/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(71777/500000)⟩, ⟨areaIndex (0,2,5),true,(14539/62500)⟩, ⟨areaIndex (4,5,9),true,(5279/50000)⟩,
   ⟨areaIndex (2,4,5),true,(73193/500000)⟩, ⟨areaIndex (1,4,5),true,(123261/1000000)⟩, ⟨areaIndex (3,8,9),true,(22009/200000)⟩,
   ⟨areaIndex (0,3,7),true,(95727/500000)⟩, ⟨areaIndex (0,1,4),true,(114451/1000000)⟩, ⟨areaIndex (3,5,9),true,(433/1250)⟩,
   ⟨areaIndex (0,3,9),true,(6628/15625)⟩, ⟨areaIndex (0,3,5),true,(108371/250000)⟩, ⟨areaIndex (0,5,8),true,(61871/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[314, 4, 295, 316, 27, 20, 266],⟨areaIndex (0,2,4),true,(288573/1000000)⟩⟩, .regular ⟨.polynomial 43,[318, 293, 28, 16, 8, 32, 268],⟨areaIndex (0,2,7),true,(7679/62500)⟩⟩,
   .regular ⟨.polynomial 14,[303, 291, 287, 17, 260, 294, 19],⟨areaIndex (2,3,7),true,(38787/250000)⟩⟩, .regular ⟨.polynomial 35,[317, 283, 13, 26, 4, 288, 241],⟨areaIndex (0,4,8),true,(239837/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[321, 279, 14],⟨areaIndex (1,3,5),true,(622313/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 19, 294],⟨areaIndex (0,2,8),true,(373293/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[315, 2, 291],⟨areaIndex (0,3,4),true,(425837/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 312, 25],⟨areaIndex (0,3,9),true,(424271/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 307, 5],⟨areaIndex (1,2,3),true,(191243/500000)⟩⟩, .regular ⟨.polynomial 39,[292, 14, 9],⟨areaIndex (3,5,9),true,(346599/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(191243/500000)⟩⟩, .regular ⟨.polynomial 26,[14],⟨areaIndex (2,3,4),false,(426807/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(426807/500000)⟩, ⟨areaIndex (1,2,5),true,(191243/500000)⟩, ⟨areaIndex (3,5,9),true,(346599/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(191243/500000)⟩, ⟨areaIndex (0,3,9),true,(424271/1000000)⟩, ⟨areaIndex (0,3,4),true,(425837/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(373293/1000000)⟩, ⟨areaIndex (1,3,5),true,(622313/1000000)⟩, ⟨areaIndex (0,4,8),true,(239837/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(38787/250000)⟩, ⟨areaIndex (0,2,7),true,(7679/62500)⟩, ⟨areaIndex (0,2,4),true,(288573/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[248, 301, 26, 10, 4, 305, 17],⟨areaIndex (3,7,9),true,(17483/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[284, 296, 24, 322, 20, 280, 17],⟨areaIndex (1,4,8),false,(151233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[285, 297, 25, 323, 6, 4],⟨areaIndex (3,8,9),true,(22017/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[285, 292, 320, 28, 333, 4, 317],⟨areaIndex (1,2,7),true,(6717/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[285, 13, 315, 0, 28, 10, 325],⟨areaIndex (0,7,8),true,(3937/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 39, 309, 14, 335, 334, 24],⟨areaIndex (0,1,7),true,(127727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 40, 310, 15, 19, 28, 326],⟨areaIndex (0,5,7),true,(18737/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 41, 311, 16, 8, 14, 23],⟨areaIndex (1,5,7),true,(4437/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[8, 305, 43, 277, 21, 30, 328],⟨areaIndex (0,5,8),true,(123941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[9, 306, 44, 278, 290, 289],⟨areaIndex (1,2,8),false,(328881/500000)⟩⟩,
   .regular ⟨.polynomial 28,[331, 1, 305],⟨areaIndex (0,3,5),true,(216941/500000)⟩⟩, .regular ⟨.polynomial 29,[29, 328, 10],⟨areaIndex (0,3,9),true,(212159/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(212159/500000)⟩, ⟨areaIndex (0,3,5),true,(216941/500000)⟩, ⟨areaIndex (1,2,8),false,(328881/500000)⟩,
   ⟨areaIndex (0,5,8),true,(123941/500000)⟩, ⟨areaIndex (1,5,7),true,(4437/15625)⟩, ⟨areaIndex (0,5,7),true,(18737/100000)⟩,
   ⟨areaIndex (0,1,7),true,(127727/1000000)⟩, ⟨areaIndex (0,7,8),true,(3937/25000)⟩, ⟨areaIndex (1,2,7),true,(6717/50000)⟩,
   ⟨areaIndex (3,8,9),true,(22017/200000)⟩, ⟨areaIndex (1,4,8),false,(151233/250000)⟩, ⟨areaIndex (3,7,9),true,(17483/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[307, 9, 24],⟨areaIndex (3,5,9),true,(346639/1000000)⟩⟩, .regular ⟨.polynomial 44,[342, 333, 341, 18, 296],⟨areaIndex (0,1,4),true,(114503/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[343, 48, 19, 325, 293],⟨areaIndex (0,3,7),true,(191491/1000000)⟩⟩, .regular ⟨.polynomial 41,[336, 2, 3, 310, 298],⟨areaIndex (3,8,9),true,(55049/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 315, 336, 329, 300],⟨areaIndex (1,4,5),true,(123269/1000000)⟩⟩, .regular ⟨.polynomial 8,[28, 316, 337, 324, 301],⟨areaIndex (2,4,5),true,(146433/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[346, 324, 7, 19, 296],⟨areaIndex (0,2,5),true,(232783/1000000)⟩⟩, .regular ⟨.polynomial 43,[348, 323, 24, 15, 5, 28, 298],⟨areaIndex (0,2,7),true,(122929/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[333, 321, 317, 16, 290, 324, 18],⟨areaIndex (2,3,7),true,(155153/1000000)⟩⟩, .regular ⟨.polynomial 35,[347, 313, 10, 56, 2, 318, 271],⟨areaIndex (0,4,8),true,(240007/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[351, 309, 11],⟨areaIndex (1,3,5),true,(622711/1000000)⟩⟩, .regular ⟨.polynomial 37,[344, 1, 320],⟨areaIndex (0,3,4),true,(426007/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(426007/1000000)⟩, ⟨areaIndex (1,3,5),true,(622711/1000000)⟩, ⟨areaIndex (0,4,8),true,(240007/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(155153/1000000)⟩, ⟨areaIndex (0,2,7),true,(122929/1000000)⟩, ⟨areaIndex (0,2,5),true,(232783/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(146433/1000000)⟩, ⟨areaIndex (1,4,5),true,(123269/1000000)⟩, ⟨areaIndex (3,8,9),true,(55049/500000)⟩,
   ⟨areaIndex (0,3,7),true,(191491/1000000)⟩, ⟨areaIndex (0,1,4),true,(114503/1000000)⟩, ⟨areaIndex (3,5,9),true,(346639/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[9, 341, 23],⟨areaIndex (0,3,9),true,(84871/200000)⟩⟩, .regular ⟨.polynomial 20,[21, 336, 4],⟨areaIndex (1,2,3),true,(382493/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(382493/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (2,3,4),false,(853567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[276, 329, 23, 8, 3, 333, 12],⟨areaIndex (3,7,9),true,(69943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[312, 324, 20, 350, 15, 308, 12],⟨areaIndex (1,4,8),false,(151231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[313, 325, 21, 351, 24, 341, 22],⟨areaIndex (1,7,8),true,(12523/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[313, 320, 348, 24, 361, 4, 345],⟨areaIndex (1,2,7),true,(134341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[22, 333, 1, 0, 15, 14, 324],⟨areaIndex (4,5,7),true,(26863/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 67, 337, 12, 14, 22, 353],⟨areaIndex (0,5,7),true,(46871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[6, 331, 69, 303, 15, 23, 354],⟨areaIndex (0,5,8),true,(248071/1000000)⟩⟩, .regular ⟨.polynomial 28,[356, 0, 330],⟨areaIndex (0,3,5),true,(434071/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(434071/1000000)⟩, ⟨areaIndex (0,5,8),true,(248071/1000000)⟩, ⟨areaIndex (0,5,7),true,(46871/250000)⟩,
   ⟨areaIndex (4,5,7),true,(26863/250000)⟩, ⟨areaIndex (1,2,7),true,(134341/1000000)⟩, ⟨areaIndex (1,7,8),true,(12523/100000)⟩,
   ⟨areaIndex (1,4,8),false,(151231/250000)⟩, ⟨areaIndex (3,7,9),true,(69943/500000)⟩, ⟨areaIndex (2,3,4),false,(853567/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(382493/1000000)⟩, ⟨areaIndex (1,2,3),true,(382493/1000000)⟩, ⟨areaIndex (0,3,9),true,(84871/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 46,[2, 353, 325],⟨areaIndex (0,5,9),true,(93371/250000)⟩⟩, .regular ⟨.polynomial 30,[5, 348, 16],⟨areaIndex (1,2,3),true,(191247/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 7, 339],⟨areaIndex (1,2,8),true,(352571/1000000)⟩⟩, .regular ⟨.polynomial 4,[368, 73, 15, 350, 318],⟨areaIndex (0,3,7),true,(191509/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[368, 346, 4, 13, 318],⟨areaIndex (0,2,5),true,(11643/50000)⟩⟩, .regular ⟨.polynomial 14,[354, 342, 338, 9, 311, 345, 11],⟨areaIndex (2,3,7),true,(31031/200000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 9, 19, 346, 15, 76, 292],⟨areaIndex (1,4,7),true,(256831/1000000)⟩⟩, .regular ⟨.polynomial 35,[369, 335, 7, 78, 2, 340, 293],⟨areaIndex (0,4,8),true,(30011/125000)⟩⟩,
   .regular ⟨.polynomial 37,[365, 0, 341],⟨areaIndex (0,3,4),true,(53261/125000)⟩⟩, .regular ⟨.polynomial 38,[5, 362, 16],⟨areaIndex (0,3,9),true,(84879/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 357, 4],⟨areaIndex (1,2,3),true,(11953/31250)⟩⟩, .regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(11953/31250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(11953/31250)⟩, ⟨areaIndex (1,2,3),true,(11953/31250)⟩, ⟨areaIndex (0,3,9),true,(84879/200000)⟩,
   ⟨areaIndex (0,3,4),true,(53261/125000)⟩, ⟨areaIndex (0,4,8),true,(30011/125000)⟩, ⟨areaIndex (1,4,7),true,(256831/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(31031/200000)⟩, ⟨areaIndex (0,2,5),true,(11643/50000)⟩, ⟨areaIndex (0,3,7),true,(191509/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(352571/1000000)⟩, ⟨areaIndex (1,2,3),true,(191247/500000)⟩, ⟨areaIndex (0,5,9),true,(93371/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[330, 337, 365, 14, 378, 0, 362],⟨areaIndex (1,2,7),true,(67171/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(67171/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(53261/125000)⟩,
   ⟨areaIndex (0,3,5),true,(434071/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(84879/200000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93371/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(11953/31250)⟩, ⟨areaIndex (1,2,7),true,(67171/500000)⟩, ⟨areaIndex (1,2,8),true,(352571/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(256831/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(31031/200000)⟩, ⟨areaIndex (2,3,8),true,(17411/100000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(175081/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(175081/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmphStage0
