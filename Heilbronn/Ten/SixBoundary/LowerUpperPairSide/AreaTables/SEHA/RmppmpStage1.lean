module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmppmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(571633/1000000)), ((21139/200000),(201211/500000)), ((632983/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((632983/1000000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((496129/1000000),(788577/1000000)), ((51769/200000),(117717/200000)), ((68819/500000),(68511/125000)), ((22673/62500),(405129/500000)), ((784021/1000000),(1)), ((119863/1000000),(105443/200000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(105631659811/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(941132581/1000000000)⟩,
   ⟨areaIndex (1,5,7),false,(29803699663/40000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,7),false,(45667250697/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(101547147909/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(135264562023/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(206506573039/1000000000000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(139734030221/1000000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(132715166241/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(632983/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21112165193/125000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (105631659811/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941132581/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (29803699663/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (45667250697/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (101547147909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (135264562023/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (206506573039/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (139734030221/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (132715166241/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (632983/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21112165193/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 4 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 8 1 2 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 1 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 7 0 1 2 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 8 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 0 2 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,4,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,8,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 4 0 1 3 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 0 4 7 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 1 3 7 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (0,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (0,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (4,8,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 4 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 0 7 8 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,3,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (1,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 7 9 1 2 3 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,3,7,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 31, 30],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 30, 20],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 50, 55, 52, 16],⟨areaIndex (0,2,5),true,(25081/200000)⟩⟩, .regular ⟨.polynomial 3,[53, 33, 0, 34, 4],⟨areaIndex (0,2,7),true,(106777/500000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 34, 46, 35, 5],⟨areaIndex (1,2,7),true,(51519/500000)⟩⟩, .regular ⟨.polynomial 5,[40, 35, 39, 36, 6],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 0, 44, 40, 13],⟨areaIndex (3,5,7),true,(5927/31250)⟩⟩, .regular ⟨.polynomial 7,[41, 23, 36, 0, 7],⟨areaIndex (3,5,8),true,(77799/500000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 24, 37, 28, 8],⟨areaIndex (4,5,8),true,(39641/250000)⟩⟩, .regular ⟨.polynomial 9,[3, 63, 47, 59, 4, 58, 16],⟨areaIndex (0,4,7),true,(26293/200000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 57, 26, 60, 39, 0, 19],⟨areaIndex (2,7,8),true,(125067/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 56, 43, 62, 53, 58, 15],⟨areaIndex (0,2,8),true,(23477/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(23477/200000)⟩, ⟨areaIndex (2,7,8),true,(125067/1000000)⟩, ⟨areaIndex (0,4,7),true,(26293/200000)⟩,
   ⟨areaIndex (4,5,8),true,(39641/250000)⟩, ⟨areaIndex (3,5,8),true,(77799/500000)⟩, ⟨areaIndex (3,5,7),true,(5927/31250)⟩,
   ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (1,2,7),true,(51519/500000)⟩, ⟨areaIndex (0,2,7),true,(106777/500000)⟩,
   ⟨areaIndex (0,2,5),true,(25081/200000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 50, 43, 67, 8, 52, 19],⟨areaIndex (0,4,7),true,(39481/250000)⟩⟩, .regular ⟨.polynomial 13,[45, 51, 43, 53, 44, 52, 20],⟨areaIndex (4,5,7),true,(119869/500000)⟩⟩,
   .regular ⟨.polynomial 13,[46, 52, 44, 54, 45, 53, 13],⟨areaIndex (1,2,3),true,(163251/500000)⟩⟩, .regular ⟨.polynomial 14,[54, 46, 52, 50, 53, 47, 21],⟨areaIndex (3,5,7),true,(198413/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[65, 45, 41, 13, 63, 50, 17],⟨areaIndex (0,3,8),true,(100441/1000000)⟩⟩, .regular ⟨.polynomial 16,[57, 47, 43, 59, 55, 49, 19],⟨areaIndex (1,4,7),true,(8169/62500)⟩⟩,
   .regular ⟨.polynomial 17,[74, 44, 68, 56, 72, 12, 24],⟨areaIndex (0,3,7),true,(55557/500000)⟩⟩, .regular ⟨.polynomial 18,[74, 10, 58, 66, 72, 44, 30],⟨areaIndex (1,4,8),true,(52359/500000)⟩⟩,
   .regular ⟨.polynomial 19,[70, 36, 51, 65, 7, 49, 32],⟨areaIndex (4,5,8),true,(161901/1000000)⟩⟩, .regular ⟨.polynomial 20,[71, 36, 68, 49, 9, 38, 19],⟨areaIndex (0,7,9),true,(112759/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 0, 44],⟨areaIndex (0,3,9),true,(316873/1000000)⟩⟩, .regular ⟨.polynomial 22,[70, 68, 2],⟨areaIndex (0,4,5),true,(347901/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(347901/1000000)⟩, ⟨areaIndex (0,3,9),true,(316873/1000000)⟩, ⟨areaIndex (0,7,9),true,(112759/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(161901/1000000)⟩, ⟨areaIndex (1,4,8),true,(52359/500000)⟩, ⟨areaIndex (0,3,7),true,(55557/500000)⟩,
   ⟨areaIndex (1,4,7),true,(8169/62500)⟩, ⟨areaIndex (0,3,8),true,(100441/1000000)⟩, ⟨areaIndex (3,5,7),true,(198413/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(163251/500000)⟩, ⟨areaIndex (4,5,7),true,(119869/500000)⟩, ⟨areaIndex (0,4,7),true,(39481/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[18, 13, 47],⟨areaIndex (2,3,8),true,(328757/1000000)⟩⟩, .regular ⟨.polynomial 24,[26, 54, 4],⟨areaIndex (2,4,8),false,(156669/250000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 15, 44],⟨areaIndex (2,4,8),true,(311067/1000000)⟩⟩, .regular ⟨.polynomial 26,[56, 16, 43],⟨areaIndex (2,5,7),true,(311067/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13],⟨areaIndex (1,2,5),true,(163251/500000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (0,2,5),true,(347901/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[44, 62, 18, 27, 8, 64, 55],⟨areaIndex (3,7,9),true,(14577/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[42, 0, 10, 13, 88, 17, 73],⟨areaIndex (1,2,7),true,(126449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, false⟩,[42, 12, 78, 80, 83, 3],⟨areaIndex (0,2,8),true,(1837/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[43, 13, 79, 81, 89, 74, 73],⟨areaIndex (1,3,8),true,(27227/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 14, 80, 82, 87, 17, 72],⟨areaIndex (1,7,8),true,(119813/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(119813/1000000)⟩, ⟨areaIndex (1,3,8),true,(27227/125000)⟩, ⟨areaIndex (0,2,8),true,(1837/15625)⟩,
   ⟨areaIndex (1,2,7),true,(126449/1000000)⟩, ⟨areaIndex (3,7,9),true,(14577/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(347901/1000000)⟩, ⟨areaIndex (1,2,5),true,(163251/500000)⟩, ⟨areaIndex (2,5,7),true,(311067/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(311067/1000000)⟩, ⟨areaIndex (2,4,8),false,(156669/250000)⟩, ⟨areaIndex (2,3,8),true,(328757/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 15, 81, 83, 17, 62, 20],⟨areaIndex (3,7,8),true,(54707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[45, 53, 81, 82, 86, 64, 63],⟨areaIndex (3,4,8),true,(98321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[45, 32, 76, 5, 92, 88, 87],⟨areaIndex (0,4,7),true,(51381/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[46, 33, 77, 6, 90, 5, 22],⟨areaIndex (0,7,8),true,(6103/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[47, 34, 78, 7, 20, 13, 2],⟨areaIndex (4,7,8),true,(2557/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[44, 57, 5, 77, 81, 68, 67],⟨areaIndex (3,4,8),true,(20347/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 26, 14, 36, 98, 97, 95],⟨areaIndex (0,1,7),true,(119837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[12, 27, 15, 37, 28, 14],⟨areaIndex (1,2,7),true,(9489/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 36, 73, 19, 100, 99, 97],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 37, 74, 20, 16, 84],⟨areaIndex (1,5,8),true,(23631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[20, 5, 35, 77, 79, 70, 67],⟨areaIndex (3,7,9),true,(60301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[47, 63, 36, 76, 17, 93],⟨areaIndex (0,5,8),true,(55193/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(55193/500000)⟩, ⟨areaIndex (3,7,9),true,(60301/500000)⟩, ⟨areaIndex (1,5,8),true,(23631/200000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (1,2,7),true,(9489/62500)⟩, ⟨areaIndex (0,1,7),true,(119837/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20347/200000)⟩, ⟨areaIndex (4,7,8),true,(2557/20000)⟩, ⟨areaIndex (0,7,8),true,(6103/62500)⟩,
   ⟨areaIndex (0,4,7),true,(51381/250000)⟩, ⟨areaIndex (3,4,8),true,(98321/1000000)⟩, ⟨areaIndex (3,7,8),true,(54707/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[48, 64, 37, 77, 82, 32],⟨areaIndex (3,5,8),true,(157139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[49, 65, 38, 78, 81, 35],⟨areaIndex (4,5,8),true,(32883/200000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 66],⟨areaIndex (2,3,5),true,(44329/62500)⟩⟩, .regular ⟨.polynomial 31,[10, 67],⟨areaIndex (2,4,5),true,(7277/10000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 12, 68],⟨areaIndex (0,5,7),true,(150517/500000)⟩⟩, .regular ⟨.polynomial 33,[9, 35, 84],⟨areaIndex (1,2,4),true,(46941/125000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 18, 70],⟨areaIndex (1,5,7),true,(41371/125000)⟩⟩, .regular ⟨.polynomial 1,[56, 84, 5],⟨areaIndex (2,4,8),false,(312081/500000)⟩⟩,
   .regular ⟨.polynomial 35,[87, 45, 15],⟨areaIndex (2,4,8),true,(345917/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 10, 72],⟨areaIndex (3,8,9),true,(40377/125000)⟩⟩,
   .regular ⟨.polynomial 37,[108, 87, 28, 1, 59],⟨areaIndex (0,2,8),true,(101643/500000)⟩⟩, .regular ⟨.polynomial 4,[5, 31, 30, 90, 60],⟨areaIndex (1,2,7),true,(166949/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(166949/1000000)⟩, ⟨areaIndex (0,2,8),true,(101643/500000)⟩, ⟨areaIndex (3,8,9),true,(40377/125000)⟩,
   ⟨areaIndex (2,4,8),true,(345917/1000000)⟩, ⟨areaIndex (2,4,8),false,(312081/500000)⟩, ⟨areaIndex (1,5,7),true,(41371/125000)⟩,
   ⟨areaIndex (1,2,4),true,(46941/125000)⟩, ⟨areaIndex (0,5,7),true,(150517/500000)⟩, ⟨areaIndex (2,4,5),true,(7277/10000)⟩,
   ⟨areaIndex (2,3,5),true,(44329/62500)⟩, ⟨areaIndex (4,5,8),true,(32883/200000)⟩, ⟨areaIndex (3,5,8),true,(157139/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[95, 32, 9, 91, 61],⟨areaIndex (2,3,7),true,(1822/15625)⟩⟩, .regular ⟨.polynomial 38,[31, 77, 8, 90, 61],⟨areaIndex (0,5,8),true,(57133/500000)⟩⟩,
   .regular ⟨.polynomial 39,[33, 13, 101, 91, 31],⟨areaIndex (1,5,8),true,(118709/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 79, 92, 47, 63],⟨areaIndex (3,5,8),true,(159827/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 80, 93, 50, 64],⟨areaIndex (4,5,8),true,(170349/1000000)⟩⟩, .regular ⟨.polynomial 10,[37, 112, 81, 115, 94, 26, 74],⟨areaIndex (2,7,8),true,(137787/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 104, 38, 106, 97, 105, 73],⟨areaIndex (4,5,7),true,(50357/200000)⟩⟩, .regular ⟨.polynomial 40,[122, 98, 105, 117, 24, 102, 73],⟨areaIndex (0,3,7),true,(114689/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[107, 99, 13, 103, 106, 16, 74],⟨areaIndex (3,5,7),true,(42077/200000)⟩⟩, .regular ⟨.polynomial 15,[118, 98, 27, 39, 116, 18, 70],⟨areaIndex (0,3,8),true,(12897/100000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 99, 29, 40, 117, 42, 71],⟨areaIndex (0,7,8),true,(2099/20000)⟩⟩, .regular ⟨.polynomial 16,[111, 43, 97, 42, 109, 19, 40],⟨areaIndex (1,4,7),true,(163991/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(163991/1000000)⟩, ⟨areaIndex (0,7,8),true,(2099/20000)⟩, ⟨areaIndex (0,3,8),true,(12897/100000)⟩,
   ⟨areaIndex (3,5,7),true,(42077/200000)⟩, ⟨areaIndex (0,3,7),true,(114689/1000000)⟩, ⟨areaIndex (4,5,7),true,(50357/200000)⟩,
   ⟨areaIndex (2,7,8),true,(137787/1000000)⟩, ⟨areaIndex (4,5,8),true,(170349/1000000)⟩, ⟨areaIndex (3,5,8),true,(159827/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(118709/1000000)⟩, ⟨areaIndex (0,5,8),true,(57133/500000)⟩, ⟨areaIndex (2,3,7),true,(1822/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[110, 101, 35, 43, 37, 44, 41],⟨areaIndex (1,7,8),true,(989/8000)⟩⟩, .regular ⟨.polynomial 18,[128, 8, 112, 120, 126, 31, 84],⟨areaIndex (1,4,8),true,(53967/500000)⟩⟩,
   .regular ⟨.polynomial 19,[124, 90, 105, 12, 35, 103, 86],⟨areaIndex (4,5,8),true,(34903/200000)⟩⟩, .regular ⟨.polynomial 20,[125, 90, 122, 103, 16, 92, 19],⟨areaIndex (0,7,9),true,(6923/50000)⟩⟩,
   .regular ⟨.polynomial 22,[123, 14, 1],⟨areaIndex (0,4,5),true,(381781/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 6, 93],⟨areaIndex (0,5,7),true,(39027/125000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 116, 17],⟨areaIndex (1,2,3),true,(376557/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 7, 110],⟨areaIndex (1,2,4),true,(21197/50000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 7, 96],⟨areaIndex (1,5,7),true,(167667/500000)⟩⟩, .regular ⟨.polynomial 23,[20, 15, 44],⟨areaIndex (2,3,8),true,(363809/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[83, 111, 7],⟨areaIndex (2,4,8),false,(307031/500000)⟩⟩, .regular ⟨.polynomial 25,[114, 17, 42],⟨areaIndex (2,4,8),true,(358637/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(358637/1000000)⟩, ⟨areaIndex (2,4,8),false,(307031/500000)⟩, ⟨areaIndex (2,3,8),true,(363809/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(167667/500000)⟩, ⟨areaIndex (1,2,4),true,(21197/50000)⟩, ⟨areaIndex (1,2,3),true,(376557/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(39027/125000)⟩, ⟨areaIndex (0,4,5),true,(381781/1000000)⟩, ⟨areaIndex (0,7,9),true,(6923/50000)⟩,
   ⟨areaIndex (4,5,8),true,(34903/200000)⟩, ⟨areaIndex (1,4,8),true,(53967/500000)⟩, ⟨areaIndex (1,7,8),true,(989/8000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[113, 18, 100],⟨areaIndex (2,5,7),true,(323787/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(376557/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9],⟨areaIndex (0,2,5),true,(381781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[96, 12, 25, 134, 44, 15, 6],⟨areaIndex (1,7,8),true,(19021/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[97, 13, 26, 135, 20, 114, 19],⟨areaIndex (3,7,8),true,(111947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[96, 28, 127, 29, 143, 139, 138],⟨areaIndex (0,4,7),true,(205833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[97, 29, 128, 30, 45, 31, 20],⟨areaIndex (0,7,8),true,(121449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[98, 30, 129, 31, 17, 7, 49],⟨areaIndex (4,7,8),true,(68601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[61, 23, 7, 31, 148, 147, 145],⟨areaIndex (0,1,7),true,(60467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[62, 29, 122, 11, 7, 132],⟨areaIndex (1,5,8),true,(128497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[95, 27, 9, 125, 14, 8],⟨areaIndex (1,2,7),true,(195429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 3, 29, 126, 128, 119, 37],⟨areaIndex (3,7,9),true,(31959/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31959/250000)⟩, ⟨areaIndex (1,2,7),true,(195429/1000000)⟩, ⟨areaIndex (1,5,8),true,(128497/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(60467/500000)⟩, ⟨areaIndex (4,7,8),true,(68601/500000)⟩, ⟨areaIndex (0,7,8),true,(121449/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(205833/1000000)⟩, ⟨areaIndex (3,7,8),true,(111947/1000000)⟩, ⟨areaIndex (1,7,8),true,(19021/125000)⟩,
   ⟨areaIndex (0,2,5),true,(381781/1000000)⟩, ⟨areaIndex (1,2,5),true,(376557/1000000)⟩, ⟨areaIndex (2,5,7),true,(323787/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[96, 112, 30, 125, 9, 18],⟨areaIndex (0,5,8),true,(122201/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 113],⟨areaIndex (2,3,5),true,(711797/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 114],⟨areaIndex (2,4,5),true,(184263/250000)⟩⟩, .regular ⟨.polynomial 47,[9, 23, 116],⟨areaIndex (0,4,9),true,(437293/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 9, 116],⟨areaIndex (0,5,7),true,(6733/20000)⟩⟩, .regular ⟨.polynomial 33,[6, 29, 132],⟨areaIndex (1,2,4),true,(22621/50000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 14, 118],⟨areaIndex (1,5,7),true,(74733/200000)⟩⟩, .regular ⟨.polynomial 35,[134, 37, 11],⟨areaIndex (2,4,8),true,(367989/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 8, 119],⟨areaIndex (3,8,9),true,(332783/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 122, 120],⟨areaIndex (4,8,9),true,(161601/500000)⟩⟩,
   .regular ⟨.polynomial 37,[156, 135, 19, 2, 107],⟨areaIndex (0,2,8),true,(113069/500000)⟩⟩, .regular ⟨.polynomial 49,[21, 140, 148, 9, 114],⟨areaIndex (2,5,9),true,(29169/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(29169/200000)⟩, ⟨areaIndex (0,2,8),true,(113069/500000)⟩, ⟨areaIndex (4,8,9),true,(161601/500000)⟩,
   ⟨areaIndex (3,8,9),true,(332783/1000000)⟩, ⟨areaIndex (2,4,8),true,(367989/1000000)⟩, ⟨areaIndex (1,5,7),true,(74733/200000)⟩,
   ⟨areaIndex (1,2,4),true,(22621/50000)⟩, ⟨areaIndex (0,5,7),true,(6733/20000)⟩, ⟨areaIndex (0,4,9),true,(437293/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(184263/250000)⟩, ⟨areaIndex (2,3,5),true,(711797/1000000)⟩, ⟨areaIndex (0,5,8),true,(122201/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[6, 23, 22, 139, 109],⟨areaIndex (1,2,7),true,(205889/1000000)⟩⟩, .regular ⟨.polynomial 5,[144, 24, 11, 140, 110],⟨areaIndex (2,3,7),true,(14823/125000)⟩⟩,
   .regular ⟨.polynomial 50,[164, 6, 157, 8, 123],⟨areaIndex (1,4,8),true,(29557/250000)⟩⟩, .regular ⟨.polynomial 38,[24, 127, 10, 140, 111],⟨areaIndex (0,5,8),true,(126503/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[26, 128, 9, 141, 112],⟨areaIndex (1,5,8),true,(132101/1000000)⟩⟩, .regular ⟨.polynomial 10,[28, 160, 129, 163, 142, 23, 122],⟨areaIndex (2,7,8),true,(139349/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 152, 29, 154, 145, 153, 121],⟨areaIndex (4,5,7),true,(10241/40000)⟩⟩, .regular ⟨.polynomial 40,[170, 146, 153, 165, 22, 150, 121],⟨areaIndex (0,3,7),true,(14357/125000)⟩⟩,
   .regular ⟨.polynomial 14,[155, 147, 13, 151, 154, 17, 122],⟨areaIndex (3,5,7),true,(109011/500000)⟩⟩, .regular ⟨.polynomial 15,[166, 146, 75, 30, 164, 19, 118],⟨areaIndex (0,3,8),true,(133147/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[165, 10, 12, 31, 18, 147, 119],⟨areaIndex (0,8,9),true,(50371/250000)⟩⟩, .regular ⟨.polynomial 16,[159, 34, 145, 33, 157, 20, 88],⟨areaIndex (1,4,7),true,(10773/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(10773/62500)⟩, ⟨areaIndex (0,8,9),true,(50371/250000)⟩, ⟨areaIndex (0,3,8),true,(133147/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(109011/500000)⟩, ⟨areaIndex (0,3,7),true,(14357/125000)⟩, ⟨areaIndex (4,5,7),true,(10241/40000)⟩,
   ⟨areaIndex (2,7,8),true,(139349/1000000)⟩, ⟨areaIndex (1,5,8),true,(132101/1000000)⟩, ⟨areaIndex (0,5,8),true,(126503/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(29557/250000)⟩, ⟨areaIndex (2,3,7),true,(14823/125000)⟩, ⟨areaIndex (1,2,7),true,(205889/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[170, 136, 151, 8, 30, 149, 132],⟨areaIndex (4,5,8),true,(176813/1000000)⟩⟩, .regular ⟨.polynomial 22,[168, 9, 0],⟨areaIndex (0,4,5),true,(99079/250000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 31, 138],⟨areaIndex (0,5,7),true,(42619/125000)⟩⟩, .regular ⟨.polynomial 44,[14, 161, 13],⟨areaIndex (1,2,3),true,(417473/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 4, 155],⟨areaIndex (1,2,4),true,(471257/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 37, 141],⟨areaIndex (1,5,7),true,(377269/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[127, 155, 5],⟨areaIndex (2,4,8),false,(152941/250000)⟩⟩, .regular ⟨.polynomial 25,[158, 13, 35],⟨areaIndex (2,4,8),true,(369551/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[157, 14, 144],⟨areaIndex (2,5,7),true,(325349/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(417473/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(99079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[140, 10, 19, 178, 38, 11, 5],⟨areaIndex (1,7,8),true,(160043/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(160043/1000000)⟩, ⟨areaIndex (0,2,5),true,(99079/250000)⟩, ⟨areaIndex (1,2,5),true,(417473/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(325349/1000000)⟩, ⟨areaIndex (2,4,8),true,(369551/1000000)⟩, ⟨areaIndex (2,4,8),false,(152941/250000)⟩,
   ⟨areaIndex (1,5,7),true,(377269/1000000)⟩, ⟨areaIndex (1,2,4),true,(471257/1000000)⟩, ⟨areaIndex (1,2,3),true,(417473/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(42619/125000)⟩, ⟨areaIndex (0,4,5),true,(99079/250000)⟩, ⟨areaIndex (4,5,8),true,(176813/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[141, 11, 20, 179, 16, 158, 15],⟨areaIndex (3,7,8),true,(22593/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[140, 23, 171, 24, 187, 183, 182],⟨areaIndex (0,4,7),true,(12871/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[141, 24, 172, 25, 89, 27, 16],⟨areaIndex (0,7,8),true,(127319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[142, 25, 173, 26, 24, 7, 93],⟨areaIndex (4,7,8),true,(70221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[105, 19, 7, 26, 192, 191, 189],⟨areaIndex (0,1,7),true,(121069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[138, 22, 8, 168, 12, 7],⟨areaIndex (1,2,7),true,(217959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[11, 2, 24, 169, 171, 162, 33],⟨areaIndex (3,7,9),true,(129451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[139, 155, 25, 168, 8, 16],⟨areaIndex (0,5,8),true,(6491/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[140, 156, 26, 169, 10, 14],⟨areaIndex (1,5,8),true,(139941/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 157],⟨areaIndex (2,3,5),true,(142563/200000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 158],⟨areaIndex (2,4,5),true,(185073/250000)⟩⟩, .regular ⟨.polynomial 32,[3, 8, 159],⟨areaIndex (0,5,7),true,(350139/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(350139/1000000)⟩, ⟨areaIndex (2,4,5),true,(185073/250000)⟩, ⟨areaIndex (2,3,5),true,(142563/200000)⟩,
   ⟨areaIndex (1,5,8),true,(139941/1000000)⟩, ⟨areaIndex (0,5,8),true,(6491/50000)⟩, ⟨areaIndex (3,7,9),true,(129451/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(217959/1000000)⟩, ⟨areaIndex (0,1,7),true,(121069/1000000)⟩, ⟨areaIndex (4,7,8),true,(70221/500000)⟩,
   ⟨areaIndex (0,7,8),true,(127319/1000000)⟩, ⟨areaIndex (0,4,7),true,(12871/62500)⟩, ⟨areaIndex (3,7,8),true,(22593/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[6, 24, 175],⟨areaIndex (1,2,4),true,(483327/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 13, 161],⟨areaIndex (1,5,7),true,(49123/125000)⟩⟩,
   .regular ⟨.polynomial 35,[177, 32, 10],⟨areaIndex (2,4,8),true,(372791/1000000)⟩⟩, .regular ⟨.polynomial 36,[14, 8, 162],⟨areaIndex (3,8,9),true,(41927/125000)⟩⟩,
   .regular ⟨.polynomial 37,[198, 177, 17, 1, 149],⟨areaIndex (0,2,8),true,(58591/250000)⟩⟩, .regular ⟨.polynomial 49,[19, 182, 190, 7, 156],⟨areaIndex (2,5,9),true,(30293/200000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 21, 20, 181, 151],⟨areaIndex (1,2,7),true,(222413/1000000)⟩⟩, .regular ⟨.polynomial 5,[186, 22, 9, 182, 152],⟨areaIndex (2,3,7),true,(118901/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[187, 2, 185, 9, 121],⟨areaIndex (2,4,9),true,(47841/500000)⟩⟩, .regular ⟨.polynomial 50,[207, 6, 200, 8, 166],⟨areaIndex (1,4,8),true,(15301/125000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 170, 10, 183, 154],⟨areaIndex (0,5,8),true,(65719/500000)⟩⟩, .regular ⟨.polynomial 51,[25, 171, 9, 184, 155],⟨areaIndex (1,5,8),true,(35677/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(35677/250000)⟩, ⟨areaIndex (0,5,8),true,(65719/500000)⟩, ⟨areaIndex (1,4,8),true,(15301/125000)⟩,
   ⟨areaIndex (2,4,9),true,(47841/500000)⟩, ⟨areaIndex (2,3,7),true,(118901/1000000)⟩, ⟨areaIndex (1,2,7),true,(222413/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(30293/200000)⟩, ⟨areaIndex (0,2,8),true,(58591/250000)⟩, ⟨areaIndex (3,8,9),true,(41927/125000)⟩,
   ⟨areaIndex (2,4,8),true,(372791/1000000)⟩, ⟨areaIndex (1,5,7),true,(49123/125000)⟩, ⟨areaIndex (1,2,4),true,(483327/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 10,[27, 203, 172, 206, 185, 22, 165],⟨areaIndex (2,7,8),true,(34887/250000)⟩⟩, .regular ⟨.polynomial 13,[14, 195, 28, 197, 188, 196, 164],⟨areaIndex (4,5,7),true,(128413/500000)⟩⟩,
   .regular ⟨.polynomial 40,[213, 189, 196, 208, 21, 193, 164],⟨areaIndex (0,3,7),true,(114877/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 6, 174, 209, 40, 190, 32],⟨areaIndex (0,7,9),true,(9173/62500)⟩⟩,
   .regular ⟨.polynomial 14,[199, 191, 14, 195, 198, 17, 166],⟨areaIndex (3,5,7),true,(221359/1000000)⟩⟩, .regular ⟨.polynomial 15,[210, 190, 119, 30, 208, 19, 162],⟨areaIndex (0,3,8),true,(33733/250000)⟩⟩,
   .regular ⟨.polynomial 16,[202, 33, 188, 32, 200, 19, 131],⟨areaIndex (1,4,7),true,(22147/125000)⟩⟩, .regular ⟨.polynomial 19,[213, 179, 194, 8, 29, 192, 175],⟨areaIndex (4,5,8),true,(22217/125000)⟩⟩,
   .regular ⟨.polynomial 22,[211, 9, 0],⟨areaIndex (0,4,5),true,(201087/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 30, 181],⟨areaIndex (0,5,7),true,(351757/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 204, 14],⟨areaIndex (1,2,3),true,(217157/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 4, 198],⟨areaIndex (1,2,4),true,(492589/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(492589/1000000)⟩, ⟨areaIndex (1,2,3),true,(217157/500000)⟩, ⟨areaIndex (0,5,7),true,(351757/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(201087/500000)⟩, ⟨areaIndex (4,5,8),true,(22217/125000)⟩, ⟨areaIndex (1,4,7),true,(22147/125000)⟩,
   ⟨areaIndex (0,3,8),true,(33733/250000)⟩, ⟨areaIndex (3,5,7),true,(221359/1000000)⟩, ⟨areaIndex (0,7,9),true,(9173/62500)⟩,
   ⟨areaIndex (0,3,7),true,(114877/1000000)⟩, ⟨areaIndex (4,5,7),true,(128413/500000)⟩, ⟨areaIndex (2,7,8),true,(34887/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[12, 36, 184],⟨areaIndex (1,5,7),true,(395751/1000000)⟩⟩, .regular ⟨.polynomial 24,[170, 198, 5],⟨areaIndex (2,4,8),false,(610841/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[201, 13, 34],⟨areaIndex (2,4,8),true,(37299/100000)⟩⟩, .regular ⟨.polynomial 26,[200, 14, 187],⟨areaIndex (2,5,7),true,(81387/250000)⟩⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(217157/500000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(201087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[183, 10, 19, 221, 37, 11, 5],⟨areaIndex (1,7,8),true,(20437/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[184, 11, 20, 222, 16, 201, 14],⟨areaIndex (3,7,8),true,(28349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[183, 24, 214, 25, 230, 226, 225],⟨areaIndex (0,4,7),true,(3218/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[184, 25, 215, 26, 132, 28, 15],⟨areaIndex (0,7,8),true,(64879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[185, 26, 216, 27, 24, 7, 136],⟨areaIndex (4,7,8),true,(70813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[185, 210, 16, 28, 6, 180],⟨areaIndex (2,5,7),false,(261269/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(261269/500000)⟩, ⟨areaIndex (4,7,8),true,(70813/500000)⟩, ⟨areaIndex (0,7,8),true,(64879/500000)⟩,
   ⟨areaIndex (0,4,7),true,(3218/15625)⟩, ⟨areaIndex (3,7,8),true,(28349/250000)⟩, ⟨areaIndex (1,7,8),true,(20437/125000)⟩,
   ⟨areaIndex (0,2,5),true,(201087/500000)⟩, ⟨areaIndex (1,2,5),true,(217157/500000)⟩, ⟨areaIndex (2,5,7),true,(81387/250000)⟩,
   ⟨areaIndex (2,4,8),true,(37299/100000)⟩, ⟨areaIndex (2,4,8),false,(610841/1000000)⟩, ⟨areaIndex (1,5,7),true,(395751/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[149, 19, 8, 28, 236, 235, 233],⟨areaIndex (0,1,7),true,(60543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[182, 23, 9, 212, 13, 8],⟨areaIndex (1,2,7),true,(227719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 3, 25, 213, 215, 206, 34],⟨areaIndex (3,7,9),true,(129907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 199, 26, 212, 9, 17],⟨areaIndex (0,5,8),true,(67091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 200, 27, 213, 11, 15],⟨areaIndex (1,5,8),true,(36933/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 201],⟨areaIndex (2,3,5),true,(356623/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 202],⟨areaIndex (2,4,5),true,(185369/250000)⟩⟩, .regular ⟨.polynomial 47,[10, 27, 204],⟨areaIndex (0,4,9),true,(11143/25000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 10, 204],⟨areaIndex (0,5,7),true,(17847/50000)⟩⟩, .regular ⟨.polynomial 33,[7, 26, 220],⟨areaIndex (1,2,4),true,(99579/200000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 15, 206],⟨areaIndex (1,5,7),true,(101057/250000)⟩⟩, .regular ⟨.polynomial 35,[222, 34, 12],⟨areaIndex (2,4,8),true,(187087/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(187087/500000)⟩, ⟨areaIndex (1,5,7),true,(101057/250000)⟩, ⟨areaIndex (1,2,4),true,(99579/200000)⟩,
   ⟨areaIndex (0,5,7),true,(17847/50000)⟩, ⟨areaIndex (0,4,9),true,(11143/25000)⟩, ⟨areaIndex (2,4,5),true,(185369/250000)⟩,
   ⟨areaIndex (2,3,5),true,(356623/500000)⟩, ⟨areaIndex (1,5,8),true,(36933/250000)⟩, ⟨areaIndex (0,5,8),true,(67091/500000)⟩,
   ⟨areaIndex (3,7,9),true,(129907/1000000)⟩, ⟨areaIndex (1,2,7),true,(227719/1000000)⟩, ⟨areaIndex (0,1,7),true,(60543/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[16, 9, 207],⟨areaIndex (3,8,9),true,(336303/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 210, 208],⟨areaIndex (4,8,9),true,(163813/500000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 223, 20, 2, 195],⟨areaIndex (0,2,8),true,(7421/31250)⟩⟩, .regular ⟨.polynomial 4,[5, 23, 22, 226, 196],⟨areaIndex (1,2,7),true,(229679/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 224, 237, 24, 201],⟨areaIndex (2,5,9),true,(154743/1000000)⟩⟩, .regular ⟨.polynomial 5,[232, 25, 11, 228, 198],⟨areaIndex (2,3,7),true,(118973/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[252, 6, 245, 8, 211],⟨areaIndex (1,4,8),true,(12421/100000)⟩⟩, .regular ⟨.polynomial 38,[25, 215, 10, 228, 19],⟨areaIndex (0,5,8),true,(27021/200000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 216, 9, 229, 20],⟨areaIndex (1,5,8),true,(149241/1000000)⟩⟩, .regular ⟨.polynomial 10,[29, 248, 217, 251, 230, 24, 210],⟨areaIndex (2,7,8),true,(69787/500000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 240, 30, 242, 233, 241, 209],⟨areaIndex (4,5,7),true,(257031/1000000)⟩⟩, .regular ⟨.polynomial 40,[258, 234, 241, 253, 22, 238, 209],⟨areaIndex (0,3,7),true,(114879/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(114879/1000000)⟩, ⟨areaIndex (4,5,7),true,(257031/1000000)⟩, ⟨areaIndex (2,7,8),true,(69787/500000)⟩,
   ⟨areaIndex (1,5,8),true,(149241/1000000)⟩, ⟨areaIndex (0,5,8),true,(27021/200000)⟩, ⟨areaIndex (1,4,8),true,(12421/100000)⟩,
   ⟨areaIndex (2,3,7),true,(118973/1000000)⟩, ⟨areaIndex (2,5,9),true,(154743/1000000)⟩, ⟨areaIndex (1,2,7),true,(229679/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(7421/31250)⟩, ⟨areaIndex (4,8,9),true,(163813/500000)⟩, ⟨areaIndex (3,8,9),true,(336303/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[243, 235, 13, 239, 242, 17, 210],⟨areaIndex (3,5,7),true,(111609/500000)⟩⟩, .regular ⟨.polynomial 15,[254, 234, 163, 31, 252, 19, 206],⟨areaIndex (0,3,8),true,(67827/500000)⟩⟩,
   .regular ⟨.polynomial 52,[253, 9, 12, 32, 18, 235, 207],⟨areaIndex (0,8,9),true,(106403/500000)⟩⟩, .regular ⟨.polynomial 16,[247, 35, 233, 34, 245, 20, 176],⟨areaIndex (1,4,7),true,(8953/50000)⟩⟩,
   .regular ⟨.polynomial 19,[258, 224, 239, 8, 31, 237, 220],⟨areaIndex (4,5,8),true,(178411/1000000)⟩⟩, .regular ⟨.polynomial 22,[256, 9, 0],⟨areaIndex (0,4,5),true,(101629/250000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 32, 226],⟨areaIndex (0,5,7),true,(357863/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 249, 13],⟨areaIndex (1,2,3),true,(110413/250000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 4, 243],⟨areaIndex (1,2,4),true,(501739/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 38, 229],⟨areaIndex (1,5,7),true,(405737/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[215, 243, 5],⟨areaIndex (2,4,8),false,(305083/500000)⟩⟩, .regular ⟨.polynomial 25,[246, 13, 36],⟨areaIndex (2,4,8),true,(1871/5000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(1871/5000)⟩, ⟨areaIndex (2,4,8),false,(305083/500000)⟩, ⟨areaIndex (1,5,7),true,(405737/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(501739/1000000)⟩, ⟨areaIndex (1,2,3),true,(110413/250000)⟩, ⟨areaIndex (0,5,7),true,(357863/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(101629/250000)⟩, ⟨areaIndex (4,5,8),true,(178411/1000000)⟩, ⟨areaIndex (1,4,7),true,(8953/50000)⟩,
   ⟨areaIndex (0,8,9),true,(106403/500000)⟩, ⟨areaIndex (0,3,8),true,(67827/500000)⟩, ⟨areaIndex (3,5,7),true,(111609/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[245, 14, 232],⟨areaIndex (2,5,7),true,(162787/500000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(110413/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(101629/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[228, 10, 19, 266, 38, 11, 5],⟨areaIndex (1,7,8),true,(82649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[229, 11, 20, 267, 16, 246, 15],⟨areaIndex (3,7,8),true,(56819/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[228, 23, 259, 25, 275, 271, 270],⟨areaIndex (0,4,7),true,(51489/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[229, 24, 260, 26, 177, 27, 16],⟨areaIndex (0,7,8),true,(130769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[230, 25, 261, 27, 24, 7, 181],⟨areaIndex (4,7,8),true,(142099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[230, 255, 16, 28, 6, 225],⟨areaIndex (2,5,7),false,(259759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[194, 20, 8, 27, 281, 280, 278],⟨areaIndex (0,1,7),true,(1892/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[227, 23, 9, 257, 13, 8],⟨areaIndex (1,2,7),true,(231887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 3, 25, 258, 260, 251, 34],⟨areaIndex (3,7,9),true,(130083/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130083/1000000)⟩, ⟨areaIndex (1,2,7),true,(231887/1000000)⟩, ⟨areaIndex (0,1,7),true,(1892/15625)⟩,
   ⟨areaIndex (2,5,7),false,(259759/500000)⟩, ⟨areaIndex (4,7,8),true,(142099/1000000)⟩, ⟨areaIndex (0,7,8),true,(130769/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(51489/250000)⟩, ⟨areaIndex (3,7,8),true,(56819/500000)⟩, ⟨areaIndex (1,7,8),true,(82649/500000)⟩,
   ⟨areaIndex (0,2,5),true,(101629/250000)⟩, ⟨areaIndex (1,2,5),true,(110413/250000)⟩, ⟨areaIndex (2,5,7),true,(162787/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 244, 26, 257, 9, 17],⟨areaIndex (0,5,8),true,(136833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 245, 27, 258, 11, 15],⟨areaIndex (1,5,8),true,(37923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 246, 28, 259, 43, 27],⟨areaIndex (4,5,8),true,(22343/125000)⟩⟩, .regular ⟨.polynomial 30,[10, 247],⟨areaIndex (2,3,5),true,(44593/62500)⟩⟩,
   .regular ⟨.polynomial 31,[8, 248],⟨areaIndex (2,4,5),true,(741949/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 10, 249],⟨areaIndex (0,5,7),true,(180301/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 26, 265],⟨areaIndex (1,2,4),true,(503947/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 15, 251],⟨areaIndex (1,5,7),true,(40999/100000)⟩⟩,
   .regular ⟨.polynomial 1,[237, 265, 5],⟨areaIndex (2,4,8),false,(609833/1000000)⟩⟩, .regular ⟨.polynomial 35,[268, 35, 13],⟨areaIndex (2,4,8),true,(374673/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 10, 253],⟨areaIndex (3,8,9),true,(336721/1000000)⟩⟩, .regular ⟨.polynomial 37,[289, 268, 20, 1, 240],⟨areaIndex (0,2,8),true,(47909/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(47909/200000)⟩, ⟨areaIndex (3,8,9),true,(336721/1000000)⟩, ⟨areaIndex (2,4,8),true,(374673/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(609833/1000000)⟩, ⟨areaIndex (1,5,7),true,(40999/100000)⟩, ⟨areaIndex (1,2,4),true,(503947/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(180301/500000)⟩, ⟨areaIndex (2,4,5),true,(741949/1000000)⟩, ⟨areaIndex (2,3,5),true,(44593/62500)⟩,
   ⟨areaIndex (4,5,8),true,(22343/125000)⟩, ⟨areaIndex (1,5,8),true,(37923/250000)⟩, ⟨areaIndex (0,5,8),true,(136833/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 4,[5, 23, 22, 271, 241],⟨areaIndex (1,2,7),true,(232703/1000000)⟩⟩, .regular ⟨.polynomial 55,[23, 269, 282, 24, 246],⟨areaIndex (2,5,9),true,(156243/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[277, 25, 10, 273, 243],⟨areaIndex (2,3,7),true,(59501/500000)⟩⟩, .regular ⟨.polynomial 53,[278, 1, 276, 10, 212],⟨areaIndex (2,4,9),true,(24119/250000)⟩⟩,
   .regular ⟨.polynomial 50,[298, 6, 291, 9, 257],⟨areaIndex (1,4,8),true,(7809/62500)⟩⟩, .regular ⟨.polynomial 38,[26, 261, 11, 274, 20],⟨areaIndex (0,5,8),true,(137323/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[28, 262, 10, 275, 21],⟨areaIndex (1,5,8),true,(76227/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 263, 276, 44, 22],⟨areaIndex (4,5,8),true,(178829/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 295, 264, 298, 277, 26, 257],⟨areaIndex (2,7,8),true,(139577/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 287, 32, 289, 280, 288, 256],⟨areaIndex (4,5,7),true,(257101/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[305, 281, 288, 300, 24, 285, 256],⟨areaIndex (0,3,7),true,(359/3125)⟩⟩, .regular ⟨.polynomial 54,[28, 7, 266, 301, 44, 282, 14],⟨areaIndex (0,7,9),true,(149671/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(149671/1000000)⟩, ⟨areaIndex (0,3,7),true,(359/3125)⟩, ⟨areaIndex (4,5,7),true,(257101/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(139577/1000000)⟩, ⟨areaIndex (4,5,8),true,(178829/1000000)⟩, ⟨areaIndex (1,5,8),true,(76227/500000)⟩,
   ⟨areaIndex (0,5,8),true,(137323/1000000)⟩, ⟨areaIndex (1,4,8),true,(7809/62500)⟩, ⟨areaIndex (2,4,9),true,(24119/250000)⟩,
   ⟨areaIndex (2,3,7),true,(59501/500000)⟩, ⟨areaIndex (2,5,9),true,(156243/1000000)⟩, ⟨areaIndex (1,2,7),true,(232703/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[291, 283, 16, 287, 290, 19, 258],⟨areaIndex (3,5,7),true,(112077/500000)⟩⟩, .regular ⟨.polynomial 15,[302, 282, 211, 34, 300, 21, 254],⟨areaIndex (0,3,8),true,(6809/50000)⟩⟩,
   .regular ⟨.polynomial 16,[294, 37, 280, 36, 292, 21, 223],⟨areaIndex (1,4,7),true,(35973/200000)⟩⟩, .regular ⟨.polynomial 22,[302, 9, 7],⟨areaIndex (0,4,5),true,(6393/15625)⟩⟩,
   .regular ⟨.polynomial 43,[10, 33, 272],⟨areaIndex (0,5,7),true,(90273/250000)⟩⟩, .regular ⟨.polynomial 44,[16, 295, 14],⟨areaIndex (1,2,3),true,(88941/200000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 3, 289],⟨areaIndex (1,2,4),true,(15799/31250)⟩⟩, .regular ⟨.polynomial 46,[12, 39, 275],⟨areaIndex (1,5,7),true,(6418/15625)⟩⟩,
   .regular ⟨.polynomial 24,[261, 289, 12],⟨areaIndex (2,4,8),false,(152437/250000)⟩⟩, .regular ⟨.polynomial 25,[292, 12, 37],⟨areaIndex (2,4,8),true,(93669/250000)⟩⟩,
   .regular ⟨.polynomial 26,[291, 13, 278],⟨areaIndex (2,5,7),true,(325577/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(88941/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(88941/200000)⟩, ⟨areaIndex (2,5,7),true,(325577/1000000)⟩, ⟨areaIndex (2,4,8),true,(93669/250000)⟩,
   ⟨areaIndex (2,4,8),false,(152437/250000)⟩, ⟨areaIndex (1,5,7),true,(6418/15625)⟩, ⟨areaIndex (1,2,4),true,(15799/31250)⟩,
   ⟨areaIndex (1,2,3),true,(88941/200000)⟩, ⟨areaIndex (0,5,7),true,(90273/250000)⟩, ⟨areaIndex (0,4,5),true,(6393/15625)⟩,
   ⟨areaIndex (1,4,7),true,(35973/200000)⟩, ⟨areaIndex (0,3,8),true,(6809/50000)⟩, ⟨areaIndex (3,5,7),true,(112077/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(6393/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[274, 17, 19, 312, 39, 10, 5],⟨areaIndex (1,7,8),true,(166209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[275, 18, 20, 313, 15, 292, 13],⟨areaIndex (3,7,8),true,(56881/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[274, 24, 305, 26, 321, 317, 316],⟨areaIndex (0,4,7),true,(102979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[275, 25, 306, 27, 223, 28, 14],⟨areaIndex (0,7,8),true,(65687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[276, 26, 307, 28, 24, 7, 227],⟨areaIndex (4,7,8),true,(14229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[276, 301, 15, 29, 6, 271],⟨areaIndex (2,5,7),false,(518237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[240, 18, 8, 28, 327, 326, 324],⟨areaIndex (0,1,7),true,(121089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[273, 22, 9, 303, 13, 8],⟨areaIndex (1,2,7),true,(1869/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[12, 3, 24, 304, 306, 297, 34],⟨areaIndex (3,7,9),true,(32543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 290, 25, 303, 9, 17],⟨areaIndex (0,5,8),true,(138223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[4, 291, 26, 304, 11, 15],⟨areaIndex (1,5,8),true,(30703/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(30703/200000)⟩, ⟨areaIndex (0,5,8),true,(138223/1000000)⟩, ⟨areaIndex (3,7,9),true,(32543/250000)⟩,
   ⟨areaIndex (1,2,7),true,(1869/8000)⟩, ⟨areaIndex (0,1,7),true,(121089/1000000)⟩, ⟨areaIndex (2,5,7),false,(518237/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(14229/100000)⟩, ⟨areaIndex (0,7,8),true,(65687/500000)⟩, ⟨areaIndex (0,4,7),true,(102979/500000)⟩,
   ⟨areaIndex (3,7,8),true,(56881/500000)⟩, ⟨areaIndex (1,7,8),true,(166209/1000000)⟩, ⟨areaIndex (0,2,5),true,(6393/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 30,[9, 292],⟨areaIndex (2,3,5),true,(178403/250000)⟩⟩, .regular ⟨.polynomial 31,[7, 293],⟨areaIndex (2,4,5),true,(37107/50000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 26, 295],⟨areaIndex (0,4,9),true,(448629/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 10, 295],⟨areaIndex (0,5,7),true,(362597/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 25, 311],⟨areaIndex (1,2,4),true,(50649/100000)⟩⟩, .regular ⟨.polynomial 34,[5, 15, 297],⟨areaIndex (1,5,7),true,(103181/250000)⟩⟩,
   .regular ⟨.polynomial 35,[313, 33, 12],⟨areaIndex (2,4,8),true,(374867/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 9, 298],⟨areaIndex (3,8,9),true,(168467/500000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 301, 299],⟨areaIndex (4,8,9),true,(32829/100000)⟩⟩, .regular ⟨.polynomial 37,[335, 314, 20, 2, 286],⟨areaIndex (0,2,8),true,(60189/250000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 23, 22, 317, 287],⟨areaIndex (1,2,7),true,(116983/500000)⟩⟩, .regular ⟨.polynomial 55,[23, 315, 328, 24, 292],⟨areaIndex (2,5,9),true,(31373/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(31373/200000)⟩, ⟨areaIndex (1,2,7),true,(116983/500000)⟩, ⟨areaIndex (0,2,8),true,(60189/250000)⟩,
   ⟨areaIndex (4,8,9),true,(32829/100000)⟩, ⟨areaIndex (3,8,9),true,(168467/500000)⟩, ⟨areaIndex (2,4,8),true,(374867/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103181/250000)⟩, ⟨areaIndex (1,2,4),true,(50649/100000)⟩, ⟨areaIndex (0,5,7),true,(362597/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(448629/1000000)⟩, ⟨areaIndex (2,4,5),true,(37107/50000)⟩, ⟨areaIndex (2,3,5),true,(178403/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 5,[323, 25, 11, 319, 289],⟨areaIndex (2,3,7),true,(23803/200000)⟩⟩, .regular ⟨.polynomial 50,[343, 6, 336, 8, 302],⟨areaIndex (1,4,8),true,(501/4000)⟩⟩,
   .regular ⟨.polynomial 38,[25, 306, 10, 319, 19],⟨areaIndex (0,5,8),true,(138493/1000000)⟩⟩, .regular ⟨.polynomial 51,[27, 307, 9, 320, 20],⟨areaIndex (1,5,8),true,(153869/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 308, 321, 42, 21],⟨areaIndex (4,5,8),true,(89659/500000)⟩⟩, .regular ⟨.polynomial 10,[30, 340, 309, 343, 322, 25, 302],⟨areaIndex (2,7,8),true,(69789/500000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 332, 31, 334, 325, 333, 301],⟨areaIndex (4,5,7),true,(257127/1000000)⟩⟩, .regular ⟨.polynomial 14,[334, 326, 13, 330, 333, 17, 301],⟨areaIndex (3,5,7),true,(112297/500000)⟩⟩,
   .regular ⟨.polynomial 15,[345, 325, 254, 31, 343, 19, 297],⟨areaIndex (0,3,8),true,(68249/500000)⟩⟩, .regular ⟨.polynomial 52,[344, 9, 12, 32, 18, 326, 298],⟨areaIndex (0,8,9),true,(216239/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[338, 35, 324, 34, 336, 20, 267],⟨areaIndex (1,4,7),true,(180199/1000000)⟩⟩, .regular ⟨.polynomial 22,[346, 8, 6],⟨areaIndex (0,4,5),true,(410811/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(410811/1000000)⟩, ⟨areaIndex (1,4,7),true,(180199/1000000)⟩, ⟨areaIndex (0,8,9),true,(216239/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(68249/500000)⟩, ⟨areaIndex (3,5,7),true,(112297/500000)⟩, ⟨areaIndex (4,5,7),true,(257127/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(69789/500000)⟩, ⟨areaIndex (4,5,8),true,(89659/500000)⟩, ⟨areaIndex (1,5,8),true,(153869/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(138493/1000000)⟩, ⟨areaIndex (1,4,8),true,(501/4000)⟩, ⟨areaIndex (2,3,7),true,(23803/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[9, 31, 316],⟨areaIndex (0,5,7),true,(362867/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 339, 12],⟨areaIndex (1,2,3),true,(445981/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 3, 333],⟨areaIndex (1,2,4),true,(101433/200000)⟩⟩, .regular ⟨.polynomial 46,[11, 37, 319],⟨areaIndex (1,5,7),true,(206539/500000)⟩⟩,
   .regular ⟨.polynomial 24,[305, 333, 11],⟨areaIndex (2,4,8),false,(609259/1000000)⟩⟩, .regular ⟨.polynomial 25,[336, 11, 35],⟨areaIndex (2,4,8),true,(93717/250000)⟩⟩,
   .regular ⟨.polynomial 26,[335, 12, 322],⟨areaIndex (2,5,7),true,(162789/500000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(445981/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8],⟨areaIndex (0,2,5),true,(410811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[318, 16, 18, 356, 37, 10, 5],⟨areaIndex (1,7,8),true,(166637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[319, 17, 19, 357, 59, 336, 14],⟨areaIndex (3,7,8),true,(113829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[318, 22, 349, 24, 266, 25, 14],⟨areaIndex (0,7,8),true,(131707/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(131707/1000000)⟩, ⟨areaIndex (3,7,8),true,(113829/1000000)⟩, ⟨areaIndex (1,7,8),true,(166637/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(410811/1000000)⟩, ⟨areaIndex (1,2,5),true,(445981/1000000)⟩, ⟨areaIndex (2,5,7),true,(162789/500000)⟩,
   ⟨areaIndex (2,4,8),true,(93717/250000)⟩, ⟨areaIndex (2,4,8),false,(609259/1000000)⟩, ⟨areaIndex (1,5,7),true,(206539/500000)⟩,
   ⟨areaIndex (1,2,4),true,(101433/200000)⟩, ⟨areaIndex (1,2,3),true,(445981/1000000)⟩, ⟨areaIndex (0,5,7),true,(362867/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[319, 23, 350, 25, 22, 6, 270],⟨areaIndex (4,7,8),true,(142369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[319, 344, 14, 26, 5, 314],⟨areaIndex (2,5,7),false,(103541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[315, 19, 7, 345, 11, 6],⟨areaIndex (1,2,7),true,(4687/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[10, 2, 21, 346, 348, 339, 31],⟨areaIndex (3,7,9),true,(26047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 332, 22, 345, 7, 15],⟨areaIndex (0,5,8),true,(69491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 333, 23, 346, 9, 13],⟨areaIndex (1,5,8),true,(1929/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 334, 24, 347, 40, 23],⟨areaIndex (4,5,8),true,(179507/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 335],⟨areaIndex (2,3,5),true,(713679/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 336],⟨areaIndex (2,4,5),true,(742219/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 9, 337],⟨areaIndex (0,5,7),true,(363689/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 23, 353],⟨areaIndex (1,2,4),true,(507549/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 13, 339],⟨areaIndex (1,5,7),true,(413957/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(413957/1000000)⟩, ⟨areaIndex (1,2,4),true,(507549/1000000)⟩, ⟨areaIndex (0,5,7),true,(363689/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(742219/1000000)⟩, ⟨areaIndex (2,3,5),true,(713679/1000000)⟩, ⟨areaIndex (4,5,8),true,(179507/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1929/12500)⟩, ⟨areaIndex (0,5,8),true,(69491/500000)⟩, ⟨areaIndex (3,7,9),true,(26047/200000)⟩,
   ⟨areaIndex (1,2,7),true,(4687/20000)⟩, ⟨areaIndex (2,5,7),false,(103541/200000)⟩, ⟨areaIndex (4,7,8),true,(142369/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 1,[325, 353, 5],⟨areaIndex (2,4,8),false,(60907/100000)⟩⟩, .regular ⟨.polynomial 35,[356, 31, 12],⟨areaIndex (2,4,8),true,(374947/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 10, 341],⟨areaIndex (3,8,9),true,(42133/125000)⟩⟩, .regular ⟨.polynomial 37,[377, 356, 18, 1, 328],⟨areaIndex (0,2,8),true,(120749/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 21, 20, 359, 329],⟨areaIndex (1,2,7),true,(58623/250000)⟩⟩, .regular ⟨.polynomial 55,[21, 357, 370, 22, 334],⟨areaIndex (2,5,9),true,(1257/8000)⟩⟩,
   .regular ⟨.polynomial 5,[365, 23, 10, 361, 331],⟨areaIndex (2,3,7),true,(119023/1000000)⟩⟩, .regular ⟨.polynomial 53,[366, 1, 364, 10, 300],⟨areaIndex (2,4,9),true,(96619/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[386, 6, 379, 9, 345],⟨areaIndex (1,4,8),true,(125377/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 349, 11, 362, 19],⟨areaIndex (0,5,8),true,(13913/100000)⟩⟩,
   .regular ⟨.polynomial 51,[26, 350, 10, 363, 20],⟨areaIndex (1,5,8),true,(77239/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 351, 364, 40, 21],⟨areaIndex (4,5,8),true,(179521/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(179521/1000000)⟩, ⟨areaIndex (1,5,8),true,(77239/500000)⟩, ⟨areaIndex (0,5,8),true,(13913/100000)⟩,
   ⟨areaIndex (1,4,8),true,(125377/1000000)⟩, ⟨areaIndex (2,4,9),true,(96619/1000000)⟩, ⟨areaIndex (2,3,7),true,(119023/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(1257/8000)⟩, ⟨areaIndex (1,2,7),true,(58623/250000)⟩, ⟨areaIndex (0,2,8),true,(120749/500000)⟩,
   ⟨areaIndex (3,8,9),true,(42133/125000)⟩, ⟨areaIndex (2,4,8),true,(374947/1000000)⟩, ⟨areaIndex (2,4,8),false,(60907/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 13,[15, 374, 29, 376, 367, 375, 343],⟨areaIndex (4,5,7),true,(128569/500000)⟩⟩, .regular ⟨.polynomial 54,[25, 5, 352, 387, 39, 368, 12],⟨areaIndex (0,7,9),true,(75281/500000)⟩⟩,
   .regular ⟨.polynomial 14,[377, 369, 14, 373, 376, 17, 344],⟨areaIndex (3,5,7),true,(28099/125000)⟩⟩, .regular ⟨.polynomial 15,[388, 368, 297, 30, 386, 19, 340],⟨areaIndex (0,3,8),true,(17087/125000)⟩⟩,
   .regular ⟨.polynomial 16,[380, 33, 366, 32, 378, 19, 309],⟨areaIndex (1,4,7),true,(90169/500000)⟩⟩, .regular ⟨.polynomial 22,[388, 7, 5],⟨areaIndex (0,4,5),true,(411651/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 30, 358],⟨areaIndex (0,5,7),true,(363837/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 381, 12],⟨areaIndex (1,2,3),true,(89303/200000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 3, 375],⟨areaIndex (1,2,4),true,(50783/100000)⟩⟩, .regular ⟨.polynomial 46,[10, 35, 361],⟨areaIndex (1,5,7),true,(82823/200000)⟩⟩,
   .regular ⟨.polynomial 24,[347, 375, 10],⟨areaIndex (2,4,8),false,(19033/31250)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(89303/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(89303/200000)⟩, ⟨areaIndex (2,4,8),false,(19033/31250)⟩, ⟨areaIndex (1,5,7),true,(82823/200000)⟩,
   ⟨areaIndex (1,2,4),true,(50783/100000)⟩, ⟨areaIndex (1,2,3),true,(89303/200000)⟩, ⟨areaIndex (0,5,7),true,(363837/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(411651/1000000)⟩, ⟨areaIndex (1,4,7),true,(90169/500000)⟩, ⟨areaIndex (0,3,8),true,(17087/125000)⟩,
   ⟨areaIndex (3,5,7),true,(28099/125000)⟩, ⟨areaIndex (0,7,9),true,(75281/500000)⟩, ⟨areaIndex (4,5,7),true,(128569/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(411651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[358, 13, 15, 396, 77, 8, 3],⟨areaIndex (1,7,8),true,(33367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[359, 14, 16, 397, 99, 376, 11],⟨areaIndex (3,7,8),true,(56929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[358, 20, 389, 22, 405, 401, 400],⟨areaIndex (0,4,7),true,(205959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[359, 21, 390, 23, 307, 24, 12],⟨areaIndex (0,7,8),true,(1319/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[360, 22, 391, 24, 20, 27, 311],⟨areaIndex (4,7,8),true,(142401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[360, 385, 13, 25, 6, 355],⟨areaIndex (2,5,7),false,(517483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[356, 18, 48, 386, 10, 7],⟨areaIndex (1,2,7),true,(58663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 2, 62, 387, 389, 380, 29],⟨areaIndex (3,7,9),true,(130267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 373, 63, 386, 8, 14],⟨areaIndex (0,5,8),true,(139367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[3, 374, 64, 387, 10, 12],⟨areaIndex (1,5,8),true,(154669/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 375],⟨areaIndex (2,3,5),true,(178427/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(178427/250000)⟩, ⟨areaIndex (1,5,8),true,(154669/1000000)⟩, ⟨areaIndex (0,5,8),true,(139367/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(130267/1000000)⟩, ⟨areaIndex (1,2,7),true,(58663/250000)⟩, ⟨areaIndex (2,5,7),false,(517483/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(142401/1000000)⟩, ⟨areaIndex (0,7,8),true,(1319/10000)⟩, ⟨areaIndex (0,4,7),true,(205959/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(56929/500000)⟩, ⟨areaIndex (1,7,8),true,(33367/200000)⟩, ⟨areaIndex (0,2,5),true,(411651/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 31,[6, 376],⟨areaIndex (2,4,5),true,(742251/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 23, 378],⟨areaIndex (0,4,9),true,(449521/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 9, 378],⟨areaIndex (0,5,7),true,(364267/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 22, 394],⟨areaIndex (1,2,4),true,(50799/100000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 14, 380],⟨areaIndex (1,5,7),true,(51813/125000)⟩⟩, .regular ⟨.polynomial 35,[396, 71, 11],⟨areaIndex (2,4,8),true,(374979/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 9, 381],⟨areaIndex (3,8,9),true,(2697/8000)⟩⟩, .regular ⟨.polynomial 48,[13, 384, 382],⟨areaIndex (4,8,9),true,(328401/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[418, 397, 19, 2, 369],⟨areaIndex (0,2,8),true,(24187/100000)⟩⟩, .regular ⟨.polynomial 4,[5, 62, 21, 400, 370],⟨areaIndex (1,2,7),true,(234711/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 398, 411, 63, 375],⟨areaIndex (2,5,9),true,(78617/500000)⟩⟩, .regular ⟨.polynomial 5,[406, 64, 11, 402, 372],⟨areaIndex (2,3,7),true,(59513/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(59513/500000)⟩, ⟨areaIndex (2,5,9),true,(78617/500000)⟩, ⟨areaIndex (1,2,7),true,(234711/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(24187/100000)⟩, ⟨areaIndex (4,8,9),true,(328401/1000000)⟩, ⟨areaIndex (3,8,9),true,(2697/8000)⟩,
   ⟨areaIndex (2,4,8),true,(374979/1000000)⟩, ⟨areaIndex (1,5,7),true,(51813/125000)⟩, ⟨areaIndex (1,2,4),true,(50799/100000)⟩,
   ⟨areaIndex (0,5,7),true,(364267/1000000)⟩, ⟨areaIndex (0,4,9),true,(449521/1000000)⟩, ⟨areaIndex (2,4,5),true,(742251/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 50,[426, 6, 419, 8, 385],⟨areaIndex (1,4,8),true,(125429/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 389, 10, 402, 18],⟨areaIndex (0,5,8),true,(34861/250000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 390, 403, 37, 19],⟨areaIndex (4,5,8),true,(89803/500000)⟩⟩, .regular ⟨.polynomial 13,[14, 413, 68, 415, 406, 414, 382],⟨areaIndex (4,5,7),true,(128571/500000)⟩⟩,
   .regular ⟨.polynomial 14,[415, 407, 11, 411, 414, 15, 382],⟨areaIndex (3,5,7),true,(224879/1000000)⟩⟩, .regular ⟨.polynomial 15,[426, 406, 335, 28, 424, 17, 378],⟨areaIndex (0,3,8),true,(34199/250000)⟩⟩,
   .regular ⟨.polynomial 52,[425, 7, 10, 29, 16, 407, 379],⟨areaIndex (0,8,9),true,(108677/500000)⟩⟩, .regular ⟨.polynomial 16,[419, 72, 405, 31, 417, 18, 348],⟨areaIndex (1,4,7),true,(45099/250000)⟩⟩,
   .regular ⟨.polynomial 22,[427, 6, 5],⟨areaIndex (0,4,5),true,(8241/20000)⟩⟩, .regular ⟨.polynomial 43,[7, 28, 397],⟨areaIndex (0,5,7),true,(45543/125000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 420, 10],⟨areaIndex (1,2,3),true,(446737/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 3, 414],⟨areaIndex (1,2,4),true,(508107/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(508107/1000000)⟩, ⟨areaIndex (1,2,3),true,(446737/1000000)⟩, ⟨areaIndex (0,5,7),true,(45543/125000)⟩,
   ⟨areaIndex (0,4,5),true,(8241/20000)⟩, ⟨areaIndex (1,4,7),true,(45099/250000)⟩, ⟨areaIndex (0,8,9),true,(108677/500000)⟩,
   ⟨areaIndex (0,3,8),true,(34199/250000)⟩, ⟨areaIndex (3,5,7),true,(224879/1000000)⟩, ⟨areaIndex (4,5,7),true,(128571/500000)⟩,
   ⟨areaIndex (4,5,8),true,(89803/500000)⟩, ⟨areaIndex (0,5,8),true,(34861/250000)⟩, ⟨areaIndex (1,4,8),true,(125429/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 56,[353, 77, 7],⟨areaIndex (2,3,7),false,(356543/1000000)⟩⟩, .regular ⟨.polynomial 24,[386, 414, 10],⟨areaIndex (2,4,8),false,(608971/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (1,2,5),true,(446737/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(8241/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[397, 13, 14, 435, 443, 428, 427],⟨areaIndex (1,3,8),true,(43601/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[398, 14, 15, 436, 138, 415, 12],⟨areaIndex (3,7,8),true,(113871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[397, 18, 428, 20, 345, 21, 12],⟨areaIndex (0,7,8),true,(26399/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[398, 19, 429, 21, 18, 25, 349],⟨areaIndex (4,7,8),true,(71207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[398, 423, 12, 22, 5, 393],⟨areaIndex (2,5,7),false,(51739/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[394, 17, 86, 424, 9, 6],⟨areaIndex (1,2,7),true,(117389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[8, 2, 100, 425, 427, 418, 27],⟨areaIndex (3,7,9),true,(130281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 411, 101, 424, 7, 13],⟨areaIndex (0,5,8),true,(27911/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27911/200000)⟩, ⟨areaIndex (3,7,9),true,(130281/1000000)⟩, ⟨areaIndex (1,2,7),true,(117389/500000)⟩,
   ⟨areaIndex (2,5,7),false,(51739/100000)⟩, ⟨areaIndex (4,7,8),true,(71207/500000)⟩, ⟨areaIndex (0,7,8),true,(26399/200000)⟩,
   ⟨areaIndex (3,7,8),true,(113871/1000000)⟩, ⟨areaIndex (1,3,8),true,(43601/200000)⟩, ⟨areaIndex (0,2,5),true,(8241/20000)⟩,
   ⟨areaIndex (1,2,5),true,(446737/1000000)⟩, ⟨areaIndex (2,4,8),false,(608971/1000000)⟩, ⟨areaIndex (2,3,7),false,(356543/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[3, 412, 102, 425, 365, 11],⟨areaIndex (2,3,8),false,(25801/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 413, 103, 426, 36, 21],⟨areaIndex (4,5,8),true,(179639/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 414],⟨areaIndex (2,3,5),true,(713721/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 415],⟨areaIndex (2,4,5),true,(92783/125000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 9, 416],⟨areaIndex (0,5,7),true,(7291/20000)⟩⟩, .regular ⟨.polynomial 57,[7, 439, 29],⟨areaIndex (1,2,3),true,(111701/250000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 22, 433],⟨areaIndex (1,2,4),true,(254087/500000)⟩⟩, .regular ⟨.polynomial 1,[404, 432, 5],⟨areaIndex (2,4,8),false,(304469/500000)⟩⟩,
   .regular ⟨.polynomial 35,[435, 110, 12],⟨areaIndex (2,4,8),true,(23437/62500)⟩⟩, .regular ⟨.polynomial 4,[2, 98, 18, 436, 406],⟨areaIndex (1,2,7),true,(117401/500000)⟩⟩,
   .regular ⟨.polynomial 58,[3, 435, 19, 1, 407],⟨areaIndex (1,2,8),true,(121817/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 435, 448, 100, 412],⟨areaIndex (2,5,9),true,(157279/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(157279/1000000)⟩, ⟨areaIndex (1,2,8),true,(121817/500000)⟩, ⟨areaIndex (1,2,7),true,(117401/500000)⟩,
   ⟨areaIndex (2,4,8),true,(23437/62500)⟩, ⟨areaIndex (2,4,8),false,(304469/500000)⟩, ⟨areaIndex (1,2,4),true,(254087/500000)⟩,
   ⟨areaIndex (1,2,3),true,(111701/250000)⟩, ⟨areaIndex (0,5,7),true,(7291/20000)⟩, ⟨areaIndex (2,4,5),true,(92783/125000)⟩,
   ⟨areaIndex (2,3,5),true,(713721/1000000)⟩, ⟨areaIndex (4,5,8),true,(179639/1000000)⟩, ⟨areaIndex (2,3,8),false,(25801/40000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 5,[443, 101, 9, 439, 409],⟨areaIndex (2,3,7),true,(119027/1000000)⟩⟩, .regular ⟨.polynomial 53,[444, 1, 442, 9, 378],⟨areaIndex (2,4,9),true,(96643/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 426, 9, 439, 17],⟨areaIndex (0,5,8),true,(17449/125000)⟩⟩, .regular ⟨.polynomial 8,[11, 427, 440, 35, 18],⟨areaIndex (4,5,8),true,(179641/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 450, 105, 452, 443, 451, 419],⟨areaIndex (4,5,7),true,(32143/125000)⟩⟩, .regular ⟨.polynomial 54,[22, 3, 428, 463, 34, 444, 9],⟨areaIndex (0,7,9),true,(4713/31250)⟩⟩,
   .regular ⟨.polynomial 16,[454, 107, 440, 27, 452, 14, 383],⟨areaIndex (1,4,7),true,(9021/50000)⟩⟩, .regular ⟨.polynomial 59,[13, 430, 26, 443, 8, 20, 18],⟨areaIndex (1,7,9),true,(145061/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[165, 2, 21],⟨areaIndex (0,3,9),true,(395977/1000000)⟩⟩, .regular ⟨.polynomial 22,[464, 6, 5],⟨areaIndex (0,4,5),true,(412233/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 27, 434],⟨areaIndex (0,5,7),true,(364587/1000000)⟩⟩, .regular ⟨.polynomial 44,[13, 457, 10],⟨areaIndex (1,2,3),true,(446829/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(446829/1000000)⟩, ⟨areaIndex (0,5,7),true,(364587/1000000)⟩, ⟨areaIndex (0,4,5),true,(412233/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(395977/1000000)⟩, ⟨areaIndex (1,7,9),true,(145061/1000000)⟩, ⟨areaIndex (1,4,7),true,(9021/50000)⟩,
   ⟨areaIndex (0,7,9),true,(4713/31250)⟩, ⟨areaIndex (4,5,7),true,(32143/125000)⟩, ⟨areaIndex (4,5,8),true,(179641/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17449/125000)⟩, ⟨areaIndex (2,4,9),true,(96643/1000000)⟩, ⟨areaIndex (2,3,7),true,(119027/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 45,[14, 5, 451],⟨areaIndex (1,2,4),true,(254111/500000)⟩⟩, .regular ⟨.polynomial 60,[459, 5, 26],⟨areaIndex (1,3,9),true,(184171/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(446829/1000000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (0,2,5),true,(412233/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[24],⟨areaIndex (2,3,4),false,(32217/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[431, 456, 10, 19, 2, 426],⟨areaIndex (2,5,7),false,(64669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[427, 13, 119, 457, 476, 2],⟨areaIndex (0,2,7),true,(34657/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[428, 14, 120, 458, 6, 4],⟨areaIndex (1,2,7),true,(23483/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 444, 134, 457, 4, 9],⟨areaIndex (0,5,8),true,(69821/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[3, 445, 135, 458, 29, 16],⟨areaIndex (4,5,8),true,(35931/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(35931/200000)⟩, ⟨areaIndex (0,5,8),true,(69821/500000)⟩, ⟨areaIndex (1,2,7),true,(23483/100000)⟩,
   ⟨areaIndex (0,2,7),true,(34657/125000)⟩, ⟨areaIndex (2,5,7),false,(64669/125000)⟩, ⟨areaIndex (2,3,4),false,(32217/125000)⟩,
   ⟨areaIndex (0,2,5),true,(412233/1000000)⟩, ⟨areaIndex (1,2,5),true,(446829/1000000)⟩, ⟨areaIndex (1,3,9),true,(184171/500000)⟩,
   ⟨areaIndex (1,2,4),true,(254111/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(412233/1000000)⟩, ⟨areaIndex (0,2,7),true,(34657/125000)⟩, ⟨areaIndex (0,3,9),true,(395977/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(69821/500000)⟩, ⟨areaIndex (1,2,3),true,(446829/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(254111/500000)⟩, ⟨areaIndex (1,2,7),true,(23483/100000)⟩, ⟨areaIndex (1,3,9),true,(184171/500000)⟩,
   ⟨areaIndex (2,3,4),false,(32217/125000)⟩, ⟨areaIndex (2,4,8),true,(23437/62500)⟩, ⟨areaIndex (2,5,7),true,(162789/500000)⟩,
   ⟨areaIndex (4,5,8),true,(35931/200000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmpStage1
