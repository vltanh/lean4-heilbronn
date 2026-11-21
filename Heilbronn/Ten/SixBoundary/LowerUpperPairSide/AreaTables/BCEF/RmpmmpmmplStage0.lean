module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(143679/500000)), ((60981/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(143679/500000)), ((38007/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((24177/62500),(8181/10000)), ((181137/1000000),(590137/1000000)), ((501557/1000000),(907/1000)), ((456719/1000000),(427423/500000)), ((71/100),(1)), ((119863/1000000),(280439/500000))]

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
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(858764771/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(734983/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,8),false,(1524958779973/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(810352128003/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(1681785812689/2000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(143679/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303761314371/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(356321/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(20049/100000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(260148086317/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(490817074697/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(709127849921/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(22315857619/62500000000)⟩, ⟨areaIndex (0,1,8),true,(95722121611/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (734983/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1524958779973/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (810352128003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1681785812689/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (20049/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (260148086317/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (490817074697/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (709127849921/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (22315857619/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (95722121611/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 4 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 1 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,3,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[41, 39, 17],⟨areaIndex (0,3,5),true,(158037/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 31, 20],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 42, 50, 47, 14],⟨areaIndex (0,2,5),true,(9053/62500)⟩⟩, .regular ⟨.polynomial 3,[53, 23, 45, 34, 5],⟨areaIndex (0,3,7),true,(52233/500000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 23, 45, 37, 12],⟨areaIndex (1,3,8),true,(24797/250000)⟩⟩, .regular ⟨.polynomial 5,[51, 24, 46, 32, 13],⟨areaIndex (2,3,8),true,(58973/500000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 27, 46, 33, 14],⟨areaIndex (2,4,5),true,(117667/1000000)⟩⟩, .regular ⟨.polynomial 7,[52, 26, 49, 30, 7],⟨areaIndex (0,4,8),true,(6183/31250)⟩⟩,
   .regular ⟨.polynomial 8,[44, 27, 41, 31, 8],⟨areaIndex (1,4,8),true,(126619/500000)⟩⟩, .regular ⟨.polynomial 9,[33, 4, 31, 42, 32, 40, 13],⟨areaIndex (4,7,8),true,(146177/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 33, 27, 55, 51, 3, 10],⟨areaIndex (0,5,8),true,(38457/250000)⟩⟩, .regular ⟨.polynomial 11,[44, 33, 30, 46, 6, 35, 9],⟨areaIndex (2,3,7),true,(118803/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(118803/1000000)⟩, ⟨areaIndex (0,5,8),true,(38457/250000)⟩, ⟨areaIndex (4,7,8),true,(146177/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(126619/500000)⟩, ⟨areaIndex (0,4,8),true,(6183/31250)⟩, ⟨areaIndex (2,4,5),true,(117667/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(58973/500000)⟩, ⟨areaIndex (1,3,8),true,(24797/250000)⟩, ⟨areaIndex (0,3,7),true,(52233/500000)⟩,
   ⟨areaIndex (0,2,5),true,(9053/62500)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,5),true,(158037/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 1, 29],⟨areaIndex (0,3,5),true,(84957/250000)⟩⟩, .regular ⟨.polynomial 13,[9, 50, 28],⟨areaIndex (0,3,9),true,(145233/500000)⟩⟩,
   .regular ⟨.polynomial 14,[49, 45, 2],⟨areaIndex (1,2,3),true,(304803/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 37, 5],⟨areaIndex (2,4,8),true,(332177/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[35, 32, 6],⟨areaIndex (3,4,7),true,(332177/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(304803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 40, 56, 62, 4, 43, 32],⟨areaIndex (3,7,9),true,(23417/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[27, 38, 11, 60, 68, 21],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[28, 39, 12, 61, 65, 20],⟨areaIndex (2,4,8),false,(1957/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[27, 2, 58, 17, 72, 6, 55],⟨areaIndex (1,2,7),true,(14753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[26, 10, 53, 0, 69, 65, 63],⟨areaIndex (0,7,8),true,(118391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[25, 42, 14, 18, 74, 34, 33],⟨areaIndex (0,2,8),false,(740389/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(740389/1000000)⟩, ⟨areaIndex (0,7,8),true,(118391/1000000)⟩, ⟨areaIndex (1,2,7),true,(14753/125000)⟩,
   ⟨areaIndex (2,4,8),false,(1957/3125)⟩, ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (3,7,9),true,(23417/200000)⟩,
   ⟨areaIndex (1,2,5),true,(304803/1000000)⟩, ⟨areaIndex (3,4,7),true,(332177/1000000)⟩, ⟨areaIndex (2,4,8),true,(332177/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(304803/1000000)⟩, ⟨areaIndex (0,3,9),true,(145233/500000)⟩, ⟨areaIndex (0,3,5),true,(84957/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[24, 7, 48, 12, 75, 74, 73],⟨areaIndex (0,1,7),true,(10323/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[25, 8, 49, 13, 7, 57, 54],⟨areaIndex (1,5,7),true,(237057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[26, 45, 10, 20, 77, 76, 75],⟨areaIndex (0,1,8),true,(125011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[27, 46, 11, 21, 24, 14, 67],⟨areaIndex (0,5,8),true,(194089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[28, 47, 12, 22, 32, 31],⟨areaIndex (1,2,8),false,(330093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[8, 19, 51, 53, 74, 72],⟨areaIndex (0,2,7),true,(94087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[9, 20, 52, 54, 55, 48, 44],⟨areaIndex (3,7,9),true,(120621/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 8, 53],⟨areaIndex (0,2,8),true,(152739/500000)⟩⟩,
   .regular ⟨.polynomial 0,[73, 4, 49],⟨areaIndex (0,3,5),true,(380089/1000000)⟩⟩, .regular ⟨.polynomial 19,[64, 61, 2],⟨areaIndex (1,3,9),true,(306621/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[79, 56, 2, 58, 13],⟨areaIndex (0,2,7),true,(98019/1000000)⟩⟩, .regular ⟨.polynomial 3,[85, 18, 77, 66, 37],⟨areaIndex (0,3,7),true,(114649/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(114649/1000000)⟩, ⟨areaIndex (0,2,7),true,(98019/1000000)⟩, ⟨areaIndex (1,3,9),true,(306621/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(380089/1000000)⟩, ⟨areaIndex (0,2,8),true,(152739/500000)⟩, ⟨areaIndex (3,7,9),true,(120621/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(94087/1000000)⟩, ⟨areaIndex (1,2,8),false,(330093/500000)⟩, ⟨areaIndex (0,5,8),true,(194089/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125011/1000000)⟩, ⟨areaIndex (1,5,7),true,(237057/1000000)⟩, ⟨areaIndex (0,1,7),true,(10323/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[84, 62, 3, 18, 37],⟨areaIndex (0,2,5),true,(36437/200000)⟩⟩, .regular ⟨.polynomial 9,[61, 32, 59, 70, 21, 68, 41],⟨areaIndex (4,7,8),true,(153303/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 22, 55, 83, 79, 31, 38],⟨areaIndex (0,5,8),true,(198161/1000000)⟩⟩, .regular ⟨.polynomial 11,[72, 61, 58, 17, 34, 63, 19],⟨areaIndex (2,3,7),true,(1982/15625)⟩⟩,
   .regular ⟨.polynomial 22,[5, 17, 62],⟨areaIndex (0,2,8),true,(30941/100000)⟩⟩, .regular ⟨.polynomial 12,[82, 2, 58],⟨areaIndex (0,3,5),true,(384161/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 79, 11],⟨areaIndex (0,3,9),true,(32827/100000)⟩⟩, .regular ⟨.polynomial 14,[21, 74, 3],⟨areaIndex (1,2,3),true,(21117/62500)⟩⟩,
   .regular ⟨.polynomial 23,[44, 4, 68],⟨areaIndex (3,4,7),false,(638917/1000000)⟩⟩, .regular ⟨.polynomial 15,[69, 67, 7],⟨areaIndex (2,4,8),true,(339303/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 62, 8],⟨areaIndex (3,4,7),true,(339303/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(21117/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(21117/62500)⟩, ⟨areaIndex (3,4,7),true,(339303/1000000)⟩, ⟨areaIndex (2,4,8),true,(339303/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(638917/1000000)⟩, ⟨areaIndex (1,2,3),true,(21117/62500)⟩, ⟨areaIndex (0,3,9),true,(32827/100000)⟩,
   ⟨areaIndex (0,3,5),true,(384161/1000000)⟩, ⟨areaIndex (0,2,8),true,(30941/100000)⟩, ⟨areaIndex (2,3,7),true,(1982/15625)⟩,
   ⟨areaIndex (0,5,8),true,(198161/1000000)⟩, ⟨areaIndex (4,7,8),true,(153303/1000000)⟩, ⟨areaIndex (0,2,5),true,(36437/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[24, 70, 25, 13, 5, 73, 62],⟨areaIndex (3,7,9),true,(15319/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[56, 66, 10, 90, 24, 80, 23],⟨areaIndex (1,7,8),true,(54651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[56, 1, 87, 14, 101, 6, 84],⟨areaIndex (1,2,7),true,(121931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[55, 11, 82, 0, 24, 10, 92],⟨areaIndex (0,7,8),true,(127851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[23, 74, 2, 1, 18, 77, 66],⟨areaIndex (3,7,9),true,(30773/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[53, 6, 77, 13, 104, 103, 102],⟨areaIndex (0,1,7),true,(103349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[54, 7, 78, 14, 6, 86, 83],⟨areaIndex (1,5,7),true,(125887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[55, 74, 9, 49, 106, 105, 104],⟨areaIndex (0,1,8),true,(125661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[56, 75, 10, 50, 19, 14, 96],⟨areaIndex (0,5,8),true,(217697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[57, 76, 11, 51, 61, 60],⟨areaIndex (1,2,8),false,(329753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[37, 20, 80, 82, 103, 17],⟨areaIndex (0,2,7),true,(98603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[14, 21, 75, 78, 86, 19],⟨areaIndex (2,3,8),true,(119481/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(119481/1000000)⟩, ⟨areaIndex (0,2,7),true,(98603/1000000)⟩, ⟨areaIndex (1,2,8),false,(329753/500000)⟩,
   ⟨areaIndex (0,5,8),true,(217697/1000000)⟩, ⟨areaIndex (0,1,8),true,(125661/1000000)⟩, ⟨areaIndex (1,5,7),true,(125887/500000)⟩,
   ⟨areaIndex (0,1,7),true,(103349/1000000)⟩, ⟨areaIndex (3,7,9),true,(30773/250000)⟩, ⟨areaIndex (0,7,8),true,(127851/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121931/1000000)⟩, ⟨areaIndex (1,7,8),true,(54651/500000)⟩, ⟨areaIndex (3,7,9),true,(15319/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[1, 8, 82],⟨areaIndex (0,2,8),true,(159727/500000)⟩⟩, .regular ⟨.polynomial 0,[102, 4, 78],⟨areaIndex (0,3,5),true,(403697/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[93, 90, 9],⟨areaIndex (1,3,9),true,(77273/250000)⟩⟩, .regular ⟨.polynomial 20,[108, 85, 2, 87, 42],⟨areaIndex (0,2,7),true,(20019/200000)⟩⟩,
   .regular ⟨.polynomial 3,[114, 17, 106, 95, 66],⟨areaIndex (0,3,7),true,(58007/500000)⟩⟩, .regular ⟨.polynomial 21,[113, 91, 3, 17, 66],⟨areaIndex (0,2,5),true,(101467/500000)⟩⟩,
   .regular ⟨.polynomial 9,[90, 61, 88, 99, 20, 97, 70],⟨areaIndex (4,7,8),true,(77129/500000)⟩⟩, .regular ⟨.polynomial 11,[100, 89, 86, 16, 62, 91, 47],⟨areaIndex (2,3,7),true,(127381/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 16, 90],⟨areaIndex (0,2,8),true,(160473/500000)⟩⟩, .regular ⟨.polynomial 14,[18, 100, 1],⟨areaIndex (1,2,3),true,(42789/125000)⟩⟩,
   .regular ⟨.polynomial 23,[70, 2, 94],⟨areaIndex (3,4,7),false,(39899/62500)⟩⟩, .regular ⟨.polynomial 15,[95, 93, 4],⟨areaIndex (2,4,8),true,(170129/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(170129/500000)⟩, ⟨areaIndex (3,4,7),false,(39899/62500)⟩, ⟨areaIndex (1,2,3),true,(42789/125000)⟩,
   ⟨areaIndex (0,2,8),true,(160473/500000)⟩, ⟨areaIndex (2,3,7),true,(127381/1000000)⟩, ⟨areaIndex (4,7,8),true,(77129/500000)⟩,
   ⟨areaIndex (0,2,5),true,(101467/500000)⟩, ⟨areaIndex (0,3,7),true,(58007/500000)⟩, ⟨areaIndex (0,2,7),true,(20019/200000)⟩,
   ⟨areaIndex (1,3,9),true,(77273/250000)⟩, ⟨areaIndex (0,3,5),true,(403697/1000000)⟩, ⟨areaIndex (0,2,8),true,(159727/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[91, 88, 5],⟨areaIndex (3,4,7),true,(170129/500000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(42789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[81, 91, 17, 115, 20, 105, 19],⟨areaIndex (1,7,8),true,(11087/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[81, 22, 112, 10, 126, 5, 109],⟨areaIndex (1,2,7),true,(15307/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[80, 8, 107, 0, 20, 7, 117],⟨areaIndex (0,7,8),true,(6477/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[19, 99, 2, 1, 14, 102, 91],⟨areaIndex (3,7,9),true,(7717/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[78, 5, 102, 10, 129, 128, 127],⟨areaIndex (0,1,7),true,(103357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[79, 6, 103, 11, 5, 111, 108],⟨areaIndex (1,5,7),true,(7931/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[80, 99, 8, 20, 131, 130, 129],⟨areaIndex (0,1,8),true,(12577/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[81, 100, 9, 21, 15, 19, 121],⟨areaIndex (0,5,8),true,(228009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[61, 15, 104, 106, 127, 13],⟨areaIndex (0,2,7),true,(25079/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[12, 16, 99, 102, 110, 15],⟨areaIndex (2,3,8),true,(119659/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(119659/1000000)⟩, ⟨areaIndex (0,2,7),true,(25079/250000)⟩, ⟨areaIndex (0,5,8),true,(228009/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12577/100000)⟩, ⟨areaIndex (1,5,7),true,(7931/31250)⟩, ⟨areaIndex (0,1,7),true,(103357/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(7717/62500)⟩, ⟨areaIndex (0,7,8),true,(6477/50000)⟩, ⟨areaIndex (1,2,7),true,(15307/125000)⟩,
   ⟨areaIndex (1,7,8),true,(11087/100000)⟩, ⟨areaIndex (1,2,5),true,(42789/125000)⟩, ⟨areaIndex (3,4,7),true,(170129/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[1, 7, 106],⟨areaIndex (0,2,8),true,(40357/125000)⟩⟩, .regular ⟨.polynomial 0,[126, 3, 102],⟨areaIndex (0,3,5),true,(414009/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[131, 108, 1, 110, 65],⟨areaIndex (0,2,7),true,(503/5000)⟩⟩, .regular ⟨.polynomial 3,[137, 14, 129, 118, 89],⟨areaIndex (0,3,7),true,(116197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[136, 114, 2, 14, 89],⟨areaIndex (0,2,5),true,(208309/1000000)⟩⟩, .regular ⟨.polynomial 9,[113, 84, 111, 122, 17, 120, 93],⟨areaIndex (4,7,8),true,(77193/500000)⟩⟩,
   .regular ⟨.polynomial 11,[123, 112, 109, 14, 85, 114, 70],⟨areaIndex (2,3,7),true,(31863/250000)⟩⟩, .regular ⟨.polynomial 22,[4, 14, 113],⟨areaIndex (0,2,8),true,(16157/50000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 123, 1],⟨areaIndex (1,2,3),true,(85727/250000)⟩⟩, .regular ⟨.polynomial 23,[93, 2, 117],⟨areaIndex (3,4,7),false,(638313/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[118, 116, 4],⟨areaIndex (2,4,8),true,(170193/500000)⟩⟩, .regular ⟨.polynomial 16,[114, 111, 5],⟨areaIndex (3,4,7),true,(170193/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(170193/500000)⟩, ⟨areaIndex (2,4,8),true,(170193/500000)⟩, ⟨areaIndex (3,4,7),false,(638313/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(85727/250000)⟩, ⟨areaIndex (0,2,8),true,(16157/50000)⟩, ⟨areaIndex (2,3,7),true,(31863/250000)⟩,
   ⟨areaIndex (4,7,8),true,(77193/500000)⟩, ⟨areaIndex (0,2,5),true,(208309/1000000)⟩, ⟨areaIndex (0,3,7),true,(116197/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(503/5000)⟩, ⟨areaIndex (0,3,5),true,(414009/1000000)⟩, ⟨areaIndex (0,2,8),true,(40357/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 17,[3],⟨areaIndex (1,2,5),true,(85727/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[104, 114, 15, 138, 18, 128, 17],⟨areaIndex (1,7,8),true,(27771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[104, 20, 135, 10, 149, 5, 132],⟨areaIndex (1,2,7),true,(61263/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[103, 8, 130, 0, 18, 7, 140],⟨areaIndex (0,7,8),true,(64929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[100, 4, 124, 9, 151, 150, 149],⟨areaIndex (0,1,7),true,(51679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[101, 5, 125, 10, 4, 133, 130],⟨areaIndex (1,5,7),true,(254063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[102, 121, 7, 18, 153, 152, 151],⟨areaIndex (0,1,8),true,(25157/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[103, 122, 8, 19, 14, 17, 143],⟨areaIndex (0,5,8),true,(58181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[83, 14, 126, 128, 149, 12],⟨areaIndex (0,2,7),true,(50321/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[11, 15, 121, 124, 132, 14],⟨areaIndex (2,3,8),true,(59841/500000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 6, 128],⟨areaIndex (0,2,8),true,(647/2000)⟩⟩, .regular ⟨.polynomial 0,[148, 3, 124],⟨areaIndex (0,3,5),true,(104681/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(104681/250000)⟩, ⟨areaIndex (0,2,8),true,(647/2000)⟩, ⟨areaIndex (2,3,8),true,(59841/500000)⟩,
   ⟨areaIndex (0,2,7),true,(50321/500000)⟩, ⟨areaIndex (0,5,8),true,(58181/250000)⟩, ⟨areaIndex (0,1,8),true,(25157/200000)⟩,
   ⟨areaIndex (1,5,7),true,(254063/1000000)⟩, ⟨areaIndex (0,1,7),true,(51679/500000)⟩, ⟨areaIndex (0,7,8),true,(64929/500000)⟩,
   ⟨areaIndex (1,2,7),true,(61263/500000)⟩, ⟨areaIndex (1,7,8),true,(27771/250000)⟩, ⟨areaIndex (1,2,5),true,(85727/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 24,[9, 10, 130],⟨areaIndex (1,2,8),true,(32661/100000)⟩⟩, .regular ⟨.polynomial 20,[154, 131, 2, 133, 88],⟨areaIndex (0,2,7),true,(12587/125000)⟩⟩,
   .regular ⟨.polynomial 21,[158, 136, 2, 13, 111],⟨areaIndex (0,2,5),true,(210191/1000000)⟩⟩, .regular ⟨.polynomial 9,[135, 106, 133, 144, 16, 142, 115],⟨areaIndex (4,7,8),true,(154403/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[145, 134, 131, 13, 107, 136, 92],⟨areaIndex (2,3,7),true,(63731/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 13, 135],⟨areaIndex (0,2,8),true,(161777/500000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 145, 1],⟨areaIndex (1,2,3),true,(85747/250000)⟩⟩, .regular ⟨.polynomial 23,[115, 2, 139],⟨areaIndex (3,4,7),false,(638303/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[140, 138, 4],⟨areaIndex (2,4,8),true,(340403/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(85747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[125, 135, 14, 159, 17, 149, 16],⟨areaIndex (1,7,8),true,(111113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[124, 132, 156, 19, 170, 10, 153],⟨areaIndex (1,2,7),true,(122559/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(122559/1000000)⟩, ⟨areaIndex (1,7,8),true,(111113/1000000)⟩, ⟨areaIndex (1,2,5),true,(85747/250000)⟩,
   ⟨areaIndex (2,4,8),true,(340403/1000000)⟩, ⟨areaIndex (3,4,7),false,(638303/1000000)⟩, ⟨areaIndex (1,2,3),true,(85747/250000)⟩,
   ⟨areaIndex (0,2,8),true,(161777/500000)⟩, ⟨areaIndex (2,3,7),true,(63731/500000)⟩, ⟨areaIndex (4,7,8),true,(154403/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(210191/1000000)⟩, ⟨areaIndex (0,2,7),true,(12587/125000)⟩, ⟨areaIndex (1,2,8),true,(32661/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[124, 7, 151, 0, 17, 6, 161],⟨areaIndex (0,7,8),true,(32479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[121, 140, 4, 15, 10, 13, 161],⟨areaIndex (0,5,8),true,(234803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 10, 138, 141, 149, 9],⟨areaIndex (2,3,8),true,(59843/500000)⟩⟩, .regular ⟨.polynomial 0,[164, 1, 140],⟨areaIndex (0,3,5),true,(420803/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 5, 146],⟨areaIndex (1,2,8),true,(20417/62500)⟩⟩, .regular ⟨.polynomial 21,[173, 151, 1, 7, 126],⟨areaIndex (0,2,5),true,(42189/200000)⟩⟩,
   .regular ⟨.polynomial 9,[150, 121, 148, 159, 9, 157, 130],⟨areaIndex (4,7,8),true,(30881/200000)⟩⟩, .regular ⟨.polynomial 11,[160, 149, 146, 7, 122, 151, 107],⟨areaIndex (2,3,7),true,(63733/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 159, 0],⟨areaIndex (1,2,3),true,(13721/40000)⟩⟩, .regular ⟨.polynomial 23,[129, 1, 153],⟨areaIndex (3,4,7),false,(638299/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[154, 152, 3],⟨areaIndex (2,4,8),true,(68081/200000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(13721/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(13721/40000)⟩, ⟨areaIndex (2,4,8),true,(68081/200000)⟩, ⟨areaIndex (3,4,7),false,(638299/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(13721/40000)⟩, ⟨areaIndex (2,3,7),true,(63733/500000)⟩, ⟨areaIndex (4,7,8),true,(30881/200000)⟩,
   ⟨areaIndex (0,2,5),true,(42189/200000)⟩, ⟨areaIndex (1,2,8),true,(20417/62500)⟩, ⟨areaIndex (0,3,5),true,(420803/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(59843/500000)⟩, ⟨areaIndex (0,5,8),true,(234803/1000000)⟩, ⟨areaIndex (0,7,8),true,(32479/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[137, 145, 169, 11, 183, 7, 166],⟨areaIndex (1,2,7),true,(122567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[133, 152, 2, 10, 7, 9, 173],⟨areaIndex (0,5,8),true,(23571/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 7, 150, 153, 161, 6],⟨areaIndex (2,3,8),true,(119687/1000000)⟩⟩, .regular ⟨.polynomial 0,[176, 1, 152],⟨areaIndex (0,3,5),true,(42171/100000)⟩⟩,
   .regular ⟨.polynomial 21,[184, 162, 0, 4, 137],⟨areaIndex (0,2,5),true,(8451/40000)⟩⟩, .regular ⟨.polynomial 9,[161, 132, 159, 170, 6, 168, 141],⟨areaIndex (4,7,8),true,(77203/500000)⟩⟩,
   .regular ⟨.polynomial 11,[171, 160, 157, 5, 133, 162, 118],⟨areaIndex (2,3,7),true,(31867/250000)⟩⟩, .regular ⟨.polynomial 14,[6, 170, 0],⟨areaIndex (1,2,3),true,(68607/200000)⟩⟩,
   .regular ⟨.polynomial 15,[164, 162, 2],⟨areaIndex (2,4,8),true,(170203/500000)⟩⟩, .regular ⟨.polynomial 16,[160, 157, 3],⟨areaIndex (3,4,7),true,(170203/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (1,2,5),true,(68607/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[143, 1, 167, 4, 0, 175, 172],⟨areaIndex (1,5,7),true,(254119/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(254119/1000000)⟩, ⟨areaIndex (1,2,5),true,(68607/200000)⟩, ⟨areaIndex (3,4,7),true,(170203/500000)⟩,
   ⟨areaIndex (2,4,8),true,(170203/500000)⟩, ⟨areaIndex (1,2,3),true,(68607/200000)⟩, ⟨areaIndex (2,3,7),true,(31867/250000)⟩,
   ⟨areaIndex (4,7,8),true,(77203/500000)⟩, ⟨areaIndex (0,2,5),true,(8451/40000)⟩, ⟨areaIndex (0,3,5),true,(42171/100000)⟩,
   ⟨areaIndex (2,3,8),true,(119687/1000000)⟩, ⟨areaIndex (0,5,8),true,(23571/100000)⟩, ⟨areaIndex (1,2,7),true,(122567/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[144, 163, 3, 9, 7, 8, 184],⟨areaIndex (0,5,8),true,(118053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[152, 162, 0, 186, 44, 176, 1],⟨areaIndex (1,7,8),true,(111119/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(111119/1000000)⟩, ⟨areaIndex (0,5,8),true,(118053/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(111119/1000000)⟩, ⟨areaIndex (2,3,7),true,(31867/250000)⟩, ⟨areaIndex (2,4,8),true,(170203/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(170203/500000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplStage0
