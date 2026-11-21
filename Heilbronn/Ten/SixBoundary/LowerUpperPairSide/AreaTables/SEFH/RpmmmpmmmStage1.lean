module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rpmmmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121183/1000000),(73251/250000)), ((3307/31250),(194501/500000)), ((128029/250000),(436507/500000)), ((16641/40000),(852743/1000000)), ((3307/31250),(587041/1000000)), ((256533/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((443649/1000000),(907/1000)), ((344939/1000000),(411571/500000)), ((24853/125000),(312057/500000)), ((8523/15625),(907/1000)), ((71/100),(1)), ((121199/1000000),(510433/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(77424853/100000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(543901045681/1000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(208586664739/250000000000)⟩, ⟨areaIndex (1,4,9),false,(27943/31250)⟩, ⟨areaIndex (1,3,4),false,(27943/31250)⟩,
   ⟨areaIndex (1,2,4),false,(76719/100000)⟩, ⟨areaIndex (1,2,3),false,(65421590217/100000000000)⟩, ⟨areaIndex (0,3,4),false,(6621997189/7812500000)⟩,
   ⟨areaIndex (0,2,4),false,(838358933941/1000000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(214173924213/500000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(105919906633/500000000000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(237658428459/500000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(7812201/50000000)⟩, ⟨areaIndex (0,5,7),true,(48815143119/500000000000)⟩,
   ⟨areaIndex (0,4,9),true,(374327422411/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(24566926177/62500000000)⟩, ⟨areaIndex (0,2,3),true,(34022038209/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(3307/31250)⟩, ⟨areaIndex (0,1,3),true,(1190502811/7812500000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (77424853/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (543901045681/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (208586664739/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (27943/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (27943/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (76719/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (65421590217/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (6621997189/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (838358933941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (214173924213/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (105919906633/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (237658428459/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (7812201/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (48815143119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (374327422411/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (24566926177/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (34022038209/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (3307/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1190502811/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 4 5 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 4 3 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 3 5 0 2 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 0 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 1 2 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 1 4 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 1 4 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 9 0 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (1,2,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (4,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((878801/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((878801/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,4,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,4,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,4,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,8,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 4 3 5 8 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 9 1 2 3 4

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,2,4) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 4 2 3 5 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 5 2 4 7 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 5 0 7 8 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 5 8 0 2 3 4

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 5 8 0 3 4 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 46, 24],⟨areaIndex (0,3,8),false,(41351/62500)⟩⟩, .regular ⟨.polynomial 1,[50, 45, 23],⟨areaIndex (0,3,5),true,(28363/100000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 25, 52, 32, 5],⟨areaIndex (0,3,9),true,(16837/100000)⟩⟩, .regular ⟨.polynomial 3,[53, 22, 52, 27, 2],⟨areaIndex (3,4,7),true,(3457/31250)⟩⟩,
   .regular ⟨.polynomial 4,[44, 32, 41, 38, 10],⟨areaIndex (3,4,8),true,(29487/250000)⟩⟩, .regular ⟨.polynomial 5,[38, 20, 34, 26, 7],⟨areaIndex (2,5,8),true,(120947/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[22, 3, 18, 4, 20, 55, 14],⟨areaIndex (5,7,9),true,(117151/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 52, 24, 55, 27, 53, 15],⟨areaIndex (5,8,9),true,(51147/500000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 29, 36, 6, 54, 41, 10],⟨areaIndex (0,2,8),true,(47237/250000)⟩⟩, .regular ⟨.polynomial 9,[56, 30, 22, 7, 55, 31, 11],⟨areaIndex (0,7,8),true,(14013/125000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 31, 38, 49, 47, 43, 12],⟨areaIndex (1,2,8),true,(10111/50000)⟩⟩, .regular ⟨.polynomial 11,[49, 32, 24, 50, 48, 33, 13],⟨areaIndex (1,7,8),true,(1811/12500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(1811/12500)⟩, ⟨areaIndex (1,2,8),true,(10111/50000)⟩, ⟨areaIndex (0,7,8),true,(14013/125000)⟩,
   ⟨areaIndex (0,2,8),true,(47237/250000)⟩, ⟨areaIndex (5,8,9),true,(51147/500000)⟩, ⟨areaIndex (5,7,9),true,(117151/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(120947/1000000)⟩, ⟨areaIndex (3,4,8),true,(29487/250000)⟩, ⟨areaIndex (3,4,7),true,(3457/31250)⟩,
   ⟨areaIndex (0,3,9),true,(16837/100000)⟩, ⟨areaIndex (0,3,5),true,(28363/100000)⟩, ⟨areaIndex (0,3,8),false,(41351/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 32, 23, 51, 48, 33, 14],⟨areaIndex (1,8,9),true,(176683/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 25, 40, 9, 43, 29, 13],⟨areaIndex (2,4,7),true,(98251/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 26, 36, 59, 63, 28, 15],⟨areaIndex (0,5,7),true,(125557/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 27, 65, 41, 66, 33, 18],⟨areaIndex (0,7,9),true,(151507/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 1, 38],⟨areaIndex (0,3,5),true,(311557/1000000)⟩⟩, .regular ⟨.polynomial 17,[63, 7, 30],⟨areaIndex (0,4,7),true,(37263/125000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 55, 46],⟨areaIndex (1,2,4),true,(19411/50000)⟩⟩, .regular ⟨.polynomial 19,[56, 7, 32],⟨areaIndex (1,4,7),true,(1034/3125)⟩⟩,
   .regular ⟨.polynomial 20,[57, 7, 31],⟨areaIndex (1,4,9),true,(362683/1000000)⟩⟩, .regular ⟨.polynomial 21,[53, 7, 17],⟨areaIndex (2,3,4),true,(483/1600)⟩⟩,
   .regular ⟨.polynomial 22,[50, 16, 37],⟨areaIndex (2,4,5),true,(306947/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 44, 38],⟨areaIndex (3,4,5),true,(75987/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(75987/250000)⟩, ⟨areaIndex (2,4,5),true,(306947/1000000)⟩, ⟨areaIndex (2,3,4),true,(483/1600)⟩,
   ⟨areaIndex (1,4,9),true,(362683/1000000)⟩, ⟨areaIndex (1,4,7),true,(1034/3125)⟩, ⟨areaIndex (1,2,4),true,(19411/50000)⟩,
   ⟨areaIndex (0,4,7),true,(37263/125000)⟩, ⟨areaIndex (0,3,5),true,(311557/1000000)⟩, ⟨areaIndex (0,7,9),true,(151507/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(125557/1000000)⟩, ⟨areaIndex (2,4,7),true,(98251/1000000)⟩, ⟨areaIndex (1,8,9),true,(176683/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[20, 42, 36],⟨areaIndex (3,4,9),true,(18539/62500)⟩⟩, .regular ⟨.polynomial 25,[47, 43, 18],⟨areaIndex (3,5,9),true,(303151/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[41, 37, 18],⟨areaIndex (4,5,9),true,(144147/500000)⟩⟩, .regular ⟨.polynomial 27,[77],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[68],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (3,4,9),false,(590507/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (4,5,9),false,(582177/1000000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (3,5,9),false,(574853/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [29, 4] ⟨areaIndex (1,3,9),true,(118007/1000000)⟩, .regular ⟨.polynomial 32,[10],⟨areaIndex (2,3,4),false,(693053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[43, 62, 80, 25, 86, 42],⟨areaIndex (0,3,8),false,(62937/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[44, 63, 81, 26, 19, 61, 47],⟨areaIndex (7,8,9),true,(9949/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(9949/100000)⟩, ⟨areaIndex (0,3,8),false,(62937/100000)⟩, ⟨areaIndex (2,3,4),false,(693053/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(118007/1000000)⟩, ⟨areaIndex (3,5,9),false,(574853/1000000)⟩, ⟨areaIndex (4,5,9),false,(582177/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(590507/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(144147/500000)⟩, ⟨areaIndex (3,5,9),true,(303151/1000000)⟩, ⟨areaIndex (3,4,9),true,(18539/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[44, 32, 18, 85, 92, 76],⟨areaIndex (1,3,7),true,(96033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[45, 33, 19, 86, 90, 4, 16],⟨areaIndex (1,7,9),true,(16423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[3, 57, 28, 87, 88, 33],⟨areaIndex (3,4,7),true,(59989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,3, true⟩,[45, 67, 76, 28, 95, 91, 47],⟨areaIndex (0,3,8),false,(147663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[46, 68, 77, 29, 80, 18],⟨areaIndex (3,4,8),true,(120721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[46, 2, 21, 4, 95, 24, 89],⟨areaIndex (0,5,7),true,(86937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[44, 57, 63, 1, 39, 87, 85],⟨areaIndex (0,8,9),true,(97803/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[45, 58, 64, 2, 76, 20],⟨areaIndex (2,5,8),true,(5029/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 56, 62, 5, 75, 72, 69],⟨areaIndex (2,7,8),true,(122293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[13, 38, 63, 67, 47, 14],⟨areaIndex (4,5,7),false,(7503/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[0, 56, 59, 61, 25, 81, 8],⟨areaIndex (1,8,9),true,(95881/500000)⟩⟩, .regular ⟨.polynomial 1,[96, 5, 69],⟨areaIndex (0,3,5),true,(179937/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(179937/500000)⟩, ⟨areaIndex (1,8,9),true,(95881/500000)⟩, ⟨areaIndex (4,5,7),false,(7503/15625)⟩,
   ⟨areaIndex (2,7,8),true,(122293/1000000)⟩, ⟨areaIndex (2,5,8),true,(5029/40000)⟩, ⟨areaIndex (0,8,9),true,(97803/500000)⟩,
   ⟨areaIndex (0,5,7),true,(86937/500000)⟩, ⟨areaIndex (3,4,8),true,(120721/1000000)⟩, ⟨areaIndex (0,3,8),false,(147663/250000)⟩,
   ⟨areaIndex (3,4,7),true,(59989/500000)⟩, ⟨areaIndex (1,7,9),true,(16423/125000)⟩, ⟨areaIndex (1,3,7),true,(96033/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[94, 5, 59],⟨areaIndex (0,4,9),true,(190803/500000)⟩⟩, .regular ⟨.polynomial 34,[86, 2, 60],⟨areaIndex (1,4,9),true,(188881/500000)⟩⟩,
   .regular ⟨.polynomial 35,[82, 36, 11],⟨areaIndex (2,3,4),true,(311229/1000000)⟩⟩, .regular ⟨.polynomial 36,[83, 6, 70],⟨areaIndex (2,3,8),true,(308293/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[80, 8, 67],⟨areaIndex (2,4,5),true,(12469/40000)⟩⟩, .regular ⟨.polynomial 38,[12, 74, 68],⟨areaIndex (3,4,5),true,(306721/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 72, 66],⟨areaIndex (3,4,9),true,(152989/500000)⟩⟩, .regular ⟨.polynomial 40,[74, 73, 19],⟨areaIndex (3,8,9),true,(28549/100000)⟩⟩,
   .regular ⟨.polynomial 41,[113, 8, 110, 108, 28],⟨areaIndex (0,2,5),true,(192093/1000000)⟩⟩, .regular ⟨.polynomial 42,[111, 54, 110, 9, 29],⟨areaIndex (0,5,9),true,(5017/31250)⟩⟩,
   .regular ⟨.polynomial 43,[39, 25, 99, 98, 62],⟨areaIndex (1,2,3),true,(61707/500000)⟩⟩, .regular ⟨.polynomial 44,[40, 89, 100, 8, 66],⟨areaIndex (2,4,9),true,(9943/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(9943/100000)⟩, ⟨areaIndex (1,2,3),true,(61707/500000)⟩, ⟨areaIndex (0,5,9),true,(5017/31250)⟩,
   ⟨areaIndex (0,2,5),true,(192093/1000000)⟩, ⟨areaIndex (3,8,9),true,(28549/100000)⟩, ⟨areaIndex (3,4,9),true,(152989/500000)⟩,
   ⟨areaIndex (3,4,5),true,(306721/1000000)⟩, ⟨areaIndex (2,4,5),true,(12469/40000)⟩, ⟨areaIndex (2,3,8),true,(308293/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(311229/1000000)⟩, ⟨areaIndex (1,4,9),true,(188881/500000)⟩, ⟨areaIndex (0,4,9),true,(190803/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 45,[116, 21, 109, 100, 68],⟨areaIndex (1,3,7),true,(19543/200000)⟩⟩, .regular ⟨.polynomial 2,[113, 6, 111, 91, 27],⟨areaIndex (0,3,9),true,(21329/100000)⟩⟩,
   .regular ⟨.polynomial 3,[112, 81, 111, 21, 22],⟨areaIndex (3,4,7),true,(3207/25000)⟩⟩, .regular ⟨.polynomial 46,[118, 9, 111, 103, 71],⟨areaIndex (1,4,5),true,(114439/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[104, 92, 101, 13, 70],⟨areaIndex (3,4,8),true,(24371/200000)⟩⟩, .regular ⟨.polynomial 5,[98, 80, 12, 86, 67],⟨areaIndex (2,5,8),true,(63271/500000)⟩⟩,
   .regular ⟨.polynomial 6,[82, 4, 78, 18, 39, 115, 74],⟨areaIndex (5,7,9),true,(70661/500000)⟩⟩, .regular ⟨.polynomial 47,[88, 17, 11, 3, 41, 104, 72],⟨areaIndex (5,8,9),true,(107357/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[119, 89, 96, 20, 114, 101, 70],⟨areaIndex (0,2,8),true,(40397/200000)⟩⟩, .regular ⟨.polynomial 9,[51, 90, 82, 21, 115, 91, 71],⟨areaIndex (0,7,8),true,(128407/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 91, 98, 109, 107, 103, 72],⟨areaIndex (1,2,8),true,(44179/200000)⟩⟩, .regular ⟨.polynomial 11,[51, 92, 84, 110, 108, 93, 73],⟨areaIndex (1,7,8),true,(123/800)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123/800)⟩, ⟨areaIndex (1,2,8),true,(44179/200000)⟩, ⟨areaIndex (0,7,8),true,(128407/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(40397/200000)⟩, ⟨areaIndex (5,8,9),true,(107357/1000000)⟩, ⟨areaIndex (5,7,9),true,(70661/500000)⟩,
   ⟨areaIndex (2,5,8),true,(63271/500000)⟩, ⟨areaIndex (3,4,8),true,(24371/200000)⟩, ⟨areaIndex (1,4,5),true,(114439/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3207/25000)⟩, ⟨areaIndex (0,3,9),true,(21329/100000)⟩, ⟨areaIndex (1,3,7),true,(19543/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[109, 46, 83, 111, 22, 93, 74],⟨areaIndex (1,8,9),true,(1977/10000)⟩⟩, .regular ⟨.polynomial 13,[106, 85, 100, 10, 103, 89, 41],⟨areaIndex (2,4,7),true,(33797/250000)⟩⟩,
   .regular ⟨.polynomial 15,[126, 86, 124, 100, 125, 92, 40],⟨areaIndex (0,7,9),true,(36479/200000)⟩⟩, .regular ⟨.polynomial 48,[16, 87, 115, 101, 56, 93, 41],⟨areaIndex (1,7,9),true,(80891/500000)⟩⟩,
   .regular ⟨.polynomial 17,[122, 6, 89],⟨areaIndex (0,4,7),true,(314407/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 114, 105],⟨areaIndex (1,2,4),true,(81379/200000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 6, 97],⟨areaIndex (1,3,8),true,(68893/200000)⟩⟩, .regular ⟨.polynomial 19,[116, 7, 92],⟨areaIndex (1,4,7),true,(1359/4000)⟩⟩,
   .regular ⟨.polynomial 20,[117, 7, 91],⟨areaIndex (1,4,9),true,(3837/10000)⟩⟩, .regular ⟨.polynomial 21,[113, 7, 18],⟨areaIndex (2,3,4),true,(89117/250000)⟩⟩,
   .regular ⟨.polynomial 22,[110, 16, 97],⟨areaIndex (2,4,5),true,(156271/500000)⟩⟩, .regular ⟨.polynomial 23,[18, 104, 98],⟨areaIndex (3,4,5),true,(61571/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(61571/200000)⟩, ⟨areaIndex (2,4,5),true,(156271/500000)⟩, ⟨areaIndex (2,3,4),true,(89117/250000)⟩,
   ⟨areaIndex (1,4,9),true,(3837/10000)⟩, ⟨areaIndex (1,4,7),true,(1359/4000)⟩, ⟨areaIndex (1,3,8),true,(68893/200000)⟩,
   ⟨areaIndex (1,2,4),true,(81379/200000)⟩, ⟨areaIndex (0,4,7),true,(314407/1000000)⟩, ⟨areaIndex (1,7,9),true,(80891/500000)⟩,
   ⟨areaIndex (0,7,9),true,(36479/200000)⟩, ⟨areaIndex (2,4,7),true,(33797/250000)⟩, ⟨areaIndex (1,8,9),true,(1977/10000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[21, 102, 96],⟨areaIndex (3,4,9),true,(7857/25000)⟩⟩, .regular ⟨.polynomial 25,[107, 103, 18],⟨areaIndex (3,5,9),true,(163661/500000)⟩⟩,
   .regular ⟨.polynomial 26,[101, 97, 18],⟨areaIndex (4,5,9),true,(293357/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (3,4,9),false,(146361/250000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (4,5,9),false,(564521/1000000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (3,5,9),false,(285473/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7],⟨areaIndex (2,3,4),false,(343729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[100, 119, 137, 22, 16, 117, 103],⟨areaIndex (7,8,9),true,(25729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[100, 29, 15, 141, 148, 132],⟨areaIndex (1,3,7),true,(99207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[53, 112, 23, 142, 143, 28],⟨areaIndex (3,4,7),true,(64229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[100, 122, 131, 23, 134, 12],⟨areaIndex (3,4,8),true,(127339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[100, 1, 15, 2, 149, 47, 143],⟨areaIndex (0,5,7),true,(194401/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(194401/1000000)⟩, ⟨areaIndex (3,4,8),true,(127339/1000000)⟩, ⟨areaIndex (3,4,7),true,(64229/500000)⟩,
   ⟨areaIndex (1,3,7),true,(99207/1000000)⟩, ⟨areaIndex (7,8,9),true,(25729/250000)⟩, ⟨areaIndex (2,3,4),false,(343729/500000)⟩,
   ⟨areaIndex (3,5,9),false,(285473/500000)⟩, ⟨areaIndex (4,5,9),false,(564521/1000000)⟩, ⟨areaIndex (3,4,9),false,(146361/250000)⟩,
   ⟨areaIndex (4,5,9),true,(293357/1000000)⟩, ⟨areaIndex (3,5,9),true,(163661/500000)⟩, ⟨areaIndex (3,4,9),true,(7857/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[101, 2, 16, 3, 137, 126, 36],⟨areaIndex (2,7,9),true,(93713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[102, 2, 134, 18, 138, 127, 37],⟨areaIndex (2,8,9),true,(95477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[100, 113, 119, 3, 150, 149, 41],⟨areaIndex (0,2,8),true,(4803/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[11, 111, 117, 5, 47, 127, 1],⟨areaIndex (2,7,8),true,(127743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[10, 33, 118, 122, 102, 11],⟨areaIndex (4,5,7),false,(58433/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 111, 114, 116, 52, 43, 26],⟨areaIndex (0,8,9),true,(20887/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[1, 112, 115, 117, 21, 137, 26],⟨areaIndex (1,8,9),true,(21589/100000)⟩⟩, .regular ⟨.polynomial 50,[4, 149, 131],⟨areaIndex (0,2,4),true,(8523/20000)⟩⟩,
   .regular ⟨.polynomial 1,[153, 8, 126],⟨areaIndex (0,3,5),true,(380401/1000000)⟩⟩, .regular ⟨.polynomial 33,[151, 3, 116],⟨areaIndex (0,4,9),true,(39487/100000)⟩⟩,
   .regular ⟨.polynomial 34,[143, 3, 117],⟨areaIndex (1,4,9),true,(40189/100000)⟩⟩, .regular ⟨.polynomial 35,[139, 33, 13],⟨areaIndex (2,3,4),true,(178323/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(178323/500000)⟩, ⟨areaIndex (1,4,9),true,(40189/100000)⟩, ⟨areaIndex (0,4,9),true,(39487/100000)⟩,
   ⟨areaIndex (0,3,5),true,(380401/1000000)⟩, ⟨areaIndex (0,2,4),true,(8523/20000)⟩, ⟨areaIndex (1,8,9),true,(21589/100000)⟩,
   ⟨areaIndex (0,8,9),true,(20887/100000)⟩, ⟨areaIndex (4,5,7),false,(58433/125000)⟩, ⟨areaIndex (2,7,8),true,(127743/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(4803/20000)⟩, ⟨areaIndex (2,8,9),true,(95477/1000000)⟩, ⟨areaIndex (2,7,9),true,(93713/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[140, 8, 127],⟨areaIndex (2,3,8),true,(313743/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 130, 124],⟨areaIndex (3,4,5),true,(313339/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 128, 122],⟨areaIndex (3,4,9),true,(157229/500000)⟩⟩, .regular ⟨.polynomial 40,[130, 129, 19],⟨areaIndex (3,8,9),true,(72229/250000)⟩⟩,
   .regular ⟨.polynomial 41,[169, 7, 166, 164, 84],⟨areaIndex (0,2,5),true,(49583/250000)⟩⟩, .regular ⟨.polynomial 42,[167, 51, 166, 8, 85],⟨areaIndex (0,5,9),true,(36087/200000)⟩⟩,
   .regular ⟨.polynomial 44,[36, 144, 155, 6, 121],⟨areaIndex (2,4,9),true,(108541/1000000)⟩⟩, .regular ⟨.polynomial 45,[171, 21, 164, 155, 123],⟨areaIndex (1,3,7),true,(99239/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[168, 5, 166, 146, 25],⟨areaIndex (0,3,9),true,(13649/62500)⟩⟩, .regular ⟨.polynomial 3,[167, 136, 166, 22, 77],⟨areaIndex (3,4,7),true,(64661/500000)⟩⟩,
   .regular ⟨.polynomial 46,[173, 8, 166, 158, 126],⟨areaIndex (1,4,5),true,(23053/200000)⟩⟩, .regular ⟨.polynomial 4,[159, 147, 156, 11, 125],⟨areaIndex (3,4,8),true,(398/3125)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(398/3125)⟩, ⟨areaIndex (1,4,5),true,(23053/200000)⟩, ⟨areaIndex (3,4,7),true,(64661/500000)⟩,
   ⟨areaIndex (0,3,9),true,(13649/62500)⟩, ⟨areaIndex (1,3,7),true,(99239/1000000)⟩, ⟨areaIndex (2,4,9),true,(108541/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(36087/200000)⟩, ⟨areaIndex (0,2,5),true,(49583/250000)⟩, ⟨areaIndex (3,8,9),true,(72229/250000)⟩,
   ⟨areaIndex (3,4,9),true,(157229/500000)⟩, ⟨areaIndex (3,4,5),true,(313339/1000000)⟩, ⟨areaIndex (2,3,8),true,(313743/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[136, 3, 132, 15, 33, 169, 128],⟨areaIndex (5,7,9),true,(145807/1000000)⟩⟩, .regular ⟨.polynomial 51,[154, 167, 142, 17, 12, 169, 129],⟨areaIndex (2,5,8),true,(64089/500000)⟩⟩,
   .regular ⟨.polynomial 47,[143, 15, 10, 3, 36, 159, 127],⟨areaIndex (5,8,9),true,(22617/200000)⟩⟩, .regular ⟨.polynomial 9,[46, 144, 136, 18, 169, 145, 125],⟨areaIndex (0,7,8),true,(8419/62500)⟩⟩,
   .regular ⟨.polynomial 10,[46, 145, 152, 163, 161, 157, 126],⟨areaIndex (1,2,8),true,(28011/125000)⟩⟩, .regular ⟨.polynomial 11,[45, 146, 138, 164, 162, 147, 127],⟨areaIndex (1,7,8),true,(155267/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[138, 159, 29, 16, 11, 148, 36],⟨areaIndex (2,4,7),true,(69441/500000)⟩⟩, .regular ⟨.polynomial 15,[179, 139, 177, 30, 23, 145, 36],⟨areaIndex (0,7,9),true,(7563/40000)⟩⟩,
   .regular ⟨.polynomial 17,[174, 4, 141],⟨areaIndex (0,4,7),true,(5011/15625)⟩⟩, .regular ⟨.polynomial 18,[4, 166, 157],⟨areaIndex (1,2,4),true,(51261/125000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 4, 149],⟨areaIndex (1,3,8),true,(173753/500000)⟩⟩, .regular ⟨.polynomial 19,[168, 5, 144],⟨areaIndex (1,4,7),true,(341267/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(341267/1000000)⟩, ⟨areaIndex (1,3,8),true,(173753/500000)⟩, ⟨areaIndex (1,2,4),true,(51261/125000)⟩,
   ⟨areaIndex (0,4,7),true,(5011/15625)⟩, ⟨areaIndex (0,7,9),true,(7563/40000)⟩, ⟨areaIndex (2,4,7),true,(69441/500000)⟩,
   ⟨areaIndex (1,7,8),true,(155267/1000000)⟩, ⟨areaIndex (1,2,8),true,(28011/125000)⟩, ⟨areaIndex (0,7,8),true,(8419/62500)⟩,
   ⟨areaIndex (5,8,9),true,(22617/200000)⟩, ⟨areaIndex (2,5,8),true,(64089/500000)⟩, ⟨areaIndex (5,7,9),true,(145807/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[164, 5, 14],⟨areaIndex (2,3,4),true,(90301/250000)⟩⟩, .regular ⟨.polynomial 22,[161, 11, 148],⟨areaIndex (2,4,5),true,(157089/500000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 155, 149],⟨areaIndex (3,4,5),true,(3917/12500)⟩⟩, .regular ⟨.polynomial 24,[17, 153, 147],⟨areaIndex (3,4,9),true,(157661/500000)⟩⟩,
   .regular ⟨.polynomial 26,[151, 147, 13],⟨areaIndex (4,5,9),true,(59817/200000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (4,5,9),false,(563479/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (3,5,9),false,(565441/1000000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(342911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[149, 168, 186, 41, 12, 43, 152],⟨areaIndex (7,8,9),true,(12967/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[149, 23, 12, 190, 197, 181],⟨areaIndex (1,3,7),true,(49697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[102, 161, 18, 191, 192, 22],⟨areaIndex (3,4,7),true,(5173/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[149, 171, 180, 18, 183, 10],⟨areaIndex (3,4,8),true,(127913/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(127913/1000000)⟩, ⟨areaIndex (3,4,7),true,(5173/40000)⟩, ⟨areaIndex (1,3,7),true,(49697/500000)⟩,
   ⟨areaIndex (7,8,9),true,(12967/125000)⟩, ⟨areaIndex (2,3,4),false,(342911/500000)⟩, ⟨areaIndex (3,5,9),false,(565441/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(563479/1000000)⟩, ⟨areaIndex (4,5,9),true,(59817/200000)⟩, ⟨areaIndex (3,4,9),true,(157661/500000)⟩,
   ⟨areaIndex (3,4,5),true,(3917/12500)⟩, ⟨areaIndex (2,4,5),true,(157089/500000)⟩, ⟨areaIndex (2,3,4),true,(90301/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[149, 1, 12, 2, 198, 39, 192],⟨areaIndex (0,5,7),true,(3167/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[150, 2, 13, 3, 186, 175, 30],⟨areaIndex (2,7,9),true,(94727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[151, 2, 183, 15, 200, 41, 194],⟨areaIndex (0,5,8),true,(122891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[149, 162, 168, 3, 199, 43, 34],⟨areaIndex (0,2,8),true,(31239/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[9, 27, 166, 170, 150, 10],⟨areaIndex (4,5,7),false,(232877/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 159, 162, 164, 43, 35, 21],⟨areaIndex (0,8,9),true,(224977/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 196, 178],⟨areaIndex (0,2,4),true,(54489/125000)⟩⟩, .regular ⟨.polynomial 1,[200, 6, 173],⟨areaIndex (0,3,5),true,(24293/62500)⟩⟩,
   .regular ⟨.polynomial 33,[198, 2, 163],⟨areaIndex (0,4,9),true,(410977/1000000)⟩⟩, .regular ⟨.polynomial 35,[185, 26, 10],⟨areaIndex (2,3,4),true,(361207/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[10, 175, 169],⟨areaIndex (3,4,5),true,(313913/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 173, 167],⟨areaIndex (3,4,9),true,(12613/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(12613/40000)⟩, ⟨areaIndex (3,4,5),true,(313913/1000000)⟩, ⟨areaIndex (2,3,4),true,(361207/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(410977/1000000)⟩, ⟨areaIndex (0,3,5),true,(24293/62500)⟩, ⟨areaIndex (0,2,4),true,(54489/125000)⟩,
   ⟨areaIndex (0,8,9),true,(224977/1000000)⟩, ⟨areaIndex (4,5,7),false,(232877/500000)⟩, ⟨areaIndex (0,2,8),true,(31239/125000)⟩,
   ⟨areaIndex (0,5,8),true,(122891/1000000)⟩, ⟨areaIndex (2,7,9),true,(94727/1000000)⟩, ⟨areaIndex (0,5,7),true,(3167/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[213, 4, 210, 208, 128],⟨areaIndex (0,2,5),true,(4017/20000)⟩⟩, .regular ⟨.polynomial 42,[211, 40, 210, 5, 129],⟨areaIndex (0,5,9),true,(92251/500000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 188, 199, 4, 165],⟨areaIndex (2,4,9),true,(109643/1000000)⟩⟩, .regular ⟨.polynomial 45,[215, 16, 208, 199, 167],⟨areaIndex (1,3,7),true,(19879/200000)⟩⟩,
   .regular ⟨.polynomial 2,[212, 4, 210, 190, 20],⟨areaIndex (0,3,9),true,(219249/1000000)⟩⟩, .regular ⟨.polynomial 3,[211, 180, 210, 17, 121],⟨areaIndex (3,4,7),true,(32353/250000)⟩⟩,
   .regular ⟨.polynomial 6,[178, 1, 174, 10, 25, 211, 170],⟨areaIndex (5,7,9),true,(147629/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 11, 13, 185, 35, 184, 24],⟨areaIndex (0,7,8),true,(139409/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 185, 192, 203, 201, 197, 166],⟨areaIndex (1,2,8),true,(112317/500000)⟩⟩, .regular ⟨.polynomial 11,[33, 186, 178, 204, 202, 187, 167],⟨areaIndex (1,7,8),true,(155527/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[178, 199, 20, 11, 7, 188, 27],⟨areaIndex (2,4,7),true,(70537/500000)⟩⟩, .regular ⟨.polynomial 54,[219, 182, 13, 20, 16, 188, 175],⟨areaIndex (2,5,8),true,(6503/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(6503/50000)⟩, ⟨areaIndex (2,4,7),true,(70537/500000)⟩, ⟨areaIndex (1,7,8),true,(155527/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(112317/500000)⟩, ⟨areaIndex (0,7,8),true,(139409/1000000)⟩, ⟨areaIndex (5,7,9),true,(147629/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(32353/250000)⟩, ⟨areaIndex (0,3,9),true,(219249/1000000)⟩, ⟨areaIndex (1,3,7),true,(19879/200000)⟩,
   ⟨areaIndex (2,4,9),true,(109643/1000000)⟩, ⟨areaIndex (0,5,9),true,(92251/500000)⟩, ⟨areaIndex (0,2,5),true,(4017/20000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[12, 21, 15, 189, 7, 183, 176],⟨areaIndex (5,8,9),true,(22973/200000)⟩⟩, .regular ⟨.polynomial 15,[221, 181, 219, 23, 18, 187, 29],⟨areaIndex (0,7,9),true,(307/1600)⟩⟩,
   .regular ⟨.polynomial 17,[216, 6, 183],⟨areaIndex (0,4,7),true,(325409/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 208, 199],⟨areaIndex (1,2,4),true,(205317/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 6, 191],⟨areaIndex (1,3,8),true,(173961/500000)⟩⟩, .regular ⟨.polynomial 19,[210, 7, 186],⟨areaIndex (1,4,7),true,(341527/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[206, 7, 12],⟨areaIndex (2,3,4),true,(181743/500000)⟩⟩, .regular ⟨.polynomial 22,[203, 7, 190],⟨areaIndex (2,4,5),true,(15803/50000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 194, 188],⟨areaIndex (3,4,9),true,(78853/250000)⟩⟩, .regular ⟨.polynomial 26,[192, 188, 8],⟨areaIndex (4,5,9),true,(60173/200000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (4,5,9),false,(563389/1000000)⟩⟩, .regular ⟨.polynomial 30,[24],⟨areaIndex (3,5,9),false,(70611/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(70611/125000)⟩, ⟨areaIndex (4,5,9),false,(563389/1000000)⟩, ⟨areaIndex (4,5,9),true,(60173/200000)⟩,
   ⟨areaIndex (3,4,9),true,(78853/250000)⟩, ⟨areaIndex (2,4,5),true,(15803/50000)⟩, ⟨areaIndex (2,3,4),true,(181743/500000)⟩,
   ⟨areaIndex (1,4,7),true,(341527/1000000)⟩, ⟨areaIndex (1,3,8),true,(173961/500000)⟩, ⟨areaIndex (1,2,4),true,(205317/500000)⟩,
   ⟨areaIndex (0,4,7),true,(325409/1000000)⟩, ⟨areaIndex (0,7,9),true,(307/1600)⟩, ⟨areaIndex (5,8,9),true,(22973/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(34197/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[190, 209, 227, 33, 11, 35, 193],⟨areaIndex (7,8,9),true,(104159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[190, 20, 11, 231, 238, 222],⟨areaIndex (1,3,7),true,(99411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[189, 211, 220, 18, 223, 8],⟨areaIndex (3,4,8),true,(12819/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[189, 22, 10, 1, 238, 32, 232],⟨areaIndex (0,5,7),true,(12871/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[190, 23, 11, 2, 226, 215, 26],⟨areaIndex (2,7,9),true,(1897/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[191, 2, 223, 13, 240, 34, 234],⟨areaIndex (0,5,8),true,(123753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[189, 202, 208, 3, 239, 36, 30],⟨areaIndex (0,2,8),true,(126619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[8, 25, 206, 210, 190, 9],⟨areaIndex (4,5,7),false,(465543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 199, 202, 204, 36, 31, 19],⟨areaIndex (0,8,9),true,(231217/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 236, 218],⟨areaIndex (0,2,4),true,(219619/500000)⟩⟩, .regular ⟨.polynomial 1,[240, 6, 213],⟨areaIndex (0,3,5),true,(6124/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(6124/15625)⟩, ⟨areaIndex (0,2,4),true,(219619/500000)⟩, ⟨areaIndex (0,8,9),true,(231217/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(465543/1000000)⟩, ⟨areaIndex (0,2,8),true,(126619/500000)⟩, ⟨areaIndex (0,5,8),true,(123753/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1897/20000)⟩, ⟨areaIndex (0,5,7),true,(12871/62500)⟩, ⟨areaIndex (3,4,8),true,(12819/100000)⟩,
   ⟨areaIndex (1,3,7),true,(99411/1000000)⟩, ⟨areaIndex (7,8,9),true,(104159/1000000)⟩, ⟨areaIndex (2,3,4),false,(34197/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[238, 2, 203],⟨areaIndex (0,4,9),true,(417217/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 214, 208],⟨areaIndex (3,4,5),true,(31419/100000)⟩⟩,
   .regular ⟨.polynomial 41,[251, 2, 248, 246, 166],⟨areaIndex (0,2,5),true,(100919/500000)⟩⟩, .regular ⟨.polynomial 42,[249, 34, 248, 3, 167],⟨areaIndex (0,5,9),true,(23219/125000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 226, 237, 21, 203],⟨areaIndex (2,4,9),true,(27511/250000)⟩⟩, .regular ⟨.polynomial 2,[249, 20, 247, 227, 16],⟨areaIndex (0,3,9),true,(219887/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[248, 217, 247, 14, 158],⟨areaIndex (3,4,7),true,(8091/62500)⟩⟩, .regular ⟨.polynomial 6,[215, 1, 211, 7, 21, 248, 207],⟨areaIndex (5,7,9),true,(148391/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 8, 10, 222, 30, 221, 20],⟨areaIndex (0,7,8),true,(35481/250000)⟩⟩, .regular ⟨.polynomial 10,[29, 222, 229, 240, 238, 234, 203],⟨areaIndex (1,2,8),true,(224727/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 223, 215, 241, 239, 224, 204],⟨areaIndex (1,7,8),true,(155571/1000000)⟩⟩, .regular ⟨.polynomial 52,[215, 236, 17, 9, 6, 225, 23],⟨areaIndex (2,4,7),true,(141393/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(141393/1000000)⟩, ⟨areaIndex (1,7,8),true,(155571/1000000)⟩, ⟨areaIndex (1,2,8),true,(224727/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(35481/250000)⟩, ⟨areaIndex (5,7,9),true,(148391/1000000)⟩, ⟨areaIndex (3,4,7),true,(8091/62500)⟩,
   ⟨areaIndex (0,3,9),true,(219887/1000000)⟩, ⟨areaIndex (2,4,9),true,(27511/250000)⟩, ⟨areaIndex (0,5,9),true,(23219/125000)⟩,
   ⟨areaIndex (0,2,5),true,(100919/500000)⟩, ⟨areaIndex (3,4,5),true,(31419/100000)⟩, ⟨areaIndex (0,4,9),true,(417217/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[256, 219, 29, 17, 13, 225, 212],⟨areaIndex (2,5,8),true,(1049/8000)⟩⟩, .regular ⟨.polynomial 55,[28, 18, 12, 226, 7, 220, 213],⟨areaIndex (5,8,9),true,(115953/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[258, 218, 256, 20, 15, 224, 25],⟨areaIndex (0,7,9),true,(192981/1000000)⟩⟩, .regular ⟨.polynomial 17,[253, 6, 220],⟨areaIndex (0,4,7),true,(81981/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 245, 236],⟨areaIndex (1,2,4),true,(410727/1000000)⟩⟩, .regular ⟨.polynomial 49,[26, 6, 228],⟨areaIndex (1,3,8),true,(173991/500000)⟩⟩,
   .regular ⟨.polynomial 19,[247, 7, 223],⟨areaIndex (1,4,7),true,(341571/1000000)⟩⟩, .regular ⟨.polynomial 21,[243, 7, 12],⟨areaIndex (2,3,4),true,(363849/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[240, 7, 227],⟨areaIndex (2,4,5),true,(2537/8000)⟩⟩, .regular ⟨.polynomial 24,[14, 231, 225],⟨areaIndex (3,4,9),true,(4929/15625)⟩⟩,
   .regular ⟨.polynomial 26,[229, 225, 8],⟨areaIndex (4,5,9),true,(301953/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (4,5,9),false,(112669/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(112669/200000)⟩, ⟨areaIndex (4,5,9),true,(301953/1000000)⟩, ⟨areaIndex (3,4,9),true,(4929/15625)⟩,
   ⟨areaIndex (2,4,5),true,(2537/8000)⟩, ⟨areaIndex (2,3,4),true,(363849/1000000)⟩, ⟨areaIndex (1,4,7),true,(341571/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(173991/500000)⟩, ⟨areaIndex (1,2,4),true,(410727/1000000)⟩, ⟨areaIndex (0,4,7),true,(81981/250000)⟩,
   ⟨areaIndex (0,7,9),true,(192981/1000000)⟩, ⟨areaIndex (5,8,9),true,(115953/1000000)⟩, ⟨areaIndex (2,5,8),true,(1049/8000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[22],⟨areaIndex (3,5,9),false,(564611/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(5463/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[227, 246, 264, 30, 11, 32, 230],⟨areaIndex (7,8,9),true,(13037/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[227, 20, 11, 268, 275, 259],⟨areaIndex (1,3,7),true,(49709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[226, 248, 257, 18, 260, 8],⟨areaIndex (3,4,8),true,(64117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[226, 22, 10, 1, 275, 29, 269],⟨areaIndex (0,5,7),true,(25899/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[227, 23, 11, 2, 263, 252, 25],⟨areaIndex (2,7,9),true,(18979/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[228, 2, 260, 13, 277, 31, 271],⟨areaIndex (0,5,8),true,(124091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[226, 239, 245, 3, 276, 33, 29],⟨areaIndex (0,2,8),true,(254457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[8, 25, 243, 247, 227, 9],⟨areaIndex (4,5,7),false,(116361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 236, 239, 241, 33, 30, 19],⟨areaIndex (0,8,9),true,(46689/200000)⟩⟩, .regular ⟨.polynomial 50,[2, 273, 255],⟨areaIndex (0,2,4),true,(440457/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(440457/1000000)⟩, ⟨areaIndex (0,8,9),true,(46689/200000)⟩, ⟨areaIndex (4,5,7),false,(116361/250000)⟩,
   ⟨areaIndex (0,2,8),true,(254457/1000000)⟩, ⟨areaIndex (0,5,8),true,(124091/1000000)⟩, ⟨areaIndex (2,7,9),true,(18979/200000)⟩,
   ⟨areaIndex (0,5,7),true,(25899/125000)⟩, ⟨areaIndex (3,4,8),true,(64117/500000)⟩, ⟨areaIndex (1,3,7),true,(49709/500000)⟩,
   ⟨areaIndex (7,8,9),true,(13037/125000)⟩, ⟨areaIndex (2,3,4),false,(5463/8000)⟩, ⟨areaIndex (3,5,9),false,(564611/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 1,[277, 6, 250],⟨areaIndex (0,3,5),true,(49149/125000)⟩⟩, .regular ⟨.polynomial 33,[275, 2, 240],⟨areaIndex (0,4,9),true,(83889/200000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 251, 245],⟨areaIndex (3,4,5),true,(157117/500000)⟩⟩, .regular ⟨.polynomial 41,[288, 2, 285, 283, 203],⟨areaIndex (0,2,5),true,(202219/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[286, 34, 285, 3, 204],⟨areaIndex (0,5,9),true,(186327/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 263, 274, 21, 240],⟨areaIndex (2,4,9),true,(110109/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[286, 20, 284, 264, 16],⟨areaIndex (0,3,9),true,(220247/1000000)⟩⟩, .regular ⟨.polynomial 3,[285, 254, 284, 14, 195],⟨areaIndex (3,4,7),true,(129463/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[252, 1, 248, 7, 21, 285, 244],⟨areaIndex (5,7,9),true,(148767/1000000)⟩⟩, .regular ⟨.polynomial 53,[18, 8, 10, 259, 30, 258, 20],⟨areaIndex (0,7,8),true,(142869/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 259, 266, 277, 275, 271, 240],⟨areaIndex (1,2,8),true,(224743/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 260, 252, 278, 276, 261, 241],⟨areaIndex (1,7,8),true,(77789/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(77789/500000)⟩, ⟨areaIndex (1,2,8),true,(224743/1000000)⟩, ⟨areaIndex (0,7,8),true,(142869/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(148767/1000000)⟩, ⟨areaIndex (3,4,7),true,(129463/1000000)⟩, ⟨areaIndex (0,3,9),true,(220247/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(110109/1000000)⟩, ⟨areaIndex (0,5,9),true,(186327/1000000)⟩, ⟨areaIndex (0,2,5),true,(202219/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(157117/500000)⟩, ⟨areaIndex (0,4,9),true,(83889/200000)⟩, ⟨areaIndex (0,3,5),true,(49149/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 52,[252, 273, 17, 9, 6, 262, 23],⟨areaIndex (2,4,7),true,(28301/200000)⟩⟩, .regular ⟨.polynomial 54,[293, 256, 29, 17, 13, 262, 249],⟨areaIndex (2,5,8),true,(131457/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[28, 18, 12, 263, 7, 257, 250],⟨areaIndex (5,8,9),true,(116369/1000000)⟩⟩, .regular ⟨.polynomial 15,[295, 255, 293, 20, 15, 261, 25],⟨areaIndex (0,7,9),true,(193493/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[290, 6, 257],⟨areaIndex (0,4,7),true,(328869/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 282, 273],⟨areaIndex (1,2,4),true,(410743/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 6, 265],⟨areaIndex (1,3,8),true,(86999/250000)⟩⟩, .regular ⟨.polynomial 19,[284, 7, 260],⟨areaIndex (1,4,7),true,(170789/500000)⟩⟩,
   .regular ⟨.polynomial 21,[280, 7, 12],⟨areaIndex (2,3,4),true,(5687/15625)⟩⟩, .regular ⟨.polynomial 22,[277, 7, 264],⟨areaIndex (2,4,5),true,(317457/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 268, 262],⟨areaIndex (3,4,9),true,(315463/1000000)⟩⟩, .regular ⟨.polynomial 26,[266, 262, 8],⟨areaIndex (4,5,9),true,(302369/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(302369/1000000)⟩, ⟨areaIndex (3,4,9),true,(315463/1000000)⟩, ⟨areaIndex (2,4,5),true,(317457/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(5687/15625)⟩, ⟨areaIndex (1,4,7),true,(170789/500000)⟩, ⟨areaIndex (1,3,8),true,(86999/250000)⟩,
   ⟨areaIndex (1,2,4),true,(410743/1000000)⟩, ⟨areaIndex (0,4,7),true,(328869/1000000)⟩, ⟨areaIndex (0,7,9),true,(193493/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(116369/1000000)⟩, ⟨areaIndex (2,5,8),true,(131457/1000000)⟩, ⟨areaIndex (2,4,7),true,(28301/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[1],⟨areaIndex (4,5,9),false,(281669/500000)⟩⟩, .regular ⟨.polynomial 30,[22],⟨areaIndex (3,5,9),false,(564567/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(682543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[263, 19, 10, 304, 311, 295],⟨areaIndex (1,3,7),true,(4971/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[262, 284, 293, 17, 296, 7],⟨areaIndex (3,4,8),true,(16031/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[262, 21, 9, 1, 311, 28, 305],⟨areaIndex (0,5,7),true,(103837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[263, 22, 10, 2, 299, 288, 24],⟨areaIndex (2,7,9),true,(47451/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[264, 2, 296, 12, 313, 30, 307],⟨areaIndex (0,5,8),true,(124221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[262, 275, 281, 3, 312, 32, 28],⟨areaIndex (0,2,8),true,(63729/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[7, 24, 279, 283, 263, 8],⟨areaIndex (4,5,7),false,(465419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 272, 275, 277, 32, 29, 18],⟨areaIndex (0,8,9),true,(11717/50000)⟩⟩, .regular ⟨.polynomial 50,[2, 309, 291],⟨areaIndex (0,2,4),true,(110229/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(110229/250000)⟩, ⟨areaIndex (0,8,9),true,(11717/50000)⟩, ⟨areaIndex (4,5,7),false,(465419/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(63729/250000)⟩, ⟨areaIndex (0,5,8),true,(124221/1000000)⟩, ⟨areaIndex (2,7,9),true,(47451/500000)⟩,
   ⟨areaIndex (0,5,7),true,(103837/500000)⟩, ⟨areaIndex (3,4,8),true,(16031/125000)⟩, ⟨areaIndex (1,3,7),true,(4971/50000)⟩,
   ⟨areaIndex (2,3,4),false,(682543/1000000)⟩, ⟨areaIndex (3,5,9),false,(564567/1000000)⟩, ⟨areaIndex (4,5,9),false,(281669/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 1,[313, 6, 286],⟨areaIndex (0,3,5),true,(196837/500000)⟩⟩, .regular ⟨.polynomial 33,[311, 2, 276],⟨areaIndex (0,4,9),true,(21017/50000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 287, 281],⟨areaIndex (3,4,5),true,(39281/125000)⟩⟩, .regular ⟨.polynomial 41,[324, 2, 321, 319, 239],⟨areaIndex (0,2,5),true,(101183/500000)⟩⟩,
   .regular ⟨.polynomial 42,[322, 33, 321, 3, 240],⟨areaIndex (0,5,9),true,(186583/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 299, 310, 20, 276],⟨areaIndex (2,4,9),true,(6883/62500)⟩⟩,
   .regular ⟨.polynomial 2,[322, 19, 320, 300, 15],⟨areaIndex (0,3,9),true,(220357/1000000)⟩⟩, .regular ⟨.polynomial 3,[321, 290, 320, 14, 231],⟨areaIndex (3,4,7),true,(25893/200000)⟩⟩,
   .regular ⟨.polynomial 6,[288, 1, 284, 7, 20, 321, 280],⟨areaIndex (5,7,9),true,(148901/1000000)⟩⟩, .regular ⟨.polynomial 10,[27, 294, 301, 312, 310, 306, 275],⟨areaIndex (1,2,8),true,(112373/500000)⟩⟩,
   .regular ⟨.polynomial 11,[26, 295, 287, 313, 311, 296, 276],⟨areaIndex (1,7,8),true,(7779/50000)⟩⟩, .regular ⟨.polynomial 52,[287, 308, 16, 8, 5, 297, 21],⟨areaIndex (2,4,7),true,(70763/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(70763/500000)⟩, ⟨areaIndex (1,7,8),true,(7779/50000)⟩, ⟨areaIndex (1,2,8),true,(112373/500000)⟩,
   ⟨areaIndex (5,7,9),true,(148901/1000000)⟩, ⟨areaIndex (3,4,7),true,(25893/200000)⟩, ⟨areaIndex (0,3,9),true,(220357/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6883/62500)⟩, ⟨areaIndex (0,5,9),true,(186583/1000000)⟩, ⟨areaIndex (0,2,5),true,(101183/500000)⟩,
   ⟨areaIndex (3,4,5),true,(39281/125000)⟩, ⟨areaIndex (0,4,9),true,(21017/50000)⟩, ⟨areaIndex (0,3,5),true,(196837/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[328, 291, 27, 16, 12, 297, 284],⟨areaIndex (2,5,8),true,(6579/50000)⟩⟩, .regular ⟨.polynomial 55,[26, 17, 11, 298, 6, 292, 285],⟨areaIndex (5,8,9),true,(116529/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[330, 290, 328, 19, 14, 296, 23],⟨areaIndex (0,7,9),true,(193657/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 316, 307],⟨areaIndex (1,2,4),true,(205373/500000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 5, 299],⟨areaIndex (1,3,8),true,(87/250)⟩⟩, .regular ⟨.polynomial 19,[318, 6, 294],⟨areaIndex (1,4,7),true,(17079/50000)⟩⟩,
   .regular ⟨.polynomial 21,[314, 6, 10],⟨areaIndex (2,3,4),true,(363991/1000000)⟩⟩, .regular ⟨.polynomial 22,[311, 6, 298],⟨areaIndex (2,4,5),true,(15879/50000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 302, 296],⟨areaIndex (3,4,9),true,(63093/200000)⟩⟩, .regular ⟨.polynomial 25,[307, 303, 12],⟨areaIndex (3,5,9),true,(334901/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[301, 297, 8],⟨areaIndex (4,5,9),true,(302529/1000000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (4,5,9),false,(70417/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(70417/125000)⟩, ⟨areaIndex (4,5,9),true,(302529/1000000)⟩, ⟨areaIndex (3,5,9),true,(334901/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(63093/200000)⟩, ⟨areaIndex (2,4,5),true,(15879/50000)⟩, ⟨areaIndex (2,3,4),true,(363991/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(17079/50000)⟩, ⟨areaIndex (1,3,8),true,(87/250)⟩, ⟨areaIndex (1,2,4),true,(205373/500000)⟩,
   ⟨areaIndex (0,7,9),true,(193657/1000000)⟩, ⟨areaIndex (5,8,9),true,(116529/1000000)⟩, ⟨areaIndex (2,5,8),true,(6579/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[21],⟨areaIndex (3,5,9),false,(564553/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,5),false,(5439/10000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (2,3,4),false,(34121/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[297, 319, 328, 17, 331, 8],⟨areaIndex (3,4,8),true,(128251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[297, 20, 10, 36, 346, 27, 340],⟨areaIndex (0,5,7),true,(207859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[298, 21, 11, 37, 334, 323, 23],⟨areaIndex (2,7,9),true,(11863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[299, 2, 331, 13, 348, 29, 342],⟨areaIndex (0,5,8),true,(7767/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[5, 310, 316, 3, 347, 31, 27],⟨areaIndex (0,2,8),true,(255091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[7, 23, 314, 318, 6, 8],⟨areaIndex (4,5,7),false,(465411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 307, 310, 312, 31, 28, 18],⟨areaIndex (0,8,9),true,(117353/500000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 344, 326],⟨areaIndex (0,2,4),true,(441091/1000000)⟩⟩, .regular ⟨.polynomial 1,[348, 6, 321],⟨areaIndex (0,3,5),true,(393859/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(393859/1000000)⟩, ⟨areaIndex (0,2,4),true,(441091/1000000)⟩, ⟨areaIndex (0,8,9),true,(117353/500000)⟩,
   ⟨areaIndex (4,5,7),false,(465411/1000000)⟩, ⟨areaIndex (0,2,8),true,(255091/1000000)⟩, ⟨areaIndex (0,5,8),true,(7767/62500)⟩,
   ⟨areaIndex (2,7,9),true,(11863/125000)⟩, ⟨areaIndex (0,5,7),true,(207859/1000000)⟩, ⟨areaIndex (3,4,8),true,(128251/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(34121/50000)⟩, ⟨areaIndex (3,4,5),false,(5439/10000)⟩, ⟨areaIndex (3,5,9),false,(564553/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[346, 2, 311],⟨areaIndex (0,4,9),true,(210353/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 322, 316],⟨areaIndex (3,4,5),true,(314251/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[359, 2, 356, 354, 274],⟨areaIndex (0,2,5),true,(101211/500000)⟩⟩, .regular ⟨.polynomial 44,[23, 333, 344, 20, 310],⟨areaIndex (2,4,9),true,(27533/250000)⟩⟩,
   .regular ⟨.polynomial 2,[356, 19, 354, 334, 13],⟨areaIndex (0,3,9),true,(110199/500000)⟩⟩, .regular ⟨.polynomial 6,[321, 0, 317, 5, 18, 354, 313],⟨areaIndex (5,7,9),true,(148953/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 327, 334, 345, 343, 339, 16],⟨areaIndex (1,2,8),true,(224747/1000000)⟩⟩, .regular ⟨.polynomial 52,[319, 340, 13, 5, 3, 329, 18],⟨areaIndex (2,4,7),true,(141531/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[360, 323, 25, 13, 9, 329, 316],⟨areaIndex (2,5,8),true,(1053/8000)⟩⟩, .regular ⟨.polynomial 55,[24, 14, 8, 330, 4, 324, 317],⟨areaIndex (5,8,9),true,(116593/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 347, 338],⟨areaIndex (1,2,4),true,(410747/1000000)⟩⟩, .regular ⟨.polynomial 21,[343, 3, 39],⟨areaIndex (2,3,4),true,(90999/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(90999/250000)⟩, ⟨areaIndex (1,2,4),true,(410747/1000000)⟩, ⟨areaIndex (5,8,9),true,(116593/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1053/8000)⟩, ⟨areaIndex (2,4,7),true,(141531/1000000)⟩, ⟨areaIndex (1,2,8),true,(224747/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(148953/1000000)⟩, ⟨areaIndex (0,3,9),true,(110199/500000)⟩, ⟨areaIndex (2,4,9),true,(27533/250000)⟩,
   ⟨areaIndex (0,2,5),true,(101211/500000)⟩, ⟨areaIndex (3,4,5),true,(314251/1000000)⟩, ⟨areaIndex (0,4,9),true,(210353/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[340, 3, 327],⟨areaIndex (2,4,5),true,(2541/8000)⟩⟩, .regular ⟨.polynomial 25,[335, 331, 7],⟨areaIndex (3,5,9),true,(334953/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[329, 325, 4],⟨areaIndex (4,5,9),true,(302593/1000000)⟩⟩, .regular ⟨.polynomial 30,[13],⟨areaIndex (3,5,9),false,(11291/20000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (3,4,5),false,(67981/125000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(5459/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[323, 46, 36, 62, 372, 18, 366],⟨areaIndex (0,5,7),true,(207929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[2, 334, 340, 27, 371, 20, 16],⟨areaIndex (0,2,8),true,(255163/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 366, 348],⟨areaIndex (0,2,4),true,(441163/1000000)⟩⟩, .regular ⟨.polynomial 1,[370, 2, 343],⟨areaIndex (0,3,5),true,(393929/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 352, 363, 10, 329],⟨areaIndex (2,4,9),true,(110133/1000000)⟩⟩, .regular ⟨.polynomial 2,[375, 38, 373, 353, 5],⟨areaIndex (0,3,9),true,(55103/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(55103/250000)⟩, ⟨areaIndex (2,4,9),true,(110133/1000000)⟩, ⟨areaIndex (0,3,5),true,(393929/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(441163/1000000)⟩, ⟨areaIndex (0,2,8),true,(255163/1000000)⟩, ⟨areaIndex (0,5,7),true,(207929/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(5459/8000)⟩, ⟨areaIndex (3,4,5),false,(67981/125000)⟩, ⟨areaIndex (3,5,9),false,(11291/20000)⟩,
   ⟨areaIndex (4,5,9),true,(302593/1000000)⟩, ⟨areaIndex (3,5,9),true,(334953/1000000)⟩, ⟨areaIndex (2,4,5),true,(2541/8000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 6,[340, 0, 336, 2, 9, 373, 332],⟨areaIndex (5,7,9),true,(37243/250000)⟩⟩, .regular ⟨.polynomial 10,[14, 346, 353, 364, 362, 358, 8],⟨areaIndex (1,2,8),true,(224769/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[44, 347, 339, 365, 363, 348, 9],⟨areaIndex (1,7,8),true,(31119/200000)⟩⟩, .regular ⟨.polynomial 52,[339, 360, 33, 25, 4, 349, 11],⟨areaIndex (2,4,7),true,(35383/250000)⟩⟩,
   .regular ⟨.polynomial 15,[380, 340, 378, 34, 7, 346, 10],⟨areaIndex (0,7,9),true,(9687/50000)⟩⟩, .regular ⟨.polynomial 18,[3, 366, 357],⟨areaIndex (1,2,4),true,(410769/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[367, 3, 343],⟨areaIndex (1,4,7),true,(68319/200000)⟩⟩, .regular ⟨.polynomial 21,[363, 3, 59],⟨areaIndex (2,3,4),true,(363997/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[354, 350, 7],⟨areaIndex (3,5,9),true,(83743/250000)⟩⟩, .regular ⟨.polynomial 30,[0],⟨areaIndex (3,4,5),false,(543829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[343, 362, 380, 14, 5, 40, 346],⟨areaIndex (7,8,9),true,(52193/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[341, 363, 372, 9, 375, 3],⟨areaIndex (3,4,8),true,(32063/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(32063/250000)⟩, ⟨areaIndex (7,8,9),true,(52193/500000)⟩, ⟨areaIndex (3,4,5),false,(543829/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(83743/250000)⟩, ⟨areaIndex (2,3,4),true,(363997/1000000)⟩, ⟨areaIndex (1,4,7),true,(68319/200000)⟩,
   ⟨areaIndex (1,2,4),true,(410769/1000000)⟩, ⟨areaIndex (0,7,9),true,(9687/50000)⟩, ⟨areaIndex (2,4,7),true,(35383/250000)⟩,
   ⟨areaIndex (1,7,8),true,(31119/200000)⟩, ⟨areaIndex (1,2,8),true,(224769/1000000)⟩, ⟨areaIndex (5,7,9),true,(37243/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[341, 64, 5, 80, 390, 14, 384],⟨areaIndex (0,5,7),true,(207961/1000000)⟩⟩, .regular ⟨.polynomial 1,[386, 0, 359],⟨areaIndex (0,3,5),true,(393961/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 359, 353],⟨areaIndex (3,4,5),true,(78563/250000)⟩⟩, .regular ⟨.polynomial 40,[358, 357, 4],⟨areaIndex (3,8,9),true,(145193/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 361, 368, 379, 377, 373, 6],⟨areaIndex (1,2,8),true,(11239/50000)⟩⟩, .regular ⟨.polynomial 11,[10, 362, 354, 380, 378, 363, 7],⟨areaIndex (1,7,8),true,(155603/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 379, 370],⟨areaIndex (1,2,4),true,(20539/50000)⟩⟩, .regular ⟨.polynomial 19,[380, 1, 356],⟨areaIndex (1,4,7),true,(341603/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5],⟨areaIndex (2,3,5),false,(171437/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(171437/250000)⟩, ⟨areaIndex (1,4,7),true,(341603/1000000)⟩, ⟨areaIndex (1,2,4),true,(20539/50000)⟩,
   ⟨areaIndex (1,7,8),true,(155603/1000000)⟩, ⟨areaIndex (1,2,8),true,(11239/50000)⟩, ⟨areaIndex (3,8,9),true,(145193/500000)⟩,
   ⟨areaIndex (3,4,5),true,(78563/250000)⟩, ⟨areaIndex (0,3,5),true,(393961/1000000)⟩, ⟨areaIndex (0,5,7),true,(207961/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(393961/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(20539/50000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(341603/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(171437/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(78563/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(145193/500000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmmmStage1
