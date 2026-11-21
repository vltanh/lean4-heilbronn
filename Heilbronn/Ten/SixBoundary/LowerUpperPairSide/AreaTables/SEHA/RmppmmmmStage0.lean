module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmppmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(117919/200000)), ((21139/200000),(201211/500000)), ((510269/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((17629/31250),(881851/1000000)), ((122627/500000),(683183/1000000)), ((21133/200000),(115843/250000)), ((196733/500000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(50587/100000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(551209623587/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,7),false,(720189106227/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(952544983/1000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,3),false,(71732575491/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(14194567467/125000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(7785132797/40000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(79263241113/200000000000)⟩, ⟨areaIndex (0,2,3),true,(183977383631/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (551209623587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (720189106227/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (952544983/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (71732575491/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (14194567467/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (7785132797/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (79263241113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (183977383631/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 5 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 1 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 3 0 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 5 0 1 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 0 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 5 0 4 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 5 2 4 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (5,7,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(0,3,8),(3,7,8)]), ((-1023/1000),[(0,3,8)]), ((1023/1000),[(0,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,5,7) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (5,7,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 2 3 5 7 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 8 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 8 2 3 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 2 3 5 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 5 9 0 3 4 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 5 9 1 3 4 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 9 0 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,3,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,3,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,5,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,5,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (0,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 9 1 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,5,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,3,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,5,7) 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (4,5,9) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 4 8 1 2 3 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 4 8 1 3 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (1,3,5) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (2,5,7) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 3 2 4 7 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,3,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨9,2,4,5,7⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 7 3 4 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 13],⟨areaIndex (3,7,8),false,(214257/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 32, 28],⟨areaIndex (1,2,7),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 2,[54, 34, 51, 37, 12],⟨areaIndex (1,2,5),true,(57373/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 29, 37, 31, 10],⟨areaIndex (2,5,9),true,(13547/125000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 31, 35, 32, 11],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[54, 20, 45, 34, 9],⟨areaIndex (0,5,9),true,(33617/250000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 17, 35, 25, 7],⟨areaIndex (1,5,8),true,(48019/500000)⟩⟩, .regular ⟨.polynomial 7,[35, 20, 31, 2, 9],⟨areaIndex (3,5,8),true,(56057/500000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 19, 4, 0, 9],⟨areaIndex (2,5,8),true,(23551/250000)⟩⟩, .regular ⟨.polynomial 9,[4, 20, 27, 22, 9],⟨areaIndex (3,5,8),true,(29297/200000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 28, 39, 36, 15],⟨areaIndex (2,5,9),true,(61343/500000)⟩⟩, .regular ⟨.polynomial 11,[29, 56, 0, 54, 37, 51, 14],⟨areaIndex (0,4,9),true,(341053/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(341053/1000000)⟩, ⟨areaIndex (2,5,9),true,(61343/500000)⟩, ⟨areaIndex (3,5,8),true,(29297/200000)⟩,
   ⟨areaIndex (2,5,8),true,(23551/250000)⟩, ⟨areaIndex (3,5,8),true,(56057/500000)⟩, ⟨areaIndex (1,5,8),true,(48019/500000)⟩,
   ⟨areaIndex (0,5,9),true,(33617/250000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (2,5,9),true,(13547/125000)⟩,
   ⟨areaIndex (1,2,5),true,(57373/500000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (3,7,8),false,(214257/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[25, 0, 23, 51, 24, 50, 20],⟨areaIndex (7,8,9),true,(57013/500000)⟩⟩, .regular ⟨.polynomial 13,[48, 49, 41, 61, 10, 54, 19],⟨areaIndex (0,2,8),true,(25541/250000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 50, 36, 62, 46, 52, 18],⟨areaIndex (0,3,8),true,(142963/1000000)⟩⟩, .regular ⟨.polynomial 15,[33, 63, 44, 0, 45, 51, 21],⟨areaIndex (0,8,9),true,(62633/500000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 42, 28, 62, 10, 43, 19],⟨areaIndex (0,7,9),true,(148141/1000000)⟩⟩, .regular ⟨.polynomial 17,[67, 7, 55, 49, 65, 39, 26],⟨areaIndex (1,4,8),true,(95673/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 8, 56, 46, 4, 40, 27],⟨areaIndex (2,4,8),true,(150087/1000000)⟩⟩, .regular ⟨.polynomial 19,[57, 37, 3, 41, 7, 9, 28],⟨areaIndex (4,8,9),true,(14333/100000)⟩⟩,
   .regular ⟨.polynomial 20,[34, 48, 43, 42, 45, 15, 21],⟨areaIndex (2,4,7),true,(27451/250000)⟩⟩, .regular ⟨.polynomial 21,[56, 33, 48, 50, 52, 10, 22],⟨areaIndex (1,2,7),true,(27287/200000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 5, 39],⟨areaIndex (0,3,9),true,(334141/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 54, 50],⟨areaIndex (1,2,3),true,(64487/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(64487/200000)⟩, ⟨areaIndex (0,3,9),true,(334141/1000000)⟩, ⟨areaIndex (1,2,7),true,(27287/200000)⟩,
   ⟨areaIndex (2,4,7),true,(27451/250000)⟩, ⟨areaIndex (4,8,9),true,(14333/100000)⟩, ⟨areaIndex (2,4,8),true,(150087/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(95673/1000000)⟩, ⟨areaIndex (0,7,9),true,(148141/1000000)⟩, ⟨areaIndex (0,8,9),true,(62633/500000)⟩,
   ⟨areaIndex (0,3,8),true,(142963/1000000)⟩, ⟨areaIndex (0,2,8),true,(25541/250000)⟩, ⟨areaIndex (7,8,9),true,(57013/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 17, 40],⟨areaIndex (1,4,5),true,(284711/1000000)⟩⟩, .regular ⟨.polynomial 25,[52, 4, 46],⟨areaIndex (2,3,4),true,(73951/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 17, 42],⟨areaIndex (2,4,5),true,(337291/1000000)⟩⟩, .regular ⟨.polynomial 27,[43, 7, 38],⟨areaIndex (4,5,9),true,(32933/100000)⟩⟩,
   .regular ⟨.polynomial 28,[41, 39, 15],⟨areaIndex (5,7,9),true,(150013/500000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (3,4,9),false,(550807/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[50],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 30,[53],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [17, 31] ⟨areaIndex (0,7,8),true,(5651/50000)⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (1,2,5),true,(64487/200000)⟩⟩,
   .regular ⟨.polynomial 33,[74],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 34,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(64487/200000)⟩,
   ⟨areaIndex (0,7,8),true,(5651/50000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(550807/1000000)⟩, ⟨areaIndex (5,7,9),true,(150013/500000)⟩, ⟨areaIndex (4,5,9),true,(32933/100000)⟩,
   ⟨areaIndex (2,4,5),true,(337291/1000000)⟩, ⟨areaIndex (2,3,4),true,(73951/250000)⟩, ⟨areaIndex (1,4,5),true,(284711/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[10],⟨areaIndex (2,4,5),false,(176049/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[45, 53, 73, 75, 88, 70, 69],⟨areaIndex (1,3,8),true,(132997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[46, 54, 74, 76, 84, 12, 66],⟨areaIndex (2,3,8),true,(368911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[47, 55, 75, 77, 81, 60, 34],⟨areaIndex (3,7,8),true,(105623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[48, 56, 76, 78, 17, 60, 58],⟨areaIndex (3,8,9),true,(14083/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[48, 68, 72, 19, 16, 14, 63],⟨areaIndex (4,5,7),true,(75713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[48, 32, 35, 4, 76, 68, 31],⟨areaIndex (2,8,9),true,(50487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 59, 34, 24, 66, 57, 14],⟨areaIndex (7,8,9),true,(137123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 58, 61, 65, 5, 25, 1],⟨areaIndex (2,7,8),true,(30901/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[13, 16, 62, 40, 96, 94, 92],⟨areaIndex (0,1,7),true,(61413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[14, 17, 63, 41, 92, 11, 90],⟨areaIndex (0,2,7),true,(219777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[15, 18, 64, 42, 23, 13, 81],⟨areaIndex (1,2,7),true,(207559/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(207559/1000000)⟩, ⟨areaIndex (0,2,7),true,(219777/1000000)⟩, ⟨areaIndex (0,1,7),true,(61413/500000)⟩,
   ⟨areaIndex (2,7,8),true,(30901/200000)⟩, ⟨areaIndex (7,8,9),true,(137123/1000000)⟩, ⟨areaIndex (2,8,9),true,(50487/500000)⟩,
   ⟨areaIndex (4,5,7),true,(75713/500000)⟩, ⟨areaIndex (3,8,9),true,(14083/40000)⟩, ⟨areaIndex (3,7,8),true,(105623/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(368911/1000000)⟩, ⟨areaIndex (1,3,8),true,(132997/500000)⟩, ⟨areaIndex (2,4,5),false,(176049/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[16, 19, 65, 43, 16],⟨areaIndex (5,7,9),false,(259961/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[17, 60, 8, 39, 100, 98, 96],⟨areaIndex (0,1,8),true,(20449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[18, 61, 9, 40, 96, 15, 94],⟨areaIndex (0,2,8),true,(5217/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[2, 7, 62, 64, 73, 72, 71],⟨areaIndex (3,4,8),true,(12627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 8, 63, 65, 47, 70],⟨areaIndex (3,5,8),true,(1553/10000)⟩⟩, .regular ⟨.polynomial 36,[13, 66],⟨areaIndex (2,3,5),true,(705473/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 67],⟨areaIndex (3,5,9),true,(705473/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 68],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 98, 83],⟨areaIndex (0,2,3),true,(405777/1000000)⟩⟩, .regular ⟨.polynomial 38,[42, 93, 4],⟨areaIndex (0,3,5),true,(391263/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[94, 25, 71],⟨areaIndex (0,5,7),true,(14951/50000)⟩⟩, .regular ⟨.polynomial 1,[11, 90, 86],⟨areaIndex (1,2,3),true,(393559/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(393559/1000000)⟩, ⟨areaIndex (0,5,7),true,(14951/50000)⟩, ⟨areaIndex (0,3,5),true,(391263/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(405777/1000000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩, ⟨areaIndex (3,5,9),true,(705473/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(705473/1000000)⟩, ⟨areaIndex (3,5,8),true,(1553/10000)⟩, ⟨areaIndex (3,4,8),true,(12627/100000)⟩,
   ⟨areaIndex (0,2,8),true,(5217/25000)⟩, ⟨areaIndex (0,1,8),true,(20449/200000)⟩, ⟨areaIndex (5,7,9),false,(259961/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[73, 71, 16],⟨areaIndex (5,7,9),true,(323123/1000000)⟩⟩, .regular ⟨.polynomial 3,[27, 87, 95, 7, 68],⟨areaIndex (2,5,9),true,(27549/200000)⟩⟩,
   .regular ⟨.polynomial 4,[94, 89, 93, 8, 69],⟨areaIndex (3,5,7),true,(175753/1000000)⟩⟩, .regular ⟨.polynomial 41,[28, 8, 5, 1, 27],⟨areaIndex (0,5,9),true,(276429/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 75, 0, 77, 15],⟨areaIndex (0,5,8),true,(25733/250000)⟩⟩, .regular ⟨.polynomial 43,[31, 10, 97, 3, 29],⟨areaIndex (1,5,9),true,(171417/500000)⟩⟩,
   .regular ⟨.polynomial 6,[98, 77, 0, 13, 34],⟨areaIndex (1,5,8),true,(69623/500000)⟩⟩, .regular ⟨.polynomial 8,[13, 78, 5, 14, 35],⟨areaIndex (2,5,8),true,(1727/15625)⟩⟩,
   .regular ⟨.polynomial 9,[5, 79, 13, 81, 19],⟨areaIndex (3,5,8),true,(157627/1000000)⟩⟩, .regular ⟨.polynomial 10,[103, 14, 3, 95, 74],⟨areaIndex (2,5,9),true,(27699/200000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 114, 9, 13, 87, 35, 38],⟨areaIndex (0,2,7),true,(110151/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 116, 1, 114, 97, 111, 35],⟨areaIndex (0,4,9),true,(45823/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(45823/125000)⟩, ⟨areaIndex (0,2,7),true,(110151/500000)⟩, ⟨areaIndex (2,5,9),true,(27699/200000)⟩,
   ⟨areaIndex (3,5,8),true,(157627/1000000)⟩, ⟨areaIndex (2,5,8),true,(1727/15625)⟩, ⟨areaIndex (1,5,8),true,(69623/500000)⟩,
   ⟨areaIndex (1,5,9),true,(171417/500000)⟩, ⟨areaIndex (0,5,8),true,(25733/250000)⟩, ⟨areaIndex (0,5,9),true,(276429/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(175753/1000000)⟩, ⟨areaIndex (2,5,9),true,(27549/200000)⟩, ⟨areaIndex (5,7,9),true,(323123/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[46, 7, 94, 21, 18, 110, 35],⟨areaIndex (0,3,8),true,(32793/200000)⟩⟩, .regular ⟨.polynomial 46,[18, 22, 3, 0, 99, 8, 37],⟨areaIndex (0,8,9),true,(12369/62500)⟩⟩,
   .regular ⟨.polynomial 47,[11, 108, 13, 14, 91, 40, 42],⟨areaIndex (1,2,7),true,(110209/500000)⟩⟩, .regular ⟨.polynomial 17,[125, 6, 113, 107, 25, 97, 84],⟨areaIndex (1,4,8),true,(24577/250000)⟩⟩,
   .regular ⟨.polynomial 18,[121, 7, 114, 22, 25, 98, 85],⟨areaIndex (2,4,8),true,(41893/250000)⟩⟩, .regular ⟨.polynomial 19,[115, 22, 3, 99, 5, 8, 86],⟨areaIndex (4,8,9),true,(40277/250000)⟩⟩,
   .regular ⟨.polynomial 48,[24, 92, 8, 99, 104, 36, 46],⟨areaIndex (2,4,7),true,(23521/200000)⟩⟩, .regular ⟨.polynomial 49,[122, 90, 27, 15, 117, 24, 48],⟨areaIndex (0,3,8),true,(49329/250000)⟩⟩,
   .regular ⟨.polynomial 50,[113, 19, 101, 14, 111, 52, 48],⟨areaIndex (1,4,7),true,(221443/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 20, 23, 104, 46, 98, 45],⟨areaIndex (0,7,9),true,(42657/200000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 124, 109],⟨areaIndex (0,2,3),true,(203151/500000)⟩⟩, .regular ⟨.polynomial 53,[3, 18, 14],⟨areaIndex (0,3,5),true,(3663/8000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(3663/8000)⟩, ⟨areaIndex (0,2,3),true,(203151/500000)⟩, ⟨areaIndex (0,7,9),true,(42657/200000)⟩,
   ⟨areaIndex (1,4,7),true,(221443/1000000)⟩, ⟨areaIndex (0,3,8),true,(49329/250000)⟩, ⟨areaIndex (2,4,7),true,(23521/200000)⟩,
   ⟨areaIndex (4,8,9),true,(40277/250000)⟩, ⟨areaIndex (2,4,8),true,(41893/250000)⟩, ⟨areaIndex (1,4,8),true,(24577/250000)⟩,
   ⟨areaIndex (1,2,7),true,(110209/500000)⟩, ⟨areaIndex (0,8,9),true,(12369/62500)⟩, ⟨areaIndex (0,3,8),true,(32793/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[126, 2, 101],⟨areaIndex (0,3,9),true,(79857/200000)⟩⟩, .regular ⟨.polynomial 54,[123, 20, 101],⟨areaIndex (0,4,5),true,(72233/250000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 117, 113],⟨areaIndex (1,2,3),true,(203209/500000)⟩⟩, .regular ⟨.polynomial 55,[118, 49, 31],⟨areaIndex (1,7,8),true,(171707/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 21, 104],⟨areaIndex (1,4,5),true,(165277/500000)⟩⟩, .regular ⟨.polynomial 56,[22, 1, 102],⟨areaIndex (1,5,7),true,(403953/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[117, 11, 111],⟨areaIndex (2,3,4),true,(60721/200000)⟩⟩, .regular ⟨.polynomial 26,[14, 23, 107],⟨areaIndex (2,4,5),true,(3711/10000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 47, 105],⟨areaIndex (2,5,7),true,(358033/1000000)⟩⟩, .regular ⟨.polynomial 27,[109, 15, 104],⟨areaIndex (4,5,9),true,(86777/250000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [14, 38] ⟨areaIndex (0,7,8),true,(20149/125000)⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (1,2,5),true,(203209/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(203209/500000)⟩, ⟨areaIndex (0,7,8),true,(20149/125000)⟩, ⟨areaIndex (4,5,9),true,(86777/250000)⟩,
   ⟨areaIndex (2,5,7),true,(358033/1000000)⟩, ⟨areaIndex (2,4,5),true,(3711/10000)⟩, ⟨areaIndex (2,3,4),true,(60721/200000)⟩,
   ⟨areaIndex (1,5,7),true,(403953/1000000)⟩, ⟨areaIndex (1,4,5),true,(165277/500000)⟩, ⟨areaIndex (1,7,8),true,(171707/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(203209/500000)⟩, ⟨areaIndex (0,4,5),true,(72233/250000)⟩, ⟨areaIndex (0,3,9),true,(79857/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[10],⟨areaIndex (0,2,5),true,(72233/250000)⟩⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,4,5),false,(139279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[106, 114, 33, 136, 52, 17, 8],⟨areaIndex (1,7,8),true,(183487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[107, 115, 34, 137, 16, 8, 45],⟨areaIndex (2,3,8),true,(38203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[108, 116, 35, 138, 29, 21, 7],⟨areaIndex (2,7,8),true,(170937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[109, 117, 36, 139, 143, 122, 38],⟨areaIndex (3,7,8),true,(52931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[110, 118, 37, 140, 17, 122, 47],⟨areaIndex (3,8,9),true,(363983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[110, 130, 134, 28, 14, 11, 125],⟨areaIndex (4,5,7),true,(1621/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[111, 131, 135, 29, 38, 34, 72],⟨areaIndex (5,7,9),false,(20467/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[69, 36, 37, 5, 157, 156, 154],⟨areaIndex (0,1,8),true,(20507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 122, 38, 29, 129, 120, 45],⟨areaIndex (7,8,9),true,(148373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[75, 46, 124, 44, 158, 156, 154],⟨areaIndex (0,1,7),true,(62561/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(62561/500000)⟩, ⟨areaIndex (7,8,9),true,(148373/1000000)⟩, ⟨areaIndex (0,1,8),true,(20507/200000)⟩,
   ⟨areaIndex (5,7,9),false,(20467/40000)⟩, ⟨areaIndex (4,5,7),true,(1621/10000)⟩, ⟨areaIndex (3,8,9),true,(363983/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(52931/500000)⟩, ⟨areaIndex (2,7,8),true,(170937/1000000)⟩, ⟨areaIndex (2,3,8),true,(38203/100000)⟩,
   ⟨areaIndex (1,7,8),true,(183487/1000000)⟩, ⟨areaIndex (2,4,5),false,(139279/200000)⟩, ⟨areaIndex (0,2,5),true,(72233/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[76, 47, 125, 45, 25, 11, 152],⟨areaIndex (0,2,7),true,(244761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[77, 48, 126, 46, 22, 13, 143],⟨areaIndex (1,2,7),true,(258689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[78, 121, 7, 41, 27, 13, 154],⟨areaIndex (0,2,8),true,(110309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[79, 122, 8, 42, 27, 47],⟨areaIndex (0,5,8),true,(109453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[7, 5, 123, 125, 134, 133, 132],⟨areaIndex (3,4,8),true,(63403/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 6, 124, 126, 50, 58],⟨areaIndex (3,5,8),true,(20021/125000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 127],⟨areaIndex (2,3,5),true,(44107/62500)⟩⟩, .regular ⟨.polynomial 0,[13, 128],⟨areaIndex (3,5,9),true,(44107/62500)⟩⟩,
   .regular ⟨.polynomial 37,[7, 158, 143],⟨areaIndex (0,2,3),true,(430761/1000000)⟩⟩, .regular ⟨.polynomial 38,[37, 5, 3],⟨areaIndex (0,3,5),true,(466937/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[156, 6, 134],⟨areaIndex (0,4,5),true,(295453/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 24, 132],⟨areaIndex (0,5,7),true,(72729/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(72729/200000)⟩, ⟨areaIndex (0,4,5),true,(295453/1000000)⟩, ⟨areaIndex (0,3,5),true,(466937/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(430761/1000000)⟩, ⟨areaIndex (3,5,9),true,(44107/62500)⟩, ⟨areaIndex (2,3,5),true,(44107/62500)⟩,
   ⟨areaIndex (3,5,8),true,(20021/125000)⟩, ⟨areaIndex (3,4,8),true,(63403/500000)⟩, ⟨areaIndex (0,5,8),true,(109453/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(110309/500000)⟩, ⟨areaIndex (1,2,7),true,(258689/1000000)⟩, ⟨areaIndex (0,2,7),true,(244761/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 1,[10, 151, 147],⟨areaIndex (1,2,3),true,(444689/1000000)⟩⟩, .regular ⟨.polynomial 40,[134, 132, 14],⟨areaIndex (5,7,9),true,(334373/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[26, 148, 156, 7, 129],⟨areaIndex (2,5,9),true,(149031/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 143, 38, 145, 91],⟨areaIndex (0,3,4),true,(5317/25000)⟩⟩,
   .regular ⟨.polynomial 4,[156, 151, 155, 9, 131],⟨areaIndex (3,5,7),true,(35157/200000)⟩⟩, .regular ⟨.polynomial 41,[28, 9, 7, 2, 89],⟨areaIndex (0,5,9),true,(301533/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 137, 0, 139, 21],⟨areaIndex (0,5,8),true,(1209/10000)⟩⟩, .regular ⟨.polynomial 43,[31, 11, 159, 4, 91],⟨areaIndex (1,5,9),true,(83161/200000)⟩⟩,
   .regular ⟨.polynomial 6,[160, 139, 0, 14, 96],⟨areaIndex (1,5,8),true,(78107/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 140, 6, 15, 97],⟨areaIndex (2,5,8),true,(14213/125000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 141, 14, 143, 25],⟨areaIndex (3,5,8),true,(160217/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 176, 8, 7, 157, 12, 95],⟨areaIndex (0,4,9),true,(373603/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(373603/1000000)⟩, ⟨areaIndex (3,5,8),true,(160217/1000000)⟩, ⟨areaIndex (2,5,8),true,(14213/125000)⟩,
   ⟨areaIndex (1,5,8),true,(78107/500000)⟩, ⟨areaIndex (1,5,9),true,(83161/200000)⟩, ⟨areaIndex (0,5,8),true,(1209/10000)⟩,
   ⟨areaIndex (0,5,9),true,(301533/1000000)⟩, ⟨areaIndex (3,5,7),true,(35157/200000)⟩, ⟨areaIndex (0,3,4),true,(5317/25000)⟩,
   ⟨areaIndex (2,5,9),true,(149031/1000000)⟩, ⟨areaIndex (5,7,9),true,(334373/1000000)⟩, ⟨areaIndex (1,2,3),true,(444689/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[16, 21, 9, 52, 158, 5, 96],⟨areaIndex (0,8,9),true,(108237/500000)⟩⟩, .regular ⟨.polynomial 17,[183, 2, 171, 165, 27, 155, 142],⟨areaIndex (1,4,8),true,(24681/250000)⟩⟩,
   .regular ⟨.polynomial 18,[179, 3, 172, 19, 23, 156, 143],⟨areaIndex (2,4,8),true,(21253/125000)⟩⟩, .regular ⟨.polynomial 19,[173, 19, 2, 157, 3, 4, 144],⟨areaIndex (4,8,9),true,(41363/250000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 150, 13, 157, 162, 32, 104],⟨areaIndex (2,4,7),true,(120139/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 148, 24, 11, 175, 21, 106],⟨areaIndex (0,3,8),true,(205687/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[171, 16, 159, 10, 169, 44, 106],⟨areaIndex (1,4,7),true,(23711/100000)⟩⟩, .regular ⟨.polynomial 51,[22, 17, 21, 162, 42, 156, 103],⟨areaIndex (0,7,9),true,(236307/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 18, 172, 163, 44, 157, 104],⟨areaIndex (1,7,9),true,(267753/1000000)⟩⟩, .regular ⟨.polynomial 22,[183, 1, 158],⟨areaIndex (0,3,9),true,(422307/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[180, 15, 158],⟨areaIndex (0,4,5),true,(3069/10000)⟩⟩, .regular ⟨.polynomial 61,[16, 48, 156],⟨areaIndex (0,5,7),true,(93773/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(93773/250000)⟩, ⟨areaIndex (0,4,5),true,(3069/10000)⟩, ⟨areaIndex (0,3,9),true,(422307/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(267753/1000000)⟩, ⟨areaIndex (0,7,9),true,(236307/1000000)⟩, ⟨areaIndex (1,4,7),true,(23711/100000)⟩,
   ⟨areaIndex (0,3,8),true,(205687/1000000)⟩, ⟨areaIndex (2,4,7),true,(120139/1000000)⟩, ⟨areaIndex (4,8,9),true,(41363/250000)⟩,
   ⟨areaIndex (2,4,8),true,(21253/125000)⟩, ⟨areaIndex (1,4,8),true,(24681/250000)⟩, ⟨areaIndex (0,8,9),true,(108237/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 62,[175, 3, 161],⟨areaIndex (1,3,9),true,(453753/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 16, 161],⟨areaIndex (1,4,5),true,(173969/500000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 47, 159],⟨areaIndex (1,5,7),true,(432701/1000000)⟩⟩, .regular ⟨.polynomial 25,[174, 10, 168],⟨areaIndex (2,3,4),true,(306139/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 18, 164],⟨areaIndex (2,4,5),true,(47091/125000)⟩⟩, .regular ⟨.polynomial 57,[19, 48, 162],⟨areaIndex (2,5,7),true,(377641/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[166, 14, 161],⟨areaIndex (4,5,9),true,(87863/250000)⟩⟩, .support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [13, 95] ⟨areaIndex (0,7,8),true,(16803/100000)⟩,
   .regular ⟨.polynomial 32,[31],⟨areaIndex (1,2,5),true,(444689/1000000)⟩⟩, .regular ⟨.polynomial 33,[10],⟨areaIndex (0,2,5),true,(3069/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[162, 170, 27, 192, 46, 15, 7],⟨areaIndex (1,7,8),true,(97779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[163, 171, 28, 193, 38, 7, 40],⟨areaIndex (2,3,8),true,(77523/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(77523/200000)⟩, ⟨areaIndex (1,7,8),true,(97779/500000)⟩, ⟨areaIndex (0,2,5),true,(3069/10000)⟩,
   ⟨areaIndex (1,2,5),true,(444689/1000000)⟩, ⟨areaIndex (0,7,8),true,(16803/100000)⟩, ⟨areaIndex (4,5,9),true,(87863/250000)⟩,
   ⟨areaIndex (2,5,7),true,(377641/1000000)⟩, ⟨areaIndex (2,4,5),true,(47091/125000)⟩, ⟨areaIndex (2,3,4),true,(306139/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(432701/1000000)⟩, ⟨areaIndex (1,4,5),true,(173969/500000)⟩, ⟨areaIndex (1,3,9),true,(453753/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[164, 172, 29, 194, 47, 19, 6],⟨areaIndex (2,7,8),true,(179533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[165, 173, 30, 195, 199, 178, 32],⟨areaIndex (3,7,8),true,(105867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[166, 174, 31, 196, 18, 172, 36],⟨areaIndex (7,8,9),true,(152791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[166, 186, 190, 49, 13, 10, 181],⟨areaIndex (4,5,7),true,(2581/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[167, 187, 191, 50, 32, 37, 128],⟨areaIndex (5,7,9),false,(125121/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[125, 30, 31, 5, 213, 212, 210],⟨areaIndex (0,1,8),true,(102809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[130, 40, 179, 37, 213, 211, 209],⟨areaIndex (0,1,7),true,(126241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[131, 41, 180, 38, 46, 9, 207],⟨areaIndex (0,2,7),true,(261751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[132, 42, 181, 39, 43, 11, 198],⟨areaIndex (1,2,7),true,(70987/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[4, 6, 176, 178, 21, 39],⟨areaIndex (0,5,8),true,(12573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[5, 7, 177, 179, 19, 38],⟨areaIndex (1,5,8),true,(157669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[6, 8, 178, 180, 189, 188, 187],⟨areaIndex (3,4,8),true,(63781/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(63781/500000)⟩, ⟨areaIndex (1,5,8),true,(157669/1000000)⟩, ⟨areaIndex (0,5,8),true,(12573/100000)⟩,
   ⟨areaIndex (1,2,7),true,(70987/250000)⟩, ⟨areaIndex (0,2,7),true,(261751/1000000)⟩, ⟨areaIndex (0,1,7),true,(126241/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(102809/1000000)⟩, ⟨areaIndex (5,7,9),false,(125121/250000)⟩, ⟨areaIndex (4,5,7),true,(2581/15625)⟩,
   ⟨areaIndex (7,8,9),true,(152791/1000000)⟩, ⟨areaIndex (3,7,8),true,(105867/1000000)⟩, ⟨areaIndex (2,7,8),true,(179533/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 9, 179, 181, 43, 52],⟨areaIndex (3,5,8),true,(163799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[8, 10, 180, 182, 9, 18],⟨areaIndex (4,5,8),true,(96001/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 183],⟨areaIndex (2,3,5),true,(705717/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 184],⟨areaIndex (3,5,9),true,(705717/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 214, 199],⟨areaIndex (0,2,3),true,(447751/1000000)⟩⟩, .regular ⟨.polynomial 38,[35, 7, 4],⟨areaIndex (0,3,5),true,(30951/62500)⟩⟩,
   .regular ⟨.polynomial 39,[8, 22, 187],⟨areaIndex (0,5,7),true,(9669/25000)⟩⟩, .regular ⟨.polynomial 1,[10, 206, 202],⟨areaIndex (1,2,3),true,(117487/250000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 21, 189],⟨areaIndex (1,5,7),true,(446227/1000000)⟩⟩, .regular ⟨.polynomial 64,[7, 41, 188],⟨areaIndex (4,5,9),true,(354453/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[191, 189, 19],⟨areaIndex (5,7,9),true,(338791/1000000)⟩⟩, .regular ⟨.polynomial 3,[26, 205, 213, 8, 186],⟨areaIndex (2,5,9),true,(154161/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(154161/1000000)⟩, ⟨areaIndex (5,7,9),true,(338791/1000000)⟩, ⟨areaIndex (4,5,9),true,(354453/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(446227/1000000)⟩, ⟨areaIndex (1,2,3),true,(117487/250000)⟩, ⟨areaIndex (0,5,7),true,(9669/25000)⟩,
   ⟨areaIndex (0,3,5),true,(30951/62500)⟩, ⟨areaIndex (0,2,3),true,(447751/1000000)⟩, ⟨areaIndex (3,5,9),true,(705717/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(705717/1000000)⟩, ⟨areaIndex (4,5,8),true,(96001/1000000)⟩, ⟨areaIndex (3,5,8),true,(163799/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 59,[6, 200, 38, 202, 148],⟨areaIndex (0,3,4),true,(14089/62500)⟩⟩, .regular ⟨.polynomial 41,[27, 9, 7, 1, 145],⟨areaIndex (0,5,9),true,(322963/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 193, 0, 195, 21],⟨areaIndex (0,5,8),true,(3297/25000)⟩⟩, .regular ⟨.polynomial 43,[30, 11, 215, 3, 147],⟨areaIndex (1,5,9),true,(449013/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[7, 195, 0, 197, 23],⟨areaIndex (1,5,8),true,(166353/1000000)⟩⟩, .regular ⟨.polynomial 8,[14, 196, 5, 16, 153],⟨areaIndex (2,5,8),true,(5773/50000)⟩⟩,
   .regular ⟨.polynomial 9,[61, 197, 14, 199, 25],⟨areaIndex (3,5,8),true,(819/5000)⟩⟩, .regular ⟨.polynomial 66,[27, 198, 9, 200, 26],⟨areaIndex (4,5,8),true,(96559/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[238, 1, 226, 220, 26, 210, 197],⟨areaIndex (1,4,8),true,(99287/1000000)⟩⟩, .regular ⟨.polynomial 48,[18, 203, 9, 210, 215, 29, 157],⟨areaIndex (2,4,7),true,(12111/100000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 2, 19, 1, 37, 22, 196],⟨areaIndex (2,4,8),true,(4347/25000)⟩⟩, .regular ⟨.polynomial 68,[19, 2, 7, 23, 46, 3, 197],⟨areaIndex (4,8,9),true,(86429/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(86429/500000)⟩, ⟨areaIndex (2,4,8),true,(4347/25000)⟩, ⟨areaIndex (2,4,7),true,(12111/100000)⟩,
   ⟨areaIndex (1,4,8),true,(99287/1000000)⟩, ⟨areaIndex (4,5,8),true,(96559/1000000)⟩, ⟨areaIndex (3,5,8),true,(819/5000)⟩,
   ⟨areaIndex (2,5,8),true,(5773/50000)⟩, ⟨areaIndex (1,5,8),true,(166353/1000000)⟩, ⟨areaIndex (1,5,9),true,(449013/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3297/25000)⟩, ⟨areaIndex (0,5,9),true,(322963/1000000)⟩, ⟨areaIndex (0,3,4),true,(14089/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[11, 203, 24, 10, 230, 20, 161],⟨areaIndex (0,3,8),true,(212587/1000000)⟩⟩, .regular ⟨.polynomial 50,[226, 14, 214, 9, 224, 15, 161],⟨areaIndex (1,4,7),true,(243843/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 15, 20, 217, 40, 211, 158],⟨areaIndex (0,7,9),true,(249493/1000000)⟩⟩, .regular ⟨.polynomial 60,[19, 16, 227, 218, 42, 212, 159],⟨areaIndex (1,7,9),true,(141639/500000)⟩⟩,
   .regular ⟨.polynomial 22,[238, 1, 213],⟨areaIndex (0,3,9),true,(435493/1000000)⟩⟩, .regular ⟨.polynomial 54,[235, 14, 9],⟨areaIndex (0,4,5),true,(321439/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[15, 46, 211],⟨areaIndex (0,5,7),true,(39291/100000)⟩⟩, .regular ⟨.polynomial 62,[230, 3, 216],⟨areaIndex (1,3,9),true,(234639/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 15, 12],⟨areaIndex (1,4,5),true,(362199/1000000)⟩⟩, .regular ⟨.polynomial 56,[16, 46, 214],⟨areaIndex (1,5,7),true,(454911/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[229, 12, 223],⟨areaIndex (2,3,4),true,(30711/100000)⟩⟩, .regular ⟨.polynomial 26,[12, 17, 15],⟨areaIndex (2,4,5),true,(385899/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(385899/1000000)⟩, ⟨areaIndex (2,3,4),true,(30711/100000)⟩, ⟨areaIndex (1,5,7),true,(454911/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(362199/1000000)⟩, ⟨areaIndex (1,3,9),true,(234639/500000)⟩, ⟨areaIndex (0,5,7),true,(39291/100000)⟩,
   ⟨areaIndex (0,4,5),true,(321439/1000000)⟩, ⟨areaIndex (0,3,9),true,(435493/1000000)⟩, ⟨areaIndex (1,7,9),true,(141639/500000)⟩,
   ⟨areaIndex (0,7,9),true,(249493/1000000)⟩, ⟨areaIndex (1,4,7),true,(243843/1000000)⟩, ⟨areaIndex (0,3,8),true,(212587/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 57,[18, 47, 217],⟨areaIndex (2,5,7),true,(387993/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 13, 216],⟨areaIndex (4,5,9),true,(362417/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [13, 150] ⟨areaIndex (0,7,8),true,(173667/1000000)⟩, .regular ⟨.polynomial 32,[31],⟨areaIndex (1,2,5),true,(117487/250000)⟩⟩,
   .regular ⟨.polynomial 33,[10],⟨areaIndex (0,2,5),true,(321439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[217, 21, 26, 247, 260, 242, 241],⟨areaIndex (1,3,8),true,(69337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[218, 22, 27, 248, 47, 16, 8],⟨areaIndex (1,7,8),true,(12703/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[219, 23, 28, 249, 38, 8, 40],⟨areaIndex (2,3,8),true,(391763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[220, 24, 29, 250, 48, 22, 7],⟨areaIndex (2,7,8),true,(185289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[221, 25, 30, 251, 18, 227, 34],⟨areaIndex (7,8,9),true,(78229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[221, 241, 245, 49, 13, 10, 236],⟨areaIndex (4,5,7),true,(42081/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[222, 242, 246, 50, 31, 35, 183],⟨areaIndex (5,7,9),false,(495347/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(495347/1000000)⟩, ⟨areaIndex (4,5,7),true,(42081/250000)⟩, ⟨areaIndex (7,8,9),true,(78229/500000)⟩,
   ⟨areaIndex (2,7,8),true,(185289/1000000)⟩, ⟨areaIndex (2,3,8),true,(391763/1000000)⟩, ⟨areaIndex (1,7,8),true,(12703/62500)⟩,
   ⟨areaIndex (1,3,8),true,(69337/250000)⟩, ⟨areaIndex (0,2,5),true,(321439/1000000)⟩, ⟨areaIndex (1,2,5),true,(117487/250000)⟩,
   ⟨areaIndex (0,7,8),true,(173667/1000000)⟩, ⟨areaIndex (4,5,9),true,(362417/1000000)⟩, ⟨areaIndex (2,5,7),true,(387993/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[180, 29, 30, 4, 268, 267, 265],⟨areaIndex (0,1,8),true,(102961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[185, 38, 234, 92, 268, 266, 264],⟨areaIndex (0,1,7),true,(3167/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[186, 39, 235, 93, 45, 9, 262],⟨areaIndex (0,2,7),true,(136339/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[187, 40, 236, 94, 43, 11, 253],⟨areaIndex (1,2,7),true,(149889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[4, 6, 231, 233, 21, 38],⟨areaIndex (0,5,8),true,(134403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[5, 7, 232, 234, 19, 37],⟨areaIndex (1,5,8),true,(169709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[6, 8, 233, 235, 244, 243, 242],⟨areaIndex (3,4,8),true,(1599/12500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 9, 234, 236, 98, 51],⟨areaIndex (3,5,8),true,(165499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[8, 10, 235, 237, 9, 18],⟨areaIndex (4,5,8),true,(19929/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 267, 252],⟨areaIndex (0,2,3),true,(229339/500000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 5, 2],⟨areaIndex (0,3,5),true,(512489/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 20, 240],⟨areaIndex (0,5,7),true,(40107/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(40107/100000)⟩, ⟨areaIndex (0,3,5),true,(512489/1000000)⟩, ⟨areaIndex (0,2,3),true,(229339/500000)⟩,
   ⟨areaIndex (4,5,8),true,(19929/200000)⟩, ⟨areaIndex (3,5,8),true,(165499/1000000)⟩, ⟨areaIndex (3,4,8),true,(1599/12500)⟩,
   ⟨areaIndex (1,5,8),true,(169709/1000000)⟩, ⟨areaIndex (0,5,8),true,(134403/1000000)⟩, ⟨areaIndex (1,2,7),true,(149889/500000)⟩,
   ⟨areaIndex (0,2,7),true,(136339/500000)⟩, ⟨areaIndex (0,1,7),true,(3167/25000)⟩, ⟨areaIndex (0,1,8),true,(102961/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 1,[8, 259, 255],⟨areaIndex (1,2,3),true,(242889/500000)⟩⟩, .regular ⟨.polynomial 69,[19, 7, 5],⟨areaIndex (1,3,5),true,(153139/250000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 19, 243],⟨areaIndex (1,5,7),true,(465957/1000000)⟩⟩, .regular ⟨.polynomial 70,[45, 18, 244],⟨areaIndex (2,5,7),true,(393749/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[7, 40, 243],⟨areaIndex (4,5,9),true,(365503/1000000)⟩⟩, .regular ⟨.polynomial 40,[246, 244, 19],⟨areaIndex (5,7,9),true,(171229/500000)⟩⟩,
   .regular ⟨.polynomial 71,[26, 257, 268, 2, 232],⟨areaIndex (2,5,9),true,(158117/1000000)⟩⟩, .regular ⟨.polynomial 59,[8, 255, 38, 257, 203],⟨areaIndex (0,3,4),true,(14569/62500)⟩⟩,
   .regular ⟨.polynomial 4,[6, 263, 267, 65, 243],⟨areaIndex (3,5,7),true,(11041/62500)⟩⟩, .regular ⟨.polynomial 41,[28, 65, 10, 2, 201],⟨areaIndex (0,5,9),true,(169723/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 249, 0, 251, 22],⟨areaIndex (0,5,8),true,(139029/1000000)⟩⟩, .regular ⟨.polynomial 43,[31, 67, 9, 4, 203],⟨areaIndex (1,5,9),true,(472443/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(472443/1000000)⟩, ⟨areaIndex (0,5,8),true,(139029/1000000)⟩, ⟨areaIndex (0,5,9),true,(169723/500000)⟩,
   ⟨areaIndex (3,5,7),true,(11041/62500)⟩, ⟨areaIndex (0,3,4),true,(14569/62500)⟩, ⟨areaIndex (2,5,9),true,(158117/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(171229/500000)⟩, ⟨areaIndex (4,5,9),true,(365503/1000000)⟩, ⟨areaIndex (2,5,7),true,(393749/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(465957/1000000)⟩, ⟨areaIndex (1,3,5),true,(153139/250000)⟩, ⟨areaIndex (1,2,3),true,(242889/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 65,[9, 251, 0, 253, 24],⟨areaIndex (1,5,8),true,(176181/1000000)⟩⟩, .regular ⟨.polynomial 8,[70, 252, 6, 17, 209],⟨areaIndex (2,5,8),true,(933/8000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 253, 70, 255, 26],⟨areaIndex (3,5,8),true,(165663/1000000)⟩⟩, .regular ⟨.polynomial 66,[28, 254, 10, 256, 27],⟨areaIndex (4,5,8),true,(1566/15625)⟩⟩,
   .regular ⟨.polynomial 72,[270, 11, 9, 264, 212],⟨areaIndex (2,4,9),true,(24807/250000)⟩⟩, .regular ⟨.polynomial 73,[259, 16, 268, 278, 0, 276, 250],⟨areaIndex (2,4,7),true,(30749/250000)⟩⟩,
   .regular ⟨.polynomial 17,[296, 3, 284, 16, 29, 268, 255],⟨areaIndex (1,4,8),true,(50133/500000)⟩⟩, .regular ⟨.polynomial 67,[18, 3, 76, 0, 39, 24, 253],⟨areaIndex (2,4,8),true,(5667/31250)⟩⟩,
   .regular ⟨.polynomial 68,[76, 1, 8, 25, 48, 4, 254],⟨areaIndex (4,8,9),true,(44999/250000)⟩⟩, .regular ⟨.polynomial 49,[13, 260, 26, 11, 287, 77, 218],⟨areaIndex (0,3,8),true,(8699/40000)⟩⟩,
   .regular ⟨.polynomial 50,[283, 16, 271, 10, 281, 17, 218],⟨areaIndex (1,4,7),true,(31191/125000)⟩⟩, .regular ⟨.polynomial 51,[25, 17, 24, 274, 42, 268, 215],⟨areaIndex (0,7,9),true,(258691/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(258691/1000000)⟩, ⟨areaIndex (1,4,7),true,(31191/125000)⟩, ⟨areaIndex (0,3,8),true,(8699/40000)⟩,
   ⟨areaIndex (4,8,9),true,(44999/250000)⟩, ⟨areaIndex (2,4,8),true,(5667/31250)⟩, ⟨areaIndex (1,4,8),true,(50133/500000)⟩,
   ⟨areaIndex (2,4,7),true,(30749/250000)⟩, ⟨areaIndex (2,4,9),true,(24807/250000)⟩, ⟨areaIndex (4,5,8),true,(1566/15625)⟩,
   ⟨areaIndex (3,5,8),true,(165663/1000000)⟩, ⟨areaIndex (2,5,8),true,(933/8000)⟩, ⟨areaIndex (1,5,8),true,(176181/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 60,[23, 18, 22, 275, 44, 269, 216],⟨areaIndex (1,7,9),true,(294411/1000000)⟩⟩, .regular ⟨.polynomial 22,[295, 1, 270],⟨areaIndex (0,3,9),true,(444691/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[292, 15, 10],⟨areaIndex (0,4,5),true,(332253/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 48, 268],⟨areaIndex (0,5,7),true,(6339/15625)⟩⟩,
   .regular ⟨.polynomial 74,[46, 15, 13],⟨areaIndex (1,3,5),true,(77399/125000)⟩⟩, .regular ⟨.polynomial 62,[288, 4, 274],⟨areaIndex (1,3,9),true,(480411/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 17, 14],⟨areaIndex (1,4,5),true,(376671/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 48, 272],⟨areaIndex (1,5,7),true,(472429/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[287, 14, 281],⟨areaIndex (2,3,4),true,(77249/250000)⟩⟩, .regular ⟨.polynomial 26,[13, 19, 17],⟨areaIndex (2,4,5),true,(398193/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 49, 275],⟨areaIndex (2,5,7),true,(197457/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 14, 274],⟨areaIndex (4,5,9),true,(18661/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(18661/50000)⟩, ⟨areaIndex (2,5,7),true,(197457/500000)⟩, ⟨areaIndex (2,4,5),true,(398193/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(77249/250000)⟩, ⟨areaIndex (1,5,7),true,(472429/1000000)⟩, ⟨areaIndex (1,4,5),true,(376671/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(480411/1000000)⟩, ⟨areaIndex (1,3,5),true,(77399/125000)⟩, ⟨areaIndex (0,5,7),true,(6339/15625)⟩,
   ⟨areaIndex (0,4,5),true,(332253/1000000)⟩, ⟨areaIndex (0,3,9),true,(444691/1000000)⟩, ⟨areaIndex (1,7,9),true,(294411/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [14, 208] ⟨areaIndex (0,7,8),true,(8883/50000)⟩, .regular ⟨.polynomial 32,[36],⟨areaIndex (1,2,5),true,(242889/500000)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (0,2,5),true,(332253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[275, 23, 28, 305, 318, 300, 10],⟨areaIndex (1,3,8),true,(70369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[276, 24, 29, 306, 50, 17, 8],⟨areaIndex (1,7,8),true,(41793/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[277, 25, 30, 307, 43, 8, 98],⟨areaIndex (2,3,8),true,(98933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[278, 26, 31, 308, 51, 24, 7],⟨areaIndex (2,7,8),true,(190333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[279, 27, 32, 309, 313, 292, 34],⟨areaIndex (3,7,8),true,(53001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[280, 28, 33, 310, 18, 292, 100],⟨areaIndex (3,8,9),true,(373079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[281, 29, 34, 311, 21, 287, 39],⟨areaIndex (7,8,9),true,(19941/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[281, 301, 305, 54, 17, 103],⟨areaIndex (3,5,7),true,(35509/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[282, 302, 306, 55, 16, 13, 297],⟨areaIndex (4,5,7),true,(171911/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(171911/1000000)⟩, ⟨areaIndex (3,5,7),true,(35509/200000)⟩, ⟨areaIndex (7,8,9),true,(19941/125000)⟩,
   ⟨areaIndex (3,8,9),true,(373079/1000000)⟩, ⟨areaIndex (3,7,8),true,(53001/500000)⟩, ⟨areaIndex (2,7,8),true,(190333/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(98933/250000)⟩, ⟨areaIndex (1,7,8),true,(41793/200000)⟩, ⟨areaIndex (1,3,8),true,(70369/250000)⟩,
   ⟨areaIndex (0,2,5),true,(332253/1000000)⟩, ⟨areaIndex (1,2,5),true,(242889/500000)⟩, ⟨areaIndex (0,7,8),true,(8883/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[283, 303, 307, 56, 36, 41, 244],⟨areaIndex (5,7,9),false,(491677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[241, 2, 14, 304, 329, 328, 326],⟨areaIndex (0,1,7),true,(127071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[242, 35, 36, 8, 330, 329, 327],⟨areaIndex (0,1,8),true,(103061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[247, 45, 296, 4, 53, 12, 323],⟨areaIndex (0,2,7),true,(140181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[248, 46, 297, 5, 51, 14, 314],⟨areaIndex (1,2,7),true,(310291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[249, 292, 8, 38, 110, 46],⟨areaIndex (2,5,8),true,(116657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[5, 8, 293, 295, 26, 44],⟨areaIndex (0,5,8),true,(70471/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[6, 9, 294, 296, 23, 43],⟨areaIndex (1,5,8),true,(178721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[7, 10, 295, 297, 306, 305, 304],⟨areaIndex (3,4,8),true,(128181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 11, 296, 298, 10, 113],⟨areaIndex (3,5,8),true,(167067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[9, 12, 297, 299, 10, 22],⟨areaIndex (4,5,8),true,(10311/100000)⟩⟩, .regular ⟨.polynomial 36,[15, 300],⟨areaIndex (2,3,5),true,(176463/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(176463/250000)⟩, ⟨areaIndex (4,5,8),true,(10311/100000)⟩, ⟨areaIndex (3,5,8),true,(167067/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(128181/1000000)⟩, ⟨areaIndex (1,5,8),true,(178721/1000000)⟩, ⟨areaIndex (0,5,8),true,(70471/500000)⟩,
   ⟨areaIndex (2,5,8),true,(116657/1000000)⟩, ⟨areaIndex (1,2,7),true,(310291/1000000)⟩, ⟨areaIndex (0,2,7),true,(140181/500000)⟩,
   ⟨areaIndex (0,1,8),true,(103061/1000000)⟩, ⟨areaIndex (0,1,7),true,(127071/1000000)⟩, ⟨areaIndex (5,7,9),false,(491677/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 0,[16, 301],⟨areaIndex (3,5,9),true,(176463/250000)⟩⟩, .regular ⟨.polynomial 37,[9, 331, 316],⟨areaIndex (0,2,3),true,(233181/500000)⟩⟩,
   .regular ⟨.polynomial 38,[40, 7, 4],⟨areaIndex (0,3,5),true,(131371/250000)⟩⟩, .regular ⟨.polynomial 39,[8, 26, 304],⟨areaIndex (0,5,7),true,(205801/500000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 323, 319],⟨areaIndex (1,2,3),true,(496291/1000000)⟩⟩, .regular ⟨.polynomial 69,[25, 9, 7],⟨areaIndex (1,3,5),true,(9801/15625)⟩⟩,
   .regular ⟨.polynomial 63,[10, 25, 307],⟨areaIndex (1,5,7),true,(240343/500000)⟩⟩, .regular ⟨.polynomial 70,[13, 24, 308],⟨areaIndex (2,5,7),true,(39999/100000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 47, 307],⟨areaIndex (4,5,9),true,(188053/500000)⟩⟩, .regular ⟨.polynomial 40,[310, 308, 23],⟨areaIndex (5,7,9),true,(43191/125000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 321, 332, 2, 296],⟨areaIndex (2,5,9),true,(81079/500000)⟩⟩, .regular ⟨.polynomial 59,[8, 319, 45, 321, 267],⟨areaIndex (0,3,4),true,(238797/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(238797/1000000)⟩, ⟨areaIndex (2,5,9),true,(81079/500000)⟩, ⟨areaIndex (5,7,9),true,(43191/125000)⟩,
   ⟨areaIndex (4,5,9),true,(188053/500000)⟩, ⟨areaIndex (2,5,7),true,(39999/100000)⟩, ⟨areaIndex (1,5,7),true,(240343/500000)⟩,
   ⟨areaIndex (1,3,5),true,(9801/15625)⟩, ⟨areaIndex (1,2,3),true,(496291/1000000)⟩, ⟨areaIndex (0,5,7),true,(205801/500000)⟩,
   ⟨areaIndex (0,3,5),true,(131371/250000)⟩, ⟨areaIndex (0,2,3),true,(233181/500000)⟩, ⟨areaIndex (3,5,9),true,(176463/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[6, 327, 331, 12, 307],⟨areaIndex (3,5,7),true,(35729/200000)⟩⟩, .regular ⟨.polynomial 41,[34, 12, 10, 2, 265],⟨areaIndex (0,5,9),true,(88129/250000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 313, 0, 315, 25],⟨areaIndex (0,5,8),true,(144531/1000000)⟩⟩, .regular ⟨.polynomial 43,[37, 14, 9, 4, 267],⟨areaIndex (1,5,9),true,(490191/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 315, 0, 317, 27],⟨areaIndex (1,5,8),true,(183639/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 316, 6, 19, 273],⟨areaIndex (2,5,8),true,(117813/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 317, 17, 319, 29],⟨areaIndex (3,5,8),true,(167301/1000000)⟩⟩, .regular ⟨.polynomial 66,[31, 318, 10, 320, 30],⟨areaIndex (4,5,8),true,(12957/125000)⟩⟩,
   .regular ⟨.polynomial 72,[334, 11, 9, 328, 276],⟨areaIndex (2,4,9),true,(101913/1000000)⟩⟩, .regular ⟨.polynomial 73,[323, 16, 332, 342, 0, 340, 314],⟨areaIndex (2,4,7),true,(124739/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[360, 3, 348, 16, 31, 332, 319],⟨areaIndex (1,4,8),true,(4083/40000)⟩⟩, .regular ⟨.polynomial 67,[18, 3, 23, 0, 45, 26, 317],⟨areaIndex (2,4,8),true,(46901/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(46901/250000)⟩, ⟨areaIndex (1,4,8),true,(4083/40000)⟩, ⟨areaIndex (2,4,7),true,(124739/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(101913/1000000)⟩, ⟨areaIndex (4,5,8),true,(12957/125000)⟩, ⟨areaIndex (3,5,8),true,(167301/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(117813/1000000)⟩, ⟨areaIndex (1,5,8),true,(183639/1000000)⟩, ⟨areaIndex (1,5,9),true,(490191/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(144531/1000000)⟩, ⟨areaIndex (0,5,9),true,(88129/250000)⟩, ⟨areaIndex (3,5,7),true,(35729/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 68,[23, 1, 8, 27, 54, 4, 318],⟨areaIndex (4,8,9),true,(186513/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 324, 28, 11, 351, 24, 282],⟨areaIndex (0,3,8),true,(22131/100000)⟩⟩,
   .regular ⟨.polynomial 50,[347, 16, 335, 10, 345, 17, 282],⟨areaIndex (1,4,7),true,(63557/250000)⟩⟩, .regular ⟨.polynomial 51,[25, 17, 24, 338, 48, 332, 279],⟨areaIndex (0,7,9),true,(66403/250000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 18, 22, 339, 50, 333, 280],⟨areaIndex (1,7,9),true,(37899/125000)⟩⟩, .regular ⟨.polynomial 22,[359, 1, 334],⟨areaIndex (0,3,9),true,(112903/250000)⟩⟩,
   .regular ⟨.polynomial 54,[356, 15, 10],⟨areaIndex (0,4,5),true,(341187/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 54, 332],⟨areaIndex (0,5,7),true,(415191/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[52, 15, 13],⟨areaIndex (1,3,5),true,(19763/31250)⟩⟩, .regular ⟨.polynomial 62,[352, 4, 338],⟨areaIndex (1,3,9),true,(61149/125000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 17, 14],⟨areaIndex (1,4,5),true,(38937/100000)⟩⟩, .regular ⟨.polynomial 56,[18, 54, 336],⟨areaIndex (1,5,7),true,(121401/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(121401/250000)⟩, ⟨areaIndex (1,4,5),true,(38937/100000)⟩, ⟨areaIndex (1,3,9),true,(61149/125000)⟩,
   ⟨areaIndex (1,3,5),true,(19763/31250)⟩, ⟨areaIndex (0,5,7),true,(415191/1000000)⟩, ⟨areaIndex (0,4,5),true,(341187/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(112903/250000)⟩, ⟨areaIndex (1,7,9),true,(37899/125000)⟩, ⟨areaIndex (0,7,9),true,(66403/250000)⟩,
   ⟨areaIndex (1,4,7),true,(63557/250000)⟩, ⟨areaIndex (0,3,8),true,(22131/100000)⟩, ⟨areaIndex (4,8,9),true,(186513/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[351, 14, 345],⟨areaIndex (2,3,4),true,(310739/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 19, 17],⟨areaIndex (2,4,5),true,(409073/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 55, 339],⟨areaIndex (2,5,7),true,(200573/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 14, 338],⟨areaIndex (4,5,9),true,(383169/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [14, 272] ⟨areaIndex (0,7,8),true,(180793/1000000)⟩, .regular ⟨.polynomial 32,[36],⟨areaIndex (1,2,5),true,(496291/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (0,2,5),true,(341187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[339, 23, 28, 369, 382, 364, 10],⟨areaIndex (1,3,8),true,(285139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[340, 24, 29, 370, 54, 17, 8],⟨areaIndex (1,7,8),true,(106757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[341, 25, 30, 371, 43, 8, 45],⟨areaIndex (2,3,8),true,(49889/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[342, 26, 31, 372, 54, 24, 7],⟨areaIndex (2,7,8),true,(97331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[343, 27, 32, 373, 377, 356, 34],⟨areaIndex (3,7,8),true,(13289/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(13289/125000)⟩, ⟨areaIndex (2,7,8),true,(97331/500000)⟩, ⟨areaIndex (2,3,8),true,(49889/125000)⟩,
   ⟨areaIndex (1,7,8),true,(106757/500000)⟩, ⟨areaIndex (1,3,8),true,(285139/1000000)⟩, ⟨areaIndex (0,2,5),true,(341187/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(496291/1000000)⟩, ⟨areaIndex (0,7,8),true,(180793/1000000)⟩, ⟨areaIndex (4,5,9),true,(383169/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(200573/500000)⟩, ⟨areaIndex (2,4,5),true,(409073/1000000)⟩, ⟨areaIndex (2,3,4),true,(310739/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[344, 28, 33, 374, 18, 356, 47],⟨areaIndex (3,8,9),true,(1501/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[344, 364, 368, 56, 16, 49],⟨areaIndex (3,5,7),true,(35867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[345, 365, 369, 57, 15, 12, 360],⟨areaIndex (4,5,7),true,(17507/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[346, 366, 370, 58, 35, 40, 307],⟨areaIndex (5,7,9),false,(488757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[344, 32, 35, 29, 23, 354, 42],⟨areaIndex (7,8,9),true,(81483/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[305, 3, 14, 368, 393, 392, 390],⟨areaIndex (0,1,7),true,(15951/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[306, 35, 36, 8, 394, 393, 391],⟨areaIndex (0,1,8),true,(25791/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[311, 45, 360, 5, 53, 12, 387],⟨areaIndex (0,2,7),true,(286217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[312, 46, 361, 6, 51, 14, 378],⟨areaIndex (1,2,7),true,(3971/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[313, 356, 8, 38, 57, 46],⟨areaIndex (2,5,8),true,(117861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[6, 5, 357, 359, 26, 44],⟨areaIndex (0,5,8),true,(73039/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[7, 6, 358, 360, 23, 43],⟨areaIndex (1,5,8),true,(23209/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(23209/125000)⟩, ⟨areaIndex (0,5,8),true,(73039/500000)⟩, ⟨areaIndex (2,5,8),true,(117861/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3971/12500)⟩, ⟨areaIndex (0,2,7),true,(286217/1000000)⟩, ⟨areaIndex (0,1,8),true,(25791/250000)⟩,
   ⟨areaIndex (0,1,7),true,(15951/125000)⟩, ⟨areaIndex (7,8,9),true,(81483/500000)⟩, ⟨areaIndex (5,7,9),false,(488757/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(17507/100000)⟩, ⟨areaIndex (3,5,7),true,(35867/200000)⟩, ⟨areaIndex (3,8,9),true,(1501/4000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 7, 359, 361, 370, 369, 368],⟨areaIndex (3,4,8),true,(128391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 8, 360, 362, 11, 60],⟨areaIndex (3,5,8),true,(10527/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[10, 9, 361, 363, 11, 22],⟨areaIndex (4,5,8),true,(5311/50000)⟩⟩, .regular ⟨.polynomial 36,[15, 364],⟨areaIndex (2,3,5),true,(353081/500000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 365],⟨areaIndex (3,5,9),true,(353081/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 395, 380],⟨areaIndex (0,2,3),true,(472217/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[40, 7, 4],⟨areaIndex (0,3,5),true,(26791/50000)⟩⟩, .regular ⟨.polynomial 39,[8, 26, 368],⟨areaIndex (0,5,7),true,(419871/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 387, 383],⟨areaIndex (1,2,3),true,(1574/3125)⟩⟩, .regular ⟨.polynomial 69,[25, 9, 7],⟨areaIndex (1,3,5),true,(639243/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 25, 371],⟨areaIndex (1,5,7),true,(246093/500000)⟩⟩, .regular ⟨.polynomial 70,[13, 24, 372],⟨areaIndex (2,5,7),true,(405523/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(405523/1000000)⟩, ⟨areaIndex (1,5,7),true,(246093/500000)⟩, ⟨areaIndex (1,3,5),true,(639243/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(1574/3125)⟩, ⟨areaIndex (0,5,7),true,(419871/1000000)⟩, ⟨areaIndex (0,3,5),true,(26791/50000)⟩,
   ⟨areaIndex (0,2,3),true,(472217/1000000)⟩, ⟨areaIndex (3,5,9),true,(353081/500000)⟩, ⟨areaIndex (2,3,5),true,(353081/500000)⟩,
   ⟨areaIndex (4,5,8),true,(5311/50000)⟩, ⟨areaIndex (3,5,8),true,(10527/62500)⟩, ⟨areaIndex (3,4,8),true,(128391/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 64,[9, 47, 371],⟨areaIndex (4,5,9),true,(385733/1000000)⟩⟩, .regular ⟨.polynomial 40,[374, 372, 20],⟨areaIndex (5,7,9),true,(174483/500000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 385, 396, 2, 360],⟨areaIndex (2,5,9),true,(33019/200000)⟩⟩, .regular ⟨.polynomial 59,[8, 383, 45, 385, 331],⟨areaIndex (0,3,4),true,(121639/500000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 391, 395, 12, 371],⟨areaIndex (3,5,7),true,(45073/250000)⟩⟩, .regular ⟨.polynomial 41,[34, 12, 10, 2, 329],⟨areaIndex (0,5,9),true,(363169/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 377, 0, 379, 26],⟨areaIndex (0,5,8),true,(29799/200000)⟩⟩, .regular ⟨.polynomial 43,[37, 14, 9, 4, 331],⟨areaIndex (1,5,9),true,(502753/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 379, 0, 381, 28],⟨areaIndex (1,5,8),true,(37863/200000)⟩⟩, .regular ⟨.polynomial 8,[17, 380, 6, 19, 337],⟨areaIndex (2,5,8),true,(118759/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 381, 17, 383, 30],⟨areaIndex (3,5,8),true,(168673/1000000)⟩⟩, .regular ⟨.polynomial 66,[32, 382, 10, 384, 31],⟨areaIndex (4,5,8),true,(26677/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(26677/250000)⟩, ⟨areaIndex (3,5,8),true,(168673/1000000)⟩, ⟨areaIndex (2,5,8),true,(118759/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(37863/200000)⟩, ⟨areaIndex (1,5,9),true,(502753/1000000)⟩, ⟨areaIndex (0,5,8),true,(29799/200000)⟩,
   ⟨areaIndex (0,5,9),true,(363169/1000000)⟩, ⟨areaIndex (3,5,7),true,(45073/250000)⟩, ⟨areaIndex (0,3,4),true,(121639/500000)⟩,
   ⟨areaIndex (2,5,9),true,(33019/200000)⟩, ⟨areaIndex (5,7,9),true,(174483/500000)⟩, ⟨areaIndex (4,5,9),true,(385733/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 75,[9, 386, 395, 11, 32],⟨areaIndex (2,4,9),true,(10481/100000)⟩⟩, .regular ⟨.polynomial 73,[387, 16, 396, 406, 0, 404, 378],⟨areaIndex (2,4,7),true,(63049/500000)⟩⟩,
   .regular ⟨.polynomial 17,[424, 3, 412, 16, 31, 396, 383],⟨areaIndex (1,4,8),true,(25889/250000)⟩⟩, .regular ⟨.polynomial 67,[18, 3, 23, 0, 45, 26, 381],⟨areaIndex (2,4,8),true,(38497/200000)⟩⟩,
   .regular ⟨.polynomial 68,[23, 1, 8, 27, 54, 4, 382],⟨areaIndex (4,8,9),true,(191761/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 388, 28, 11, 415, 24, 346],⟨areaIndex (0,3,8),true,(4489/20000)⟩⟩,
   .regular ⟨.polynomial 50,[411, 16, 399, 10, 409, 17, 346],⟨areaIndex (1,4,7),true,(6459/25000)⟩⟩, .regular ⟨.polynomial 51,[25, 17, 24, 402, 48, 396, 343],⟨areaIndex (0,7,9),true,(33951/125000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 18, 22, 403, 50, 397, 344],⟨areaIndex (1,7,9),true,(155111/500000)⟩⟩, .regular ⟨.polynomial 22,[423, 1, 398],⟨areaIndex (0,3,9),true,(57201/125000)⟩⟩,
   .regular ⟨.polynomial 54,[420, 15, 10],⟨areaIndex (0,4,5),true,(348703/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 54, 396],⟨areaIndex (0,5,7),true,(105697/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(105697/250000)⟩, ⟨areaIndex (0,4,5),true,(348703/1000000)⟩, ⟨areaIndex (0,3,9),true,(57201/125000)⟩,
   ⟨areaIndex (1,7,9),true,(155111/500000)⟩, ⟨areaIndex (0,7,9),true,(33951/125000)⟩, ⟨areaIndex (1,4,7),true,(6459/25000)⟩,
   ⟨areaIndex (0,3,8),true,(4489/20000)⟩, ⟨areaIndex (4,8,9),true,(191761/1000000)⟩, ⟨areaIndex (2,4,8),true,(38497/200000)⟩,
   ⟨areaIndex (1,4,8),true,(25889/250000)⟩, ⟨areaIndex (2,4,7),true,(63049/500000)⟩, ⟨areaIndex (2,4,9),true,(10481/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 74,[52, 15, 13],⟨areaIndex (1,3,5),true,(643127/1000000)⟩⟩, .regular ⟨.polynomial 62,[416, 4, 402],⟨areaIndex (1,3,9),true,(248111/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 17, 14],⟨areaIndex (1,4,5),true,(399579/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 54, 400],⟨areaIndex (1,5,7),true,(495829/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[415, 14, 409],⟨areaIndex (2,3,4),true,(156049/500000)⟩⟩, .regular ⟨.polynomial 26,[13, 19, 17],⟨areaIndex (2,4,5),true,(13061/31250)⟩⟩,
   .regular ⟨.polynomial 57,[20, 55, 403],⟨areaIndex (2,5,7),true,(406421/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 14, 402],⟨areaIndex (4,5,9),true,(391469/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [14, 336] ⟨areaIndex (0,7,8),true,(91679/500000)⟩, .regular ⟨.polynomial 32,[36],⟨areaIndex (1,2,5),true,(1574/3125)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (0,2,5),true,(348703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[403, 23, 28, 433, 446, 428, 10],⟨areaIndex (1,3,8),true,(288107/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(288107/1000000)⟩, ⟨areaIndex (0,2,5),true,(348703/1000000)⟩, ⟨areaIndex (1,2,5),true,(1574/3125)⟩,
   ⟨areaIndex (0,7,8),true,(91679/500000)⟩, ⟨areaIndex (4,5,9),true,(391469/1000000)⟩, ⟨areaIndex (2,5,7),true,(406421/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(13061/31250)⟩, ⟨areaIndex (2,3,4),true,(156049/500000)⟩, ⟨areaIndex (1,5,7),true,(495829/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(399579/1000000)⟩, ⟨areaIndex (1,3,9),true,(248111/500000)⟩, ⟨areaIndex (1,3,5),true,(643127/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[404, 24, 29, 434, 54, 17, 8],⟨areaIndex (1,7,8),true,(217401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[405, 25, 30, 435, 439, 418, 32],⟨areaIndex (3,7,8),true,(13321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[405, 425, 429, 53, 13, 46],⟨areaIndex (3,5,7),true,(45203/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[406, 426, 430, 54, 12, 9, 421],⟨areaIndex (4,5,7),true,(44407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[407, 427, 431, 55, 32, 37, 368],⟨areaIndex (5,7,9),false,(12167/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[405, 29, 32, 26, 44, 12, 49],⟨areaIndex (2,3,8),true,(402197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[406, 30, 33, 27, 57, 28, 11],⟨areaIndex (2,7,8),true,(198871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[407, 31, 34, 28, 17, 423, 50],⟨areaIndex (3,8,9),true,(75633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[408, 32, 35, 29, 23, 418, 42],⟨areaIndex (7,8,9),true,(166087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[369, 6, 14, 432, 457, 456, 454],⟨areaIndex (0,1,7),true,(2001/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[370, 35, 36, 4, 458, 457, 455],⟨areaIndex (0,1,8),true,(20649/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[375, 45, 424, 8, 53, 12, 451],⟨areaIndex (0,2,7),true,(291331/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(291331/1000000)⟩, ⟨areaIndex (0,1,8),true,(20649/200000)⟩, ⟨areaIndex (0,1,7),true,(2001/15625)⟩,
   ⟨areaIndex (7,8,9),true,(166087/1000000)⟩, ⟨areaIndex (3,8,9),true,(75633/200000)⟩, ⟨areaIndex (2,7,8),true,(198871/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(402197/1000000)⟩, ⟨areaIndex (5,7,9),false,(12167/25000)⟩, ⟨areaIndex (4,5,7),true,(44407/250000)⟩,
   ⟨areaIndex (3,5,7),true,(45203/250000)⟩, ⟨areaIndex (3,7,8),true,(13321/125000)⟩, ⟨areaIndex (1,7,8),true,(217401/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[376, 46, 425, 9, 51, 14, 442],⟨areaIndex (1,2,7),true,(32359/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[377, 420, 5, 38, 57, 46],⟨areaIndex (2,5,8),true,(11881/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[9, 5, 421, 423, 26, 44],⟨areaIndex (0,5,8),true,(150189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[10, 6, 422, 424, 23, 43],⟨areaIndex (1,5,8),true,(190819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[11, 7, 423, 425, 434, 433, 432],⟨areaIndex (3,4,8),true,(64271/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 8, 424, 426, 14, 60],⟨areaIndex (3,5,8),true,(42373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[13, 9, 425, 427, 14, 22],⟨areaIndex (4,5,8),true,(108749/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 428],⟨areaIndex (2,3,5),true,(353209/500000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 429],⟨areaIndex (3,5,9),true,(353209/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 459, 444],⟨areaIndex (0,2,3),true,(477331/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[40, 7, 4],⟨areaIndex (0,3,5),true,(544131/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 26, 432],⟨areaIndex (0,5,7),true,(426547/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(426547/1000000)⟩, ⟨areaIndex (0,3,5),true,(544131/1000000)⟩, ⟨areaIndex (0,2,3),true,(477331/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(353209/500000)⟩, ⟨areaIndex (2,3,5),true,(353209/500000)⟩, ⟨areaIndex (4,5,8),true,(108749/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(42373/250000)⟩, ⟨areaIndex (3,4,8),true,(64271/500000)⟩, ⟨areaIndex (1,5,8),true,(190819/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(150189/1000000)⟩, ⟨areaIndex (2,5,8),true,(11881/100000)⟩, ⟨areaIndex (1,2,7),true,(32359/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 1,[11, 451, 447],⟨areaIndex (1,2,3),true,(50959/100000)⟩⟩, .regular ⟨.polynomial 69,[25, 9, 7],⟨areaIndex (1,3,5),true,(324209/500000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 25, 435],⟨areaIndex (1,5,7),true,(25061/50000)⟩⟩, .regular ⟨.polynomial 70,[13, 20, 436],⟨areaIndex (2,5,7),true,(410681/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 47, 435],⟨areaIndex (4,5,9),true,(39351/100000)⟩⟩, .regular ⟨.polynomial 40,[438, 436, 20],⟨areaIndex (5,7,9),true,(352087/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 449, 460, 2, 424],⟨areaIndex (2,5,9),true,(5231/31250)⟩⟩, .regular ⟨.polynomial 59,[8, 447, 45, 449, 395],⟨areaIndex (0,3,4),true,(61733/250000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 455, 459, 12, 435],⟨areaIndex (3,5,7),true,(36311/200000)⟩⟩, .regular ⟨.polynomial 41,[34, 12, 10, 2, 393],⟨areaIndex (0,5,9),true,(37201/100000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 441, 0, 443, 29],⟨areaIndex (0,5,8),true,(38149/250000)⟩⟩, .regular ⟨.polynomial 43,[37, 14, 9, 4, 395],⟨areaIndex (1,5,9),true,(12799/25000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(12799/25000)⟩, ⟨areaIndex (0,5,8),true,(38149/250000)⟩, ⟨areaIndex (0,5,9),true,(37201/100000)⟩,
   ⟨areaIndex (3,5,7),true,(36311/200000)⟩, ⟨areaIndex (0,3,4),true,(61733/250000)⟩, ⟨areaIndex (2,5,9),true,(5231/31250)⟩,
   ⟨areaIndex (5,7,9),true,(352087/1000000)⟩, ⟨areaIndex (4,5,9),true,(39351/100000)⟩, ⟨areaIndex (2,5,7),true,(410681/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(25061/50000)⟩, ⟨areaIndex (1,3,5),true,(324209/500000)⟩, ⟨areaIndex (1,2,3),true,(50959/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 65,[9, 443, 0, 445, 31],⟨areaIndex (1,5,8),true,(193609/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 444, 6, 19, 401],⟨areaIndex (2,5,8),true,(119507/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 445, 17, 447, 33],⟨areaIndex (3,5,8),true,(169683/1000000)⟩⟩, .regular ⟨.polynomial 66,[35, 446, 10, 448, 34],⟨areaIndex (4,5,8),true,(109139/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 450, 459, 11, 35],⟨areaIndex (2,4,9),true,(107183/1000000)⟩⟩, .regular ⟨.polynomial 73,[451, 16, 460, 470, 0, 468, 442],⟨areaIndex (2,4,7),true,(15899/125000)⟩⟩,
   .regular ⟨.polynomial 17,[488, 3, 476, 16, 31, 460, 447],⟨areaIndex (1,4,8),true,(26171/250000)⟩⟩, .regular ⟨.polynomial 67,[18, 3, 23, 0, 45, 26, 445],⟨areaIndex (2,4,8),true,(196239/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[23, 1, 8, 27, 54, 4, 446],⟨areaIndex (4,8,9),true,(195841/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 452, 28, 11, 479, 24, 410],⟨areaIndex (0,3,8),true,(227037/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[475, 16, 463, 10, 473, 17, 410],⟨areaIndex (1,4,7),true,(261739/1000000)⟩⟩, .regular ⟨.polynomial 51,[25, 17, 24, 466, 48, 460, 407],⟨areaIndex (0,7,9),true,(276841/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(276841/1000000)⟩, ⟨areaIndex (1,4,7),true,(261739/1000000)⟩, ⟨areaIndex (0,3,8),true,(227037/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(195841/1000000)⟩, ⟨areaIndex (2,4,8),true,(196239/1000000)⟩, ⟨areaIndex (1,4,8),true,(26171/250000)⟩,
   ⟨areaIndex (2,4,7),true,(15899/125000)⟩, ⟨areaIndex (2,4,9),true,(107183/1000000)⟩, ⟨areaIndex (4,5,8),true,(109139/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(169683/1000000)⟩, ⟨areaIndex (2,5,8),true,(119507/1000000)⟩, ⟨areaIndex (1,5,8),true,(193609/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 60,[23, 18, 22, 467, 50, 461, 408],⟨areaIndex (1,7,9),true,(78987/250000)⟩⟩, .regular ⟨.polynomial 22,[487, 1, 462],⟨areaIndex (0,3,9),true,(462841/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[484, 15, 10],⟨areaIndex (0,4,5),true,(70947/200000)⟩⟩, .regular ⟨.polynomial 61,[16, 54, 460],⟨areaIndex (0,5,7),true,(214477/500000)⟩⟩,
   .regular ⟨.polynomial 74,[52, 15, 13],⟨areaIndex (1,3,5),true,(651399/1000000)⟩⟩, .regular ⟨.polynomial 62,[480, 4, 466],⟨areaIndex (1,3,9),true,(125487/250000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 17, 14],⟨areaIndex (1,4,5),true,(50929/125000)⟩⟩, .regular ⟨.polynomial 56,[18, 54, 464],⟨areaIndex (1,5,7),true,(50401/100000)⟩⟩,
   .regular ⟨.polynomial 25,[479, 14, 473],⟨areaIndex (2,3,4),true,(39149/125000)⟩⟩, .regular ⟨.polynomial 26,[13, 19, 17],⟨areaIndex (2,4,5),true,(84977/200000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 51, 467],⟨areaIndex (2,5,7),true,(205689/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 14, 466],⟨areaIndex (4,5,9),true,(19899/50000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(19899/50000)⟩, ⟨areaIndex (2,5,7),true,(205689/500000)⟩, ⟨areaIndex (2,4,5),true,(84977/200000)⟩,
   ⟨areaIndex (2,3,4),true,(39149/125000)⟩, ⟨areaIndex (1,5,7),true,(50401/100000)⟩, ⟨areaIndex (1,4,5),true,(50929/125000)⟩,
   ⟨areaIndex (1,3,9),true,(125487/250000)⟩, ⟨areaIndex (1,3,5),true,(651399/1000000)⟩, ⟨areaIndex (0,5,7),true,(214477/500000)⟩,
   ⟨areaIndex (0,4,5),true,(70947/200000)⟩, ⟨areaIndex (0,3,9),true,(462841/1000000)⟩, ⟨areaIndex (1,7,9),true,(78987/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [14, 400] ⟨areaIndex (0,7,8),true,(185471/1000000)⟩, .regular ⟨.polynomial 32,[36],⟨areaIndex (1,2,5),true,(50959/100000)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (0,2,5),true,(70947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[467, 23, 28, 497, 510, 492, 10],⟨areaIndex (1,3,8),true,(72611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[468, 24, 29, 498, 54, 17, 8],⟨areaIndex (1,7,8),true,(22059/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[469, 25, 30, 499, 503, 482, 32],⟨areaIndex (3,7,8),true,(26691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[469, 489, 493, 53, 13, 46],⟨areaIndex (3,5,7),true,(36391/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[470, 490, 494, 54, 12, 9, 485],⟨areaIndex (4,5,7),true,(17961/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[471, 491, 495, 55, 32, 37, 432],⟨areaIndex (5,7,9),false,(485139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[469, 29, 32, 26, 44, 12, 49],⟨areaIndex (2,3,8),true,(202637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[470, 30, 33, 27, 57, 28, 11],⟨areaIndex (2,7,8),true,(202483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[471, 31, 34, 28, 17, 487, 50],⟨areaIndex (3,8,9),true,(38061/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(38061/100000)⟩, ⟨areaIndex (2,7,8),true,(202483/1000000)⟩, ⟨areaIndex (2,3,8),true,(202637/500000)⟩,
   ⟨areaIndex (5,7,9),false,(485139/1000000)⟩, ⟨areaIndex (4,5,7),true,(17961/100000)⟩, ⟨areaIndex (3,5,7),true,(36391/200000)⟩,
   ⟨areaIndex (3,7,8),true,(26691/250000)⟩, ⟨areaIndex (1,7,8),true,(22059/100000)⟩, ⟨areaIndex (1,3,8),true,(72611/250000)⟩,
   ⟨areaIndex (0,2,5),true,(70947/200000)⟩, ⟨areaIndex (1,2,5),true,(50959/100000)⟩, ⟨areaIndex (0,7,8),true,(185471/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[472, 32, 35, 29, 23, 482, 42],⟨areaIndex (7,8,9),true,(168689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[433, 6, 14, 496, 521, 520, 518],⟨areaIndex (0,1,7),true,(128491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[434, 35, 36, 4, 522, 521, 519],⟨areaIndex (0,1,8),true,(10331/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[439, 45, 488, 8, 53, 12, 515],⟨areaIndex (0,2,7),true,(59167/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[440, 46, 489, 9, 51, 14, 506],⟨areaIndex (1,2,7),true,(328561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[441, 484, 5, 38, 57, 46],⟨areaIndex (2,5,8),true,(119547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[9, 5, 485, 487, 26, 44],⟨areaIndex (0,5,8),true,(76771/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[10, 6, 486, 488, 23, 43],⟨areaIndex (1,5,8),true,(194759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[11, 7, 487, 489, 498, 497, 496],⟨areaIndex (3,4,8),true,(25731/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 8, 488, 490, 14, 60],⟨areaIndex (3,5,8),true,(170299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[13, 9, 489, 491, 14, 22],⟨areaIndex (4,5,8),true,(55361/500000)⟩⟩, .regular ⟨.polynomial 36,[17, 492],⟨areaIndex (2,3,5),true,(353307/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(353307/500000)⟩, ⟨areaIndex (4,5,8),true,(55361/500000)⟩, ⟨areaIndex (3,5,8),true,(170299/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25731/200000)⟩, ⟨areaIndex (1,5,8),true,(194759/1000000)⟩, ⟨areaIndex (0,5,8),true,(76771/500000)⟩,
   ⟨areaIndex (2,5,8),true,(119547/1000000)⟩, ⟨areaIndex (1,2,7),true,(328561/1000000)⟩, ⟨areaIndex (0,2,7),true,(59167/200000)⟩,
   ⟨areaIndex (0,1,8),true,(10331/100000)⟩, ⟨areaIndex (0,1,7),true,(128491/1000000)⟩, ⟨areaIndex (7,8,9),true,(168689/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 0,[18, 493],⟨areaIndex (3,5,9),true,(353307/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 523, 508],⟨areaIndex (0,2,3),true,(96367/200000)⟩⟩,
   .regular ⟨.polynomial 38,[40, 7, 4],⟨areaIndex (0,3,5),true,(275439/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 26, 496],⟨areaIndex (0,5,7),true,(432013/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 515, 511],⟨areaIndex (1,2,3),true,(514561/1000000)⟩⟩, .regular ⟨.polynomial 69,[25, 9, 7],⟨areaIndex (1,3,5),true,(327751/500000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 25, 499],⟨areaIndex (1,5,7),true,(508349/1000000)⟩⟩, .regular ⟨.polynomial 70,[13, 20, 500],⟨areaIndex (2,5,7),true,(41503/100000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 47, 499],⟨areaIndex (4,5,9),true,(399563/1000000)⟩⟩, .regular ⟨.polynomial 40,[502, 500, 20],⟨areaIndex (5,7,9),true,(354689/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 513, 524, 2, 488],⟨areaIndex (2,5,9),true,(16927/100000)⟩⟩, .regular ⟨.polynomial 59,[8, 511, 45, 513, 459],⟨areaIndex (0,3,4),true,(124971/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(124971/500000)⟩, ⟨areaIndex (2,5,9),true,(16927/100000)⟩, ⟨areaIndex (5,7,9),true,(354689/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(399563/1000000)⟩, ⟨areaIndex (2,5,7),true,(41503/100000)⟩, ⟨areaIndex (1,5,7),true,(508349/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(327751/500000)⟩, ⟨areaIndex (1,2,3),true,(514561/1000000)⟩, ⟨areaIndex (0,5,7),true,(432013/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(275439/500000)⟩, ⟨areaIndex (0,2,3),true,(96367/200000)⟩, ⟨areaIndex (3,5,9),true,(353307/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 4,[6, 519, 523, 12, 499],⟨areaIndex (3,5,7),true,(182531/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 12, 10, 2, 457],⟨areaIndex (0,5,9),true,(37917/100000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 505, 0, 507, 29],⟨areaIndex (0,5,8),true,(155501/1000000)⟩⟩, .regular ⟨.polynomial 43,[37, 14, 9, 4, 459],⟨areaIndex (1,5,9),true,(259669/500000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 507, 0, 509, 31],⟨areaIndex (1,5,8),true,(39401/200000)⟩⟩, .regular ⟨.polynomial 8,[17, 508, 6, 19, 465],⟨areaIndex (2,5,8),true,(30027/250000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 509, 17, 511, 33],⟨areaIndex (3,5,8),true,(85223/500000)⟩⟩, .regular ⟨.polynomial 66,[35, 510, 10, 512, 34],⟨areaIndex (4,5,8),true,(55513/500000)⟩⟩,
   .regular ⟨.polynomial 75,[9, 514, 523, 11, 35],⟨areaIndex (2,4,9),true,(109043/1000000)⟩⟩, .regular ⟨.polynomial 73,[515, 16, 524, 534, 0, 532, 506],⟨areaIndex (2,4,7),true,(25619/200000)⟩⟩,
   .regular ⟨.polynomial 76,[524, 57, 13, 533, 522, 15, 470],⟨areaIndex (1,4,7),true,(264721/1000000)⟩⟩, .regular ⟨.polynomial 17,[553, 4, 541, 17, 32, 525, 512],⟨areaIndex (1,4,8),true,(105553/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(105553/1000000)⟩, ⟨areaIndex (1,4,7),true,(264721/1000000)⟩, ⟨areaIndex (2,4,7),true,(25619/200000)⟩,
   ⟨areaIndex (2,4,9),true,(109043/1000000)⟩, ⟨areaIndex (4,5,8),true,(55513/500000)⟩, ⟨areaIndex (3,5,8),true,(85223/500000)⟩,
   ⟨areaIndex (2,5,8),true,(30027/250000)⟩, ⟨areaIndex (1,5,8),true,(39401/200000)⟩, ⟨areaIndex (1,5,9),true,(259669/500000)⟩,
   ⟨areaIndex (0,5,8),true,(155501/1000000)⟩, ⟨areaIndex (0,5,9),true,(37917/100000)⟩, ⟨areaIndex (3,5,7),true,(182531/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 67,[19, 4, 24, 0, 46, 27, 510],⟨areaIndex (2,4,8),true,(99617/500000)⟩⟩, .regular ⟨.polynomial 68,[24, 1, 9, 28, 55, 5, 511],⟨areaIndex (4,8,9),true,(99543/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 517, 29, 12, 544, 25, 475],⟨areaIndex (0,3,8),true,(45827/200000)⟩⟩, .regular ⟨.polynomial 51,[25, 17, 24, 530, 48, 524, 471],⟨areaIndex (0,7,9),true,(140641/500000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 18, 22, 531, 50, 525, 472],⟨areaIndex (1,7,9),true,(160343/500000)⟩⟩, .regular ⟨.polynomial 22,[551, 1, 526],⟨areaIndex (0,3,9),true,(233641/500000)⟩⟩,
   .regular ⟨.polynomial 54,[548, 15, 10],⟨areaIndex (0,4,5),true,(359527/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 54, 524],⟨areaIndex (0,5,7),true,(108493/250000)⟩⟩,
   .regular ⟨.polynomial 74,[52, 15, 13],⟨areaIndex (1,3,5),true,(131579/200000)⟩⟩, .regular ⟨.polynomial 62,[544, 4, 530],⟨areaIndex (1,3,9),true,(253343/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 17, 14],⟨areaIndex (1,4,5),true,(25849/62500)⟩⟩, .regular ⟨.polynomial 56,[18, 54, 528],⟨areaIndex (1,5,7),true,(102119/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(102119/200000)⟩, ⟨areaIndex (1,4,5),true,(25849/62500)⟩, ⟨areaIndex (1,3,9),true,(253343/500000)⟩,
   ⟨areaIndex (1,3,5),true,(131579/200000)⟩, ⟨areaIndex (0,5,7),true,(108493/250000)⟩, ⟨areaIndex (0,4,5),true,(359527/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(233641/500000)⟩, ⟨areaIndex (1,7,9),true,(160343/500000)⟩, ⟨areaIndex (0,7,9),true,(140641/500000)⟩,
   ⟨areaIndex (0,3,8),true,(45827/200000)⟩, ⟨areaIndex (4,8,9),true,(99543/500000)⟩, ⟨areaIndex (2,4,8),true,(99617/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 25,[543, 14, 537],⟨areaIndex (2,3,4),true,(62819/200000)⟩⟩, .regular ⟨.polynomial 26,[12, 19, 17],⟨areaIndex (2,4,5),true,(13449/31250)⟩⟩,
   .regular ⟨.polynomial 57,[20, 51, 531],⟨areaIndex (2,5,7),true,(415591/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 13, 530],⟨areaIndex (4,5,9),true,(50389/125000)⟩⟩,
   .support 31 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [13, 464] ⟨areaIndex (0,7,8),true,(37437/200000)⟩, .regular ⟨.polynomial 32,[36],⟨areaIndex (1,2,5),true,(514561/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11],⟨areaIndex (0,2,5),true,(359527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[531, 23, 28, 561, 574, 556, 10],⟨areaIndex (1,3,8),true,(146151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[532, 24, 29, 562, 54, 21, 8],⟨areaIndex (1,7,8),true,(223287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[532, 552, 556, 52, 12, 45],⟨areaIndex (3,5,7),true,(45713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[533, 553, 557, 53, 11, 8, 548],⟨areaIndex (4,5,7),true,(181169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[534, 554, 558, 54, 31, 36, 495],⟨areaIndex (5,7,9),false,(241949/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(241949/500000)⟩, ⟨areaIndex (4,5,7),true,(181169/1000000)⟩, ⟨areaIndex (3,5,7),true,(45713/250000)⟩,
   ⟨areaIndex (1,7,8),true,(223287/1000000)⟩, ⟨areaIndex (1,3,8),true,(146151/500000)⟩, ⟨areaIndex (0,2,5),true,(359527/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(514561/1000000)⟩, ⟨areaIndex (0,7,8),true,(37437/200000)⟩, ⟨areaIndex (4,5,9),true,(50389/125000)⟩,
   ⟨areaIndex (2,5,7),true,(415591/1000000)⟩, ⟨areaIndex (2,4,5),true,(13449/31250)⟩, ⟨areaIndex (2,3,4),true,(62819/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[532, 28, 31, 24, 43, 11, 48],⟨areaIndex (2,3,8),true,(20389/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[533, 29, 32, 25, 56, 27, 10],⟨areaIndex (2,7,8),true,(205473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[534, 30, 33, 26, 561, 551, 4],⟨areaIndex (3,7,8),true,(106951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[535, 31, 34, 27, 17, 551, 50],⟨areaIndex (3,8,9),true,(382579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[536, 32, 35, 28, 23, 546, 42],⟨areaIndex (7,8,9),true,(2669/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[497, 34, 35, 4, 585, 584, 582],⟨areaIndex (0,1,8),true,(51681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[502, 44, 551, 8, 52, 11, 578],⟨areaIndex (0,2,7),true,(299701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[503, 45, 552, 9, 50, 13, 569],⟨areaIndex (1,2,7),true,(66553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[504, 547, 4, 37, 56, 45],⟨areaIndex (2,5,8),true,(120139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[9, 4, 548, 550, 25, 43],⟨areaIndex (0,5,8),true,(156277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[10, 5, 549, 551, 22, 42],⟨areaIndex (1,5,8),true,(98971/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[11, 6, 550, 552, 561, 560, 559],⟨areaIndex (3,4,8),true,(128747/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(128747/1000000)⟩, ⟨areaIndex (1,5,8),true,(98971/500000)⟩, ⟨areaIndex (0,5,8),true,(156277/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(120139/1000000)⟩, ⟨areaIndex (1,2,7),true,(66553/200000)⟩, ⟨areaIndex (0,2,7),true,(299701/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(51681/500000)⟩, ⟨areaIndex (7,8,9),true,(2669/15625)⟩, ⟨areaIndex (3,8,9),true,(382579/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(106951/1000000)⟩, ⟨areaIndex (2,7,8),true,(205473/1000000)⟩, ⟨areaIndex (2,3,8),true,(20389/50000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[12, 7, 551, 553, 14, 59],⟨areaIndex (3,5,8),true,(34189/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[13, 8, 552, 554, 14, 21],⟨areaIndex (4,5,8),true,(28073/250000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 555],⟨areaIndex (2,3,5),true,(706801/1000000)⟩⟩, .regular ⟨.polynomial 0,[12, 556],⟨areaIndex (3,5,9),true,(706801/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 586, 571],⟨areaIndex (0,2,3),true,(485701/1000000)⟩⟩, .regular ⟨.polynomial 38,[38, 7, 4],⟨areaIndex (0,3,5),true,(556357/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 25, 559],⟨areaIndex (0,5,7),true,(218231/500000)⟩⟩, .regular ⟨.polynomial 1,[11, 578, 574],⟨areaIndex (1,2,3),true,(103753/200000)⟩⟩,
   .regular ⟨.polynomial 69,[24, 9, 7],⟨areaIndex (1,3,5),true,(661189/1000000)⟩⟩, .regular ⟨.polynomial 63,[10, 24, 562],⟨areaIndex (1,5,7),true,(514229/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 20, 563],⟨areaIndex (2,5,7),true,(104653/250000)⟩⟩, .regular ⟨.polynomial 64,[9, 45, 562],⟨areaIndex (4,5,9),true,(202189/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(202189/500000)⟩, ⟨areaIndex (2,5,7),true,(104653/250000)⟩, ⟨areaIndex (1,5,7),true,(514229/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(661189/1000000)⟩, ⟨areaIndex (1,2,3),true,(103753/200000)⟩, ⟨areaIndex (0,5,7),true,(218231/500000)⟩,
   ⟨areaIndex (0,3,5),true,(556357/1000000)⟩, ⟨areaIndex (0,2,3),true,(485701/1000000)⟩, ⟨areaIndex (3,5,9),true,(706801/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(706801/1000000)⟩, ⟨areaIndex (4,5,8),true,(28073/250000)⟩, ⟨areaIndex (3,5,8),true,(34189/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 40,[565, 563, 19],⟨areaIndex (5,7,9),true,(22301/62500)⟩⟩, .regular ⟨.polynomial 71,[31, 576, 587, 2, 551],⟨areaIndex (2,5,9),true,(42709/250000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 574, 44, 576, 522],⟨areaIndex (0,3,4),true,(252409/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 582, 586, 12, 562],⟨areaIndex (3,5,7),true,(91659/500000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 12, 10, 2, 520],⟨areaIndex (0,5,9),true,(384961/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 568, 0, 570, 29],⟨areaIndex (0,5,8),true,(39467/250000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 14, 9, 4, 522],⟨areaIndex (1,5,9),true,(6569/12500)⟩⟩, .regular ⟨.polynomial 65,[9, 570, 0, 572, 31],⟨areaIndex (1,5,8),true,(49957/250000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 571, 6, 19, 528],⟨areaIndex (2,5,8),true,(120609/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 572, 17, 574, 33],⟨areaIndex (3,5,8),true,(171071/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[35, 573, 10, 575, 34],⟨areaIndex (4,5,8),true,(22507/200000)⟩⟩, .regular ⟨.polynomial 17,[613, 1, 601, 14, 29, 585, 572],⟨areaIndex (1,4,8),true,(106253/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(106253/1000000)⟩, ⟨areaIndex (4,5,8),true,(22507/200000)⟩, ⟨areaIndex (3,5,8),true,(171071/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(120609/1000000)⟩, ⟨areaIndex (1,5,8),true,(49957/250000)⟩, ⟨areaIndex (1,5,9),true,(6569/12500)⟩,
   ⟨areaIndex (0,5,8),true,(39467/250000)⟩, ⟨areaIndex (0,5,9),true,(384961/1000000)⟩, ⟨areaIndex (3,5,7),true,(91659/500000)⟩,
   ⟨areaIndex (0,3,4),true,(252409/1000000)⟩, ⟨areaIndex (2,5,9),true,(42709/250000)⟩, ⟨areaIndex (5,7,9),true,(22301/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 67,[16, 1, 21, 0, 42, 24, 570],⟨areaIndex (2,4,8),true,(201709/1000000)⟩⟩, .regular ⟨.polynomial 68,[21, 1, 6, 25, 51, 2, 571],⟨areaIndex (4,8,9),true,(100881/500000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 577, 26, 9, 604, 22, 535],⟨areaIndex (0,3,8),true,(57711/250000)⟩⟩, .regular ⟨.polynomial 51,[22, 14, 21, 590, 44, 584, 531],⟨areaIndex (0,7,9),true,(142493/500000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 15, 19, 591, 46, 585, 532],⟨areaIndex (1,7,9),true,(324639/1000000)⟩⟩, .regular ⟨.polynomial 53,[2, 11, 7],⟨areaIndex (0,3,5),true,(559783/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[612, 2, 587],⟨areaIndex (0,3,9),true,(235493/500000)⟩⟩, .regular ⟨.polynomial 54,[609, 13, 8],⟨areaIndex (0,4,5),true,(363403/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 51, 585],⟨areaIndex (0,5,7),true,(438053/1000000)⟩⟩, .regular ⟨.polynomial 74,[49, 13, 11],⟨areaIndex (1,3,5),true,(663201/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[605, 5, 591],⟨areaIndex (1,3,9),true,(510639/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 15, 12],⟨areaIndex (1,4,5),true,(52327/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(52327/125000)⟩, ⟨areaIndex (1,3,9),true,(510639/1000000)⟩, ⟨areaIndex (1,3,5),true,(663201/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(438053/1000000)⟩, ⟨areaIndex (0,4,5),true,(363403/1000000)⟩, ⟨areaIndex (0,3,9),true,(235493/500000)⟩,
   ⟨areaIndex (0,3,5),true,(559783/1000000)⟩, ⟨areaIndex (1,7,9),true,(324639/1000000)⟩, ⟨areaIndex (0,7,9),true,(142493/500000)⟩,
   ⟨areaIndex (0,3,8),true,(57711/250000)⟩, ⟨areaIndex (4,8,9),true,(100881/500000)⟩, ⟨areaIndex (2,4,8),true,(201709/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 56,[16, 51, 589],⟨areaIndex (1,5,7),true,(103223/200000)⟩⟩, .regular ⟨.polynomial 26,[12, 16, 14],⟨areaIndex (2,4,5),true,(434853/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 48, 591],⟨areaIndex (2,5,7),true,(209541/500000)⟩⟩, .regular ⟨.polynomial 27,[16, 13, 590],⟨areaIndex (4,5,9),true,(407297/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[32],⟨areaIndex (1,2,5),true,(103753/200000)⟩⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (0,2,5),true,(363403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[589, 609, 613, 46, 8, 39],⟨areaIndex (3,5,7),true,(45897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[590, 610, 614, 47, 7, 5, 605],⟨areaIndex (4,5,7),true,(45611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[591, 611, 615, 48, 25, 30, 552],⟨areaIndex (5,7,9),false,(24143/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[589, 22, 25, 21, 10, 605, 41],⟨areaIndex (3,8,9),true,(24013/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[590, 23, 26, 22, 17, 600, 33],⟨areaIndex (7,8,9),true,(86289/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[555, 34, 604, 4, 39, 6, 621],⟨areaIndex (1,2,7),true,(168153/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(168153/500000)⟩, ⟨areaIndex (7,8,9),true,(86289/500000)⟩, ⟨areaIndex (3,8,9),true,(24013/62500)⟩,
   ⟨areaIndex (5,7,9),false,(24143/50000)⟩, ⟨areaIndex (4,5,7),true,(45611/250000)⟩, ⟨areaIndex (3,5,7),true,(45897/250000)⟩,
   ⟨areaIndex (0,2,5),true,(363403/1000000)⟩, ⟨areaIndex (1,2,5),true,(103753/200000)⟩, ⟨areaIndex (4,5,9),true,(407297/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(209541/500000)⟩, ⟨areaIndex (2,4,5),true,(434853/1000000)⟩, ⟨areaIndex (1,5,7),true,(103223/200000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[556, 599, 2, 26, 40, 7, 622],⟨areaIndex (1,2,8),true,(351123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[4, 2, 600, 602, 16, 32],⟨areaIndex (0,5,8),true,(79257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,5, true⟩,[5, 3, 601, 603, 13, 31],⟨areaIndex (1,5,8),true,(200621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[6, 4, 602, 604, 8, 47],⟨areaIndex (3,5,8),true,(171491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[7, 5, 603, 605, 8, 12],⟨areaIndex (4,5,8),true,(22717/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(22717/200000)⟩, ⟨areaIndex (3,5,8),true,(171491/1000000)⟩, ⟨areaIndex (1,5,8),true,(200621/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(79257/500000)⟩, ⟨areaIndex (1,2,8),true,(351123/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(363403/1000000)⟩, ⟨areaIndex (0,3,5),true,(559783/1000000)⟩, ⟨areaIndex (0,3,8),true,(57711/250000)⟩,
   ⟨areaIndex (0,3,9),true,(235493/500000)⟩, ⟨areaIndex (0,4,5),true,(363403/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(79257/500000)⟩, ⟨areaIndex (1,2,3),true,(103753/200000)⟩, ⟨areaIndex (1,2,7),true,(168153/500000)⟩,
   ⟨areaIndex (1,2,8),true,(351123/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(510639/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(52327/125000)⟩, ⟨areaIndex (1,5,8),true,(200621/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(209541/500000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(171491/1000000)⟩, ⟨areaIndex (3,5,9),true,(706801/1000000)⟩, ⟨areaIndex (4,5,8),true,(22717/200000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(22301/62500)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmppmmmmStage0
