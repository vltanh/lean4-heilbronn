module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(159523/250000)), ((21139/200000),(201211/500000)), ((477181/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(879483/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((449737/1000000),(881851/1000000)), ((48987/200000),(683183/1000000)), ((39739/200000),(645551/1000000)), ((77367/250000),(823157/1000000)), ((207039/250000),(1)), ((119863/1000000),(538353/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(102755158827/200000000000)⟩, ⟨areaIndex (4,5,9),false,(410770937817/500000000000)⟩, ⟨areaIndex (3,5,9),false,(200779623/250000000)⟩,
   ⟨areaIndex (2,5,7),false,(730671947123/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(411530179203/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(93288311897/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(7656407049/25000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(24816315657/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (102755158827/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (410770937817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (200779623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (730671947123/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (411530179203/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (93288311897/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (7656407049/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (24816315657/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 1 3 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 8 4 5 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 4 5 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 9 0 1 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 9 0 1 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 8 0 1 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 8 0 4 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 9 1 2 3 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 1 4 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 3 4 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,4,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (3,7,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,7,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[(4,5,8),(3,4,5)]), ((-1023/1000),[(4,5,8)]), ((1023/1000),[(3,5,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 7) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,3,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,4,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,3,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,4,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,4,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,4,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (3,8,9) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨9,1,2,7,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 0 8 1 2 5 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 0 8 2 4 5 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 8 3 4 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 1 3 2 4 5 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 1 4 3 5 7 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 1 5 0 2 3 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 1 8 3 4 5 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 2 7 3 4 5 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 2 7 3 5 8 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 8 3 4 5 9

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 3 8 0 1 2 5

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 3 8 0 1 5 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 3 8 1 2 5 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 4 8 0 1 2 5

def clause95 : Clause := [(relation95.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hbox hs,
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hbox hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 16],⟨areaIndex (4,7,8),false,(55423/250000)⟩⟩, .regular ⟨.polynomial 1,[11, 49, 19],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 23, 17],⟨areaIndex (3,5,7),false,(431119/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 21, 18],⟨areaIndex (4,5,7),false,(224771/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 46, 58, 49, 16],⟨areaIndex (1,2,5),true,(11029/100000)⟩⟩, .regular ⟨.polynomial 5,[0, 38, 49, 40, 14],⟨areaIndex (2,5,9),true,(107779/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 40, 47, 41, 3],⟨areaIndex (1,2,3),true,(140223/500000)⟩⟩, .regular ⟨.polynomial 6,[49, 41, 48, 42, 16],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩,
   .regular ⟨.polynomial 7,[63, 28, 57, 46, 18],⟨areaIndex (1,4,5),true,(156673/1000000)⟩⟩, .regular ⟨.polynomial 8,[64, 26, 56, 48, 14],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 28, 50, 30, 15],⟨areaIndex (4,5,7),true,(116401/500000)⟩⟩, .regular ⟨.polynomial 10,[65, 34, 62, 48, 18],⟨areaIndex (0,5,9),true,(37869/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(37869/250000)⟩, ⟨areaIndex (4,5,7),true,(116401/500000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩,
   ⟨areaIndex (1,4,5),true,(156673/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,2,3),true,(140223/500000)⟩,
   ⟨areaIndex (2,5,9),true,(107779/1000000)⟩, ⟨areaIndex (1,2,5),true,(11029/100000)⟩, ⟨areaIndex (4,5,7),false,(224771/500000)⟩,
   ⟨areaIndex (3,5,7),false,(431119/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩, ⟨areaIndex (4,7,8),false,(55423/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[47, 28, 40, 4, 15],⟨areaIndex (3,5,8),true,(55253/500000)⟩⟩, .regular ⟨.polynomial 12,[48, 27, 7, 0, 15],⟨areaIndex (2,5,8),true,(47597/500000)⟩⟩,
   .regular ⟨.polynomial 13,[3, 28, 34, 30, 14],⟨areaIndex (4,5,8),true,(167763/1000000)⟩⟩, .regular ⟨.polynomial 14,[47, 30, 44, 33, 11],⟨areaIndex (2,7,9),true,(115437/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 32, 62, 1, 15],⟨areaIndex (0,5,8),true,(28621/250000)⟩⟩, .regular ⟨.polynomial 16,[64, 32, 5, 35, 18],⟨areaIndex (0,7,9),true,(252833/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[62, 38, 55, 48, 23],⟨areaIndex (2,5,9),true,(83857/500000)⟩⟩, .regular ⟨.polynomial 18,[57, 34, 56, 37, 20],⟨areaIndex (1,7,9),true,(135177/500000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 35, 43, 38, 21],⟨areaIndex (3,7,9),true,(22029/200000)⟩⟩, .regular ⟨.polynomial 20,[13, 73, 36, 77, 0, 75, 23],⟨areaIndex (0,1,7),true,(93779/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[37, 12, 40, 5, 42, 68, 18],⟨areaIndex (0,8,9),true,(3633/15625)⟩⟩, .regular ⟨.polynomial 22,[38, 66, 41, 65, 43, 64, 29],⟨areaIndex (4,5,7),true,(141167/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(141167/500000)⟩, ⟨areaIndex (0,8,9),true,(3633/15625)⟩, ⟨areaIndex (0,1,7),true,(93779/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(22029/200000)⟩, ⟨areaIndex (1,7,9),true,(135177/500000)⟩, ⟨areaIndex (2,5,9),true,(83857/500000)⟩,
   ⟨areaIndex (0,7,9),true,(252833/1000000)⟩, ⟨areaIndex (0,5,8),true,(28621/250000)⟩, ⟨areaIndex (2,7,9),true,(115437/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(167763/1000000)⟩, ⟨areaIndex (2,5,8),true,(47597/500000)⟩, ⟨areaIndex (3,5,8),true,(55253/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[80, 42, 65, 71, 2, 48, 29],⟨areaIndex (0,3,7),true,(9973/100000)⟩⟩, .regular ⟨.polynomial 24,[81, 42, 75, 63, 78, 49, 35],⟨areaIndex (1,3,8),true,(34361/250000)⟩⟩,
   .regular ⟨.polynomial 25,[81, 40, 64, 9, 78, 11, 36],⟨areaIndex (1,5,8),true,(120361/1000000)⟩⟩, .regular ⟨.polynomial 26,[75, 41, 45, 10, 74, 43, 25],⟨areaIndex (4,5,8),true,(24879/125000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 43, 62, 65, 69, 9, 30],⟨areaIndex (1,2,7),true,(15231/100000)⟩⟩, .regular ⟨.polynomial 28,[84, 42, 67, 75, 81, 48, 39],⟨areaIndex (1,7,8),true,(23747/250000)⟩⟩,
   .regular ⟨.polynomial 29,[56, 43, 50, 52, 54, 46, 32],⟨areaIndex (4,7,8),true,(50951/500000)⟩⟩, .regular ⟨.polynomial 30,[41, 13, 49],⟨areaIndex (0,4,7),false,(16697/31250)⟩⟩,
   .regular ⟨.polynomial 31,[3, 73, 66],⟨areaIndex (1,2,3),true,(33831/100000)⟩⟩, .regular ⟨.polynomial 32,[72, 3, 2],⟨areaIndex (1,4,7),true,(28989/100000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 4, 50],⟨areaIndex (1,5,7),true,(308349/1000000)⟩⟩, .regular ⟨.polynomial 34,[67, 19, 53],⟨areaIndex (2,4,9),true,(301437/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(301437/1000000)⟩, ⟨areaIndex (1,5,7),true,(308349/1000000)⟩, ⟨areaIndex (1,4,7),true,(28989/100000)⟩,
   ⟨areaIndex (1,2,3),true,(33831/100000)⟩, ⟨areaIndex (0,4,7),false,(16697/31250)⟩, ⟨areaIndex (4,7,8),true,(50951/500000)⟩,
   ⟨areaIndex (1,7,8),true,(23747/250000)⟩, ⟨areaIndex (1,2,7),true,(15231/100000)⟩, ⟨areaIndex (4,5,8),true,(24879/125000)⟩,
   ⟨areaIndex (1,5,8),true,(120361/1000000)⟩, ⟨areaIndex (1,3,8),true,(34361/250000)⟩, ⟨areaIndex (0,3,7),true,(9973/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[22, 63, 52],⟨areaIndex (2,5,7),true,(140597/500000)⟩⟩, .regular ⟨.polynomial 36,[59, 16, 50],⟨areaIndex (3,8,9),true,(59229/200000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 56, 51],⟨areaIndex (4,8,9),true,(143951/500000)⟩⟩, .regular ⟨.polynomial 38,[3],⟨areaIndex (2,4,5),false,(698563/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[60],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 40,[61],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[66],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 41,[69],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[67],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 42 ⟨areaIndex (4,5,8), areaIndex (3,4,5), areaIndex (3,5,8), (1023/1000)⟩ [17, 0] ⟨areaIndex (3,5,8),true,(162817/1000000)⟩,
   .regular ⟨.polynomial 43,[13],⟨areaIndex (1,2,5),true,(33831/100000)⟩⟩, .regular ⟨.polynomial 44,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(33831/100000)⟩, ⟨areaIndex (3,5,8),true,(162817/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(698563/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(143951/500000)⟩, ⟨areaIndex (3,8,9),true,(59229/200000)⟩, ⟨areaIndex (2,5,7),true,(140597/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[59, 2, 31, 98, 26, 89, 13],⟨areaIndex (1,7,8),true,(115899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[17, 18, 95, 39, 101, 87, 29],⟨areaIndex (1,8,9),true,(236451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[56, 29, 30, 91, 103, 100, 27],⟨areaIndex (0,7,8),true,(111431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,3,5, false⟩,[57, 30, 31, 92, 93, 74],⟨areaIndex (3,5,7),true,(46629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,5, false⟩,[57, 70, 32, 18, 5, 12, 11],⟨areaIndex (2,5,7),false,(7242/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[58, 14, 3, 92, 108, 100],⟨areaIndex (0,4,8),true,(26549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[59, 15, 4, 93, 106, 64],⟨areaIndex (0,8,9),false,(236657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[60, 16, 5, 94, 60],⟨areaIndex (1,8,9),false,(513403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[61, 17, 6, 95, 62, 14],⟨areaIndex (3,8,9),false,(61729/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, true⟩,[9, 5, 20, 91, 61, 16],⟨areaIndex (2,7,9),false,(316083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[5, 74, 85, 44, 5],⟨areaIndex (2,5,8),false,(17343/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[6, 75, 86, 45, 18, 1],⟨areaIndex (2,8,9),false,(250637/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(250637/1000000)⟩, ⟨areaIndex (2,5,8),false,(17343/62500)⟩, ⟨areaIndex (2,7,9),false,(316083/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(61729/125000)⟩, ⟨areaIndex (1,8,9),false,(513403/1000000)⟩, ⟨areaIndex (0,8,9),false,(236657/500000)⟩,
   ⟨areaIndex (0,4,8),true,(26549/250000)⟩, ⟨areaIndex (2,5,7),false,(7242/15625)⟩, ⟨areaIndex (3,5,7),true,(46629/250000)⟩,
   ⟨areaIndex (0,7,8),true,(111431/1000000)⟩, ⟨areaIndex (1,8,9),true,(236451/1000000)⟩, ⟨areaIndex (1,7,8),true,(115899/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 76, 87, 46, 96, 86, 85],⟨areaIndex (3,4,8),true,(130321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 77, 88, 47, 96, 9],⟨areaIndex (3,5,8),true,(4439/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[18, 77, 41, 10, 17, 20],⟨areaIndex (3,4,7),false,(120161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[19, 77, 25, 1, 119, 117, 115],⟨areaIndex (0,1,8),true,(51829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[20, 78, 26, 2, 99, 45],⟨areaIndex (2,5,8),true,(29957/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[21, 79, 27, 3, 20, 23],⟨areaIndex (3,4,8),false,(32829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[9, 79, 45, 88, 70, 6],⟨areaIndex (2,7,9),false,(9317/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,4, false⟩,[24, 82, 85, 43, 58, 72],⟨areaIndex (1,4,7),false,(453147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[25, 83, 86, 44, 32, 49],⟨areaIndex (2,7,9),true,(126659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[26, 84, 87, 45, 93, 92],⟨areaIndex (3,7,9),true,(114959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[27, 85, 88, 46, 27],⟨areaIndex (5,7,9),false,(411803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[0, 84, 85, 87, 30, 4],⟨areaIndex (2,8,9),false,(2939/12500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(2939/12500)⟩, ⟨areaIndex (5,7,9),false,(411803/1000000)⟩, ⟨areaIndex (3,7,9),true,(114959/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(126659/1000000)⟩, ⟨areaIndex (1,4,7),false,(453147/1000000)⟩, ⟨areaIndex (2,7,9),false,(9317/31250)⟩,
   ⟨areaIndex (3,4,8),false,(32829/200000)⟩, ⟨areaIndex (2,5,8),true,(29957/250000)⟩, ⟨areaIndex (0,1,8),true,(51829/500000)⟩,
   ⟨areaIndex (3,4,7),false,(120161/1000000)⟩, ⟨areaIndex (3,5,8),true,(4439/25000)⟩, ⟨areaIndex (3,4,8),true,(130321/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[1, 85, 86, 88, 48, 92],⟨areaIndex (4,5,8),true,(220491/1000000)⟩⟩, .regular ⟨.polynomial 45,[22, 86],⟨areaIndex (0,4,9),true,(711281/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[43, 90],⟨areaIndex (4,5,9),true,(87719/125000)⟩⟩, .regular ⟨.polynomial 46,[125, 21, 14],⟨areaIndex (0,3,4),true,(329517/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 25, 45],⟨areaIndex (0,4,7),true,(319529/1000000)⟩⟩, .regular ⟨.polynomial 48,[51, 116, 16],⟨areaIndex (1,3,4),true,(72153/200000)⟩⟩,
   .regular ⟨.polynomial 49,[117, 29, 47],⟨areaIndex (1,4,7),true,(310801/1000000)⟩⟩, .regular ⟨.polynomial 50,[84, 0, 97],⟨areaIndex (1,7,9),false,(61313/125000)⟩⟩,
   .regular ⟨.polynomial 51,[111, 15, 7],⟨areaIndex (2,4,5),true,(433319/1000000)⟩⟩, .regular ⟨.polynomial 52,[113, 12, 99],⟨areaIndex (2,4,9),true,(312659/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[104, 12, 95],⟨areaIndex (3,8,9),true,(300959/1000000)⟩⟩, .regular ⟨.polynomial 54,[36, 1, 127, 2, 91],⟨areaIndex (2,5,9),true,(47067/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(47067/250000)⟩, ⟨areaIndex (3,8,9),true,(300959/1000000)⟩, ⟨areaIndex (2,4,9),true,(312659/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(433319/1000000)⟩, ⟨areaIndex (1,7,9),false,(61313/125000)⟩, ⟨areaIndex (1,4,7),true,(310801/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(72153/200000)⟩, ⟨areaIndex (0,4,7),true,(319529/1000000)⟩, ⟨areaIndex (0,3,4),true,(329517/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(87719/125000)⟩, ⟨areaIndex (0,4,9),true,(711281/1000000)⟩, ⟨areaIndex (4,5,8),true,(220491/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[8, 118, 59, 120, 21],⟨areaIndex (0,2,3),true,(97319/200000)⟩⟩, .regular ⟨.polynomial 56,[7, 119, 126, 121, 22],⟨areaIndex (1,2,3),true,(495153/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[93, 44, 92, 41, 109],⟨areaIndex (1,3,4),false,(56797/125000)⟩⟩, .regular ⟨.polynomial 57,[9, 110, 93, 42, 45],⟨areaIndex (1,3,5),true,(160287/250000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 18, 129, 111, 94],⟨areaIndex (3,5,7),true,(196391/1000000)⟩⟩, .regular ⟨.polynomial 59,[125, 112, 93, 44, 41],⟨areaIndex (3,4,9),true,(2016/15625)⟩⟩,
   .regular ⟨.polynomial 60,[126, 112, 124, 29, 27],⟨areaIndex (2,3,8),true,(158399/500000)⟩⟩, .regular ⟨.polynomial 8,[146, 52, 17, 130, 96],⟨areaIndex (0,4,8),true,(107993/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 17, 102, 47, 50],⟨areaIndex (0,4,5),true,(362169/1000000)⟩⟩, .regular ⟨.polynomial 62,[0, 111, 16, 18, 103],⟨areaIndex (4,5,7),true,(73259/250000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 19, 99, 49, 52],⟨areaIndex (1,4,5),true,(465809/1000000)⟩⟩, .regular ⟨.polynomial 64,[27, 29, 134, 120, 17],⟨areaIndex (4,7,8),false,(45551/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(45551/250000)⟩, ⟨areaIndex (1,4,5),true,(465809/1000000)⟩, ⟨areaIndex (4,5,7),true,(73259/250000)⟩,
   ⟨areaIndex (0,4,5),true,(362169/1000000)⟩, ⟨areaIndex (0,4,8),true,(107993/1000000)⟩, ⟨areaIndex (2,3,8),true,(158399/500000)⟩,
   ⟨areaIndex (3,4,9),true,(2016/15625)⟩, ⟨areaIndex (3,5,7),true,(196391/1000000)⟩, ⟨areaIndex (1,3,5),true,(160287/250000)⟩,
   ⟨areaIndex (1,3,4),false,(56797/125000)⟩, ⟨areaIndex (1,2,3),true,(495153/1000000)⟩, ⟨areaIndex (0,2,3),true,(97319/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[101, 30, 135, 6, 18],⟨areaIndex (4,8,9),false,(373641/1000000)⟩⟩, .regular ⟨.polynomial 66,[2, 58, 136, 22, 102],⟨areaIndex (4,5,8),true,(222933/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[134, 23, 58, 56, 53],⟨areaIndex (2,4,9),true,(35329/100000)⟩⟩, .regular ⟨.polynomial 68,[59, 2, 0, 1, 24],⟨areaIndex (2,4,8),false,(25971/100000)⟩⟩,
   .regular ⟨.polynomial 69,[53, 25, 5, 16, 60],⟨areaIndex (1,5,9),true,(465393/1000000)⟩⟩, .regular ⟨.polynomial 70,[12, 115, 124, 117, 30],⟨areaIndex (3,5,8),true,(100541/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 116, 27, 118, 31],⟨areaIndex (4,5,8),true,(224659/1000000)⟩⟩, .regular ⟨.polynomial 71,[137, 9, 135, 14, 50],⟨areaIndex (3,4,7),true,(24551/250000)⟩⟩,
   .regular ⟨.polynomial 72,[138, 73, 136, 126, 41],⟨areaIndex (2,7,8),true,(75423/500000)⟩⟩, .regular ⟨.polynomial 73,[139, 123, 137, 35, 42],⟨areaIndex (2,7,9),true,(20119/125000)⟩⟩,
   .regular ⟨.polynomial 74,[1, 121, 0, 122, 53],⟨areaIndex (7,8,9),true,(61549/500000)⟩⟩, .regular ⟨.polynomial 75,[3, 123, 129, 13, 11],⟨areaIndex (3,5,7),true,(39939/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(39939/200000)⟩, ⟨areaIndex (7,8,9),true,(61549/500000)⟩, ⟨areaIndex (2,7,9),true,(20119/125000)⟩,
   ⟨areaIndex (2,7,8),true,(75423/500000)⟩, ⟨areaIndex (3,4,7),true,(24551/250000)⟩, ⟨areaIndex (4,5,8),true,(224659/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(100541/500000)⟩, ⟨areaIndex (1,5,9),true,(465393/1000000)⟩, ⟨areaIndex (2,4,8),false,(25971/100000)⟩,
   ⟨areaIndex (2,4,9),true,(35329/100000)⟩, ⟨areaIndex (4,5,8),true,(222933/1000000)⟩, ⟨areaIndex (4,8,9),false,(373641/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 76,[158, 5, 16, 6, 42],⟨areaIndex (0,5,8),true,(259579/1000000)⟩⟩, .regular ⟨.polynomial 77,[159, 70, 17, 26, 43],⟨areaIndex (0,8,9),true,(361121/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[55, 44, 160, 71, 27],⟨areaIndex (0,4,8),false,(5287/31250)⟩⟩, .regular ⟨.polynomial 78,[85, 72, 150, 28, 45],⟨areaIndex (1,8,9),true,(6431/15625)⟩⟩,
   .regular ⟨.polynomial 79,[164, 13, 38, 156, 117],⟨areaIndex (0,2,9),true,(113181/1000000)⟩⟩, .regular ⟨.polynomial 80,[123, 72, 0, 38, 14],⟨areaIndex (0,5,9),false,(537511/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[158, 39, 13, 15, 119],⟨areaIndex (2,5,9),true,(128413/500000)⟩⟩, .regular ⟨.polynomial 17,[120, 74, 159, 40, 16],⟨areaIndex (1,5,9),false,(147467/250000)⟩⟩,
   .regular ⟨.polynomial 81,[36, 44, 160, 9, 4],⟨areaIndex (2,7,9),false,(252389/1000000)⟩⟩, .regular ⟨.polynomial 82,[70, 7, 2, 53, 161, 8, 1],⟨areaIndex (0,2,8),true,(293173/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[78, 63, 77, 7, 19, 9, 43],⟨areaIndex (0,2,8),false,(207127/500000)⟩⟩, .regular ⟨.polynomial 83,[79, 64, 78, 8, 44, 1, 20],⟨areaIndex (0,5,8),false,(250043/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(250043/500000)⟩, ⟨areaIndex (0,2,8),false,(207127/500000)⟩, ⟨areaIndex (0,2,8),true,(293173/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(252389/1000000)⟩, ⟨areaIndex (1,5,9),false,(147467/250000)⟩, ⟨areaIndex (2,5,9),true,(128413/500000)⟩,
   ⟨areaIndex (0,5,9),false,(537511/1000000)⟩, ⟨areaIndex (0,2,9),true,(113181/1000000)⟩, ⟨areaIndex (1,8,9),true,(6431/15625)⟩,
   ⟨areaIndex (0,4,8),false,(5287/31250)⟩, ⟨areaIndex (0,8,9),true,(361121/1000000)⟩, ⟨areaIndex (0,5,8),true,(259579/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 84,[75, 65, 78, 0, 45, 170, 143],⟨areaIndex (0,4,8),false,(41759/250000)⟩⟩, .regular ⟨.polynomial 85,[81, 127, 80, 34, 46, 35, 22],⟨areaIndex (1,3,5),false,(801923/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[14, 161, 138, 44, 144, 27, 54],⟨areaIndex (3,5,8),true,(105311/500000)⟩⟩, .regular ⟨.polynomial 87,[4, 1, 32, 177, 173, 76, 38],⟨areaIndex (1,5,8),false,(557497/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[79, 68, 82, 0, 147, 163, 49],⟨areaIndex (1,3,8),false,(2401/12500)⟩⟩, .regular ⟨.polynomial 89,[50, 159, 148, 157, 83, 72, 80],⟨areaIndex (2,7,9),true,(116937/500000)⟩⟩,
   .regular ⟨.polynomial 89,[81, 9, 84, 73, 51, 160, 158],⟨areaIndex (3,5,9),false,(731057/1000000)⟩⟩, .regular ⟨.polynomial 90,[4, 1, 141, 161, 150, 22, 74],⟨areaIndex (3,8,9),true,(350807/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[83, 56, 1, 28, 86, 69, 53],⟨areaIndex (2,3,8),false,(406523/1000000)⟩⟩, .regular ⟨.polynomial 91,[54, 38, 84, 57, 87, 70, 2],⟨areaIndex (2,4,8),true,(173581/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[187, 7, 83, 180, 184, 39, 5],⟨areaIndex (0,2,5),true,(419163/1000000)⟩⟩, .regular ⟨.polynomial 93,[17, 6, 185, 3, 183, 8, 181],⟨areaIndex (1,5,9),false,(106909/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),false,(106909/200000)⟩, ⟨areaIndex (0,2,5),true,(419163/1000000)⟩, ⟨areaIndex (2,4,8),true,(173581/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(406523/1000000)⟩, ⟨areaIndex (3,8,9),true,(350807/1000000)⟩, ⟨areaIndex (3,5,9),false,(731057/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(116937/500000)⟩, ⟨areaIndex (1,3,8),false,(2401/12500)⟩, ⟨areaIndex (1,5,8),false,(557497/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(105311/500000)⟩, ⟨areaIndex (1,3,5),false,(801923/1000000)⟩, ⟨areaIndex (0,4,8),false,(41759/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 93,[186, 4, 31, 182, 184, 9, 18],⟨areaIndex (1,3,8),true,(36023/200000)⟩⟩, .regular ⟨.polynomial 94,[1, 4, 18, 0, 177, 10, 5],⟨areaIndex (1,2,5),false,(6746/15625)⟩⟩,
   .regular ⟨.polynomial 95,[0, 13, 3, 173, 188, 4, 31],⟨areaIndex (0,1,2),false,(75633/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(75633/1000000)⟩, ⟨areaIndex (1,2,5),false,(6746/15625)⟩, ⟨areaIndex (1,3,8),true,(36023/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 192) (u := 0)
    (index := areaIndex (0,1,2)) (low := (93/1000))
    (high := (75633/1000000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmpmmStage0
