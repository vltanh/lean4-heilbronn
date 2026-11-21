module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(638269/1000000)), ((21139/200000),(201211/500000)), ((464897/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((14051/31250),(881851/1000000)), ((61207/250000),(683183/1000000)), ((39739/200000),(645551/1000000)), ((77367/250000),(823157/1000000)), ((207039/250000),(1)), ((119863/1000000),(269209/500000))]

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
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(59881796451/100000000000)⟩, ⟨areaIndex (3,8,9),false,(126147362757/200000000000)⟩, ⟨areaIndex (2,7,9),false,(373792223619/1000000000000)⟩,
   ⟨areaIndex (2,5,9),false,(392705956473/500000000000)⟩, ⟨areaIndex (2,3,9),false,(421199370111/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(956764579/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(95121309051/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,2,9),false,(104437208669/250000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(591848569653/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(125543049711/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(172947495803/500000000000)⟩, ⟨areaIndex (0,1,9),true,(24816315657/250000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) true false
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (59881796451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (126147362757/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (373792223619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (392705956473/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (421199370111/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956764579/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95121309051/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (104437208669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (591848569653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (125543049711/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (172947495803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (24816315657/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 1 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 2 5 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 5 7 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 7 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 7 2 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 0 1 3 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 1 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 2 5 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 7 9 1 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 9 2 3 5 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 8 9 1 2 3 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,5,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,5,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,7,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (5,7,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[(3,8,9),(5,8,9)]), ((-1023/1000),[(3,8,9)]), ((1023/1000),[(3,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,5,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 7 1 2 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 7 2 5 8 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 3 2 5 8 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 5 1 7 8 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,5,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,5,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 16],⟨areaIndex (2,7,8),false,(92781/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 32, 28],⟨areaIndex (3,5,8),false,(116953/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 27, 20],⟨areaIndex (2,5,7),false,(149853/250000)⟩⟩, .regular ⟨.polynomial 3,[6, 30, 20],⟨areaIndex (2,8,9),false,(103353/250000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 46, 56, 50, 19],⟨areaIndex (0,2,5),true,(116599/1000000)⟩⟩, .regular ⟨.polynomial 5,[59, 31, 0, 44, 19],⟨areaIndex (1,2,5),true,(127373/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 32, 36, 34, 11],⟨areaIndex (2,7,9),true,(47289/500000)⟩⟩, .regular ⟨.polynomial 7,[38, 33, 37, 34, 12],⟨areaIndex (2,8,9),true,(42283/200000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 28, 53, 44, 20],⟨areaIndex (1,3,8),true,(93663/1000000)⟩⟩, .regular ⟨.polynomial 9,[61, 35, 51, 3, 15],⟨areaIndex (0,2,5),true,(80391/500000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 27, 52, 37, 13],⟨areaIndex (0,5,8),true,(13929/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 28, 45, 38, 14],⟨areaIndex (1,5,8),true,(63711/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(63711/500000)⟩, ⟨areaIndex (0,5,8),true,(13929/100000)⟩, ⟨areaIndex (0,2,5),true,(80391/500000)⟩,
   ⟨areaIndex (1,3,8),true,(93663/1000000)⟩, ⟨areaIndex (2,8,9),true,(42283/200000)⟩, ⟨areaIndex (2,7,9),true,(47289/500000)⟩,
   ⟨areaIndex (1,2,5),true,(127373/1000000)⟩, ⟨areaIndex (0,2,5),true,(116599/1000000)⟩, ⟨areaIndex (2,8,9),false,(103353/250000)⟩,
   ⟨areaIndex (2,5,7),false,(149853/250000)⟩, ⟨areaIndex (3,5,8),false,(116953/200000)⟩, ⟨areaIndex (2,7,8),false,(92781/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 34, 38, 36, 17],⟨areaIndex (4,5,9),true,(47289/500000)⟩⟩, .regular ⟨.polynomial 13,[45, 29, 6, 34, 12],⟨areaIndex (3,7,9),true,(9401/100000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 30, 55, 6, 13],⟨areaIndex (0,8,9),true,(76283/500000)⟩⟩, .regular ⟨.polynomial 15,[64, 41, 57, 54, 21],⟨areaIndex (0,2,9),true,(5611/40000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 3, 58, 39, 27],⟨areaIndex (3,5,9),true,(6457/62500)⟩⟩, .regular ⟨.polynomial 17,[59, 33, 2, 35, 17],⟨areaIndex (0,7,9),true,(32869/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 62, 35, 71, 52, 63, 31],⟨areaIndex (1,8,9),true,(16801/100000)⟩⟩, .regular ⟨.polynomial 19,[46, 63, 36, 67, 45, 64, 32],⟨areaIndex (2,8,9),true,(212459/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 58, 37, 57, 38, 11, 28],⟨areaIndex (5,7,8),true,(64651/500000)⟩⟩, .regular ⟨.polynomial 21,[62, 47, 37, 11, 3, 48, 18],⟨areaIndex (0,8,9),true,(153019/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[49, 8, 39, 54, 48, 43, 18],⟨areaIndex (3,5,7),true,(240031/1000000)⟩⟩, .regular ⟨.polynomial 23,[76, 40, 68, 57, 73, 6, 33],⟨areaIndex (1,3,8),true,(69267/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(69267/500000)⟩, ⟨areaIndex (3,5,7),true,(240031/1000000)⟩, ⟨areaIndex (0,8,9),true,(153019/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(64651/500000)⟩, ⟨areaIndex (2,8,9),true,(212459/1000000)⟩, ⟨areaIndex (1,8,9),true,(16801/100000)⟩,
   ⟨areaIndex (0,7,9),true,(32869/250000)⟩, ⟨areaIndex (3,5,9),true,(6457/62500)⟩, ⟨areaIndex (0,2,9),true,(5611/40000)⟩,
   ⟨areaIndex (0,8,9),true,(76283/500000)⟩, ⟨areaIndex (3,7,9),true,(9401/100000)⟩, ⟨areaIndex (4,5,9),true,(47289/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[76, 40, 58, 65, 73, 3, 34],⟨areaIndex (1,7,8),true,(97741/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 41, 51, 66, 9, 4, 35],⟨areaIndex (2,7,8),true,(6933/62500)⟩⟩,
   .regular ⟨.polynomial 26,[64, 42, 14, 12, 2, 44, 24],⟨areaIndex (1,7,9),true,(17363/125000)⟩⟩, .regular ⟨.polynomial 27,[60, 43, 54, 13, 58, 45, 29],⟨areaIndex (3,5,8),true,(265473/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[68, 44, 60, 9, 65, 8, 29],⟨areaIndex (1,2,7),true,(24309/250000)⟩⟩, .regular ⟨.polynomial 29,[0, 66, 61],⟨areaIndex (1,2,3),true,(70809/250000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 36, 56],⟨areaIndex (1,2,5),false,(337481/500000)⟩⟩, .regular ⟨.polynomial 31,[68, 4, 17],⟨areaIndex (1,3,9),true,(162957/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 7, 11],⟨areaIndex (1,5,7),true,(70893/200000)⟩⟩, .regular ⟨.polynomial 33,[38, 37, 59],⟨areaIndex (3,5,9),false,(170991/250000)⟩⟩,
   .regular ⟨.polynomial 34,[66, 8, 55],⟨areaIndex (2,3,8),true,(9279/31250)⟩⟩, .regular ⟨.polynomial 35,[62, 9, 14],⟨areaIndex (2,5,7),true,(33323/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(33323/100000)⟩, ⟨areaIndex (2,3,8),true,(9279/31250)⟩, ⟨areaIndex (3,5,9),false,(170991/250000)⟩,
   ⟨areaIndex (1,5,7),true,(70893/200000)⟩, ⟨areaIndex (1,3,9),true,(162957/500000)⟩, ⟨areaIndex (1,2,5),false,(337481/500000)⟩,
   ⟨areaIndex (1,2,3),true,(70809/250000)⟩, ⟨areaIndex (1,2,7),true,(24309/250000)⟩, ⟨areaIndex (3,5,8),true,(265473/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(17363/125000)⟩, ⟨areaIndex (2,7,8),true,(6933/62500)⟩, ⟨areaIndex (1,7,8),true,(97741/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[63, 39, 16],⟨areaIndex (5,8,9),false,(479953/1000000)⟩⟩, .regular ⟨.polynomial 37,[58, 23, 53],⟨areaIndex (3,8,9),true,(28001/100000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 56, 54],⟨areaIndex (5,8,9),true,(157651/500000)⟩⟩, .support 39 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [1, 2] ⟨areaIndex (3,5,9),true,(148639/1000000)⟩,
   .regular ⟨.polynomial 40,[10],⟨areaIndex (1,2,5),true,(70809/250000)⟩⟩, .regular ⟨.polynomial 41,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[55, 14, 31, 87, 96, 12, 1],⟨areaIndex (1,2,8),true,(17901/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[56, 15, 32, 88, 94, 80, 10],⟨areaIndex (1,7,8),true,(120627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[57, 16, 33, 89, 93, 12, 78],⟨areaIndex (1,8,9),true,(197977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[55, 6, 23, 34, 55],⟨areaIndex (0,5,8),false,(51477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[54, 32, 19, 83, 96, 91, 24],⟨areaIndex (0,7,8),true,(100929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[54, 66, 2, 82, 99, 90, 89],⟨areaIndex (0,5,8),true,(77749/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(77749/500000)⟩, ⟨areaIndex (0,7,8),true,(100929/1000000)⟩, ⟨areaIndex (0,5,8),false,(51477/125000)⟩,
   ⟨areaIndex (1,8,9),true,(197977/1000000)⟩, ⟨areaIndex (1,7,8),true,(120627/1000000)⟩, ⟨areaIndex (1,2,8),true,(17901/125000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(70809/250000)⟩, ⟨areaIndex (3,5,9),true,(148639/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(157651/500000)⟩, ⟨areaIndex (3,8,9),true,(28001/100000)⟩, ⟨areaIndex (5,8,9),false,(479953/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 25, 12, 80, 102, 101, 100],⟨areaIndex (0,1,7),true,(121749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 21, 76, 14, 103, 102, 101],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, false⟩,[8, 22, 77, 15, 80, 76],⟨areaIndex (2,8,9),true,(236733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[9, 23, 78, 16, 9],⟨areaIndex (3,5,8),false,(32317/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[10, 24, 79, 17, 55, 12],⟨areaIndex (5,8,9),false,(86503/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[56, 14, 2, 80, 37, 63],⟨areaIndex (0,8,9),false,(366279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[57, 15, 3, 81, 13, 88],⟨areaIndex (1,5,8),true,(4897/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[58, 16, 4, 82, 58],⟨areaIndex (2,8,9),false,(37711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[59, 17, 5, 83, 60, 22],⟨areaIndex (3,8,9),false,(497491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[0, 73, 43, 78, 61, 1],⟨areaIndex (2,7,9),false,(33413/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[5, 74, 76, 37, 12, 68],⟨areaIndex (0,5,7),false,(59019/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,2, false⟩,[6, 75, 77, 38, 18, 16, 98],⟨areaIndex (1,2,7),true,(1447/10000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(1447/10000)⟩, ⟨areaIndex (0,5,7),false,(59019/100000)⟩, ⟨areaIndex (2,7,9),false,(33413/100000)⟩,
   ⟨areaIndex (3,8,9),false,(497491/1000000)⟩, ⟨areaIndex (2,8,9),false,(37711/100000)⟩, ⟨areaIndex (1,5,8),true,(4897/25000)⟩,
   ⟨areaIndex (0,8,9),false,(366279/1000000)⟩, ⟨areaIndex (5,8,9),false,(86503/200000)⟩, ⟨areaIndex (3,5,8),false,(32317/62500)⟩,
   ⟨areaIndex (2,8,9),true,(236733/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(121749/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(5,8,9), 7,1,9, false⟩,[7, 76, 78, 39, 94, 15],⟨areaIndex (1,7,9),true,(95897/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[8, 77, 79, 40, 87, 10],⟨areaIndex (2,7,9),true,(200127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,5,8, true⟩,[9, 78, 80, 41, 9],⟨areaIndex (5,7,8),false,(49303/200000)⟩⟩, .regular ⟨.polynomial 42,[16, 79],⟨areaIndex (0,5,9),true,(700779/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[85, 43],⟨areaIndex (2,3,5),true,(11393/15625)⟩⟩, .regular ⟨.polynomial 0,[39, 81],⟨areaIndex (2,5,9),true,(355389/500000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 19, 45],⟨areaIndex (0,5,7),true,(385729/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 20, 46],⟨areaIndex (0,5,8),false,(359959/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 105, 100],⟨areaIndex (1,2,3),true,(3307/10000)⟩⟩, .regular ⟨.polynomial 46,[106, 8, 55],⟨areaIndex (1,3,9),true,(94701/250000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 26, 49],⟨areaIndex (1,5,7),true,(445809/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 10, 89],⟨areaIndex (1,5,9),true,(730603/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(730603/1000000)⟩, ⟨areaIndex (1,5,7),true,(445809/1000000)⟩, ⟨areaIndex (1,3,9),true,(94701/250000)⟩,
   ⟨areaIndex (1,2,3),true,(3307/10000)⟩, ⟨areaIndex (0,5,8),false,(359959/1000000)⟩, ⟨areaIndex (0,5,7),true,(385729/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(355389/500000)⟩, ⟨areaIndex (2,3,5),true,(11393/15625)⟩, ⟨areaIndex (0,5,9),true,(700779/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(49303/200000)⟩, ⟨areaIndex (2,7,9),true,(200127/1000000)⟩, ⟨areaIndex (1,7,9),true,(95897/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[75, 10, 90],⟨areaIndex (2,5,7),false,(98457/200000)⟩⟩, .regular ⟨.polynomial 49,[127, 1, 125, 112, 42],⟨areaIndex (0,1,9),true,(2837/25000)⟩⟩,
   .regular ⟨.polynomial 9,[126, 8, 10, 33, 80],⟨areaIndex (0,2,5),true,(139079/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 36, 11, 102, 78],⟨areaIndex (0,5,8),true,(48661/250000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 37, 4, 103, 79],⟨areaIndex (1,5,8),true,(100107/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 38, 104, 37, 80],⟨areaIndex (3,5,8),true,(77579/250000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 94, 34, 96, 15],⟨areaIndex (1,7,9),true,(213693/1000000)⟩⟩, .regular ⟨.polynomial 13,[111, 95, 17, 100, 78],⟨areaIndex (3,7,9),true,(146909/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[30, 2, 125, 3, 12],⟨areaIndex (1,3,8),true,(69409/500000)⟩⟩, .regular ⟨.polynomial 53,[5, 97, 34, 42, 18],⟨areaIndex (0,8,9),true,(202523/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 16, 18, 121, 88],⟨areaIndex (0,2,9),true,(153311/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 99, 1, 101, 30],⟨areaIndex (0,7,9),true,(194229/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(194229/1000000)⟩, ⟨areaIndex (0,2,9),true,(153311/1000000)⟩, ⟨areaIndex (0,8,9),true,(202523/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(69409/500000)⟩, ⟨areaIndex (3,7,9),true,(146909/1000000)⟩, ⟨areaIndex (1,7,9),true,(213693/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(77579/250000)⟩, ⟨areaIndex (1,5,8),true,(100107/500000)⟩, ⟨areaIndex (0,5,8),true,(48661/250000)⟩,
   ⟨areaIndex (0,2,5),true,(139079/500000)⟩, ⟨areaIndex (0,1,9),true,(2837/25000)⟩, ⟨areaIndex (2,5,7),false,(98457/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[43, 0, 18, 35, 123, 17, 90],⟨areaIndex (0,2,7),true,(186521/1000000)⟩⟩, .regular ⟨.polynomial 55,[112, 1, 46, 0, 19, 38, 26],⟨areaIndex (2,8,9),true,(251803/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[113, 16, 47, 17, 20, 5, 30],⟨areaIndex (1,3,5),true,(15789/25000)⟩⟩, .regular ⟨.polynomial 20,[103, 0, 48, 124, 105, 6, 95],⟨areaIndex (5,7,8),true,(17929/125000)⟩⟩,
   .regular ⟨.polynomial 21,[41, 22, 104, 13, 4, 115, 15],⟨areaIndex (0,8,9),true,(46993/200000)⟩⟩, .regular ⟨.polynomial 57,[45, 23, 105, 48, 10, 116, 16],⟨areaIndex (1,8,9),true,(134021/500000)⟩⟩,
   .regular ⟨.polynomial 22,[117, 10, 51, 122, 24, 111, 34],⟨areaIndex (3,5,7),true,(289273/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 107, 25, 44, 8, 3, 101],⟨areaIndex (2,7,8),true,(135883/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 108, 119, 12, 57, 110, 34],⟨areaIndex (3,5,8),true,(326483/1000000)⟩⟩, .regular ⟨.polynomial 27,[28, 109, 120, 13, 58, 111, 41],⟨areaIndex (2,7,9),true,(52743/250000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 110, 126, 4, 131, 8, 37],⟨areaIndex (1,2,7),true,(158999/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 132, 127],⟨areaIndex (1,2,3),true,(344999/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(344999/1000000)⟩, ⟨areaIndex (1,2,7),true,(158999/1000000)⟩, ⟨areaIndex (2,7,9),true,(52743/250000)⟩,
   ⟨areaIndex (3,5,8),true,(326483/1000000)⟩, ⟨areaIndex (2,7,8),true,(135883/1000000)⟩, ⟨areaIndex (3,5,7),true,(289273/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(134021/500000)⟩, ⟨areaIndex (0,8,9),true,(46993/200000)⟩, ⟨areaIndex (5,7,8),true,(17929/125000)⟩,
   ⟨areaIndex (1,3,5),true,(15789/25000)⟩, ⟨areaIndex (2,8,9),true,(251803/1000000)⟩, ⟨areaIndex (0,2,7),true,(186521/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[19, 52, 8],⟨areaIndex (1,5,7),true,(464273/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 7, 58],⟨areaIndex (1,5,9),true,(391779/500000)⟩⟩,
   .regular ⟨.polynomial 34,[130, 6, 119],⟨areaIndex (2,3,8),true,(321883/1000000)⟩⟩, .regular ⟨.polynomial 35,[126, 7, 11],⟨areaIndex (2,5,7),true,(74463/200000)⟩⟩,
   .regular ⟨.polynomial 59,[0, 103, 6],⟨areaIndex (5,7,9),false,(1617/8000)⟩⟩, .regular ⟨.polynomial 60,[10, 21, 0],⟨areaIndex (3,5,9),true,(234057/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 120, 118],⟨areaIndex (5,8,9),true,(41179/125000)⟩⟩, .support 61 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [17, 49] ⟨areaIndex (0,2,9),true,(80823/500000)⟩,
   .regular ⟨.polynomial 40,[8],⟨areaIndex (1,2,5),true,(344999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[118, 12, 29, 150, 56, 142, 8],⟨areaIndex (1,7,8),true,(28579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[47, 18, 59, 30, 2, 40, 12],⟨areaIndex (2,8,9),true,(271821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[117, 4, 18, 31, 117],⟨areaIndex (0,5,8),false,(15787/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(15787/50000)⟩, ⟨areaIndex (2,8,9),true,(271821/1000000)⟩, ⟨areaIndex (1,7,8),true,(28579/200000)⟩,
   ⟨areaIndex (1,2,5),true,(344999/1000000)⟩, ⟨areaIndex (0,2,9),true,(80823/500000)⟩, ⟨areaIndex (5,8,9),true,(41179/125000)⟩,
   ⟨areaIndex (3,5,9),true,(234057/1000000)⟩, ⟨areaIndex (5,7,9),false,(1617/8000)⟩, ⟨areaIndex (2,5,7),true,(74463/200000)⟩,
   ⟨areaIndex (2,3,8),true,(321883/1000000)⟩, ⟨areaIndex (1,5,9),true,(391779/500000)⟩, ⟨areaIndex (1,5,7),true,(464273/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[116, 28, 29, 145, 58, 153, 19],⟨areaIndex (0,7,8),true,(113429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[67, 16, 136, 10, 112, 7],⟨areaIndex (5,8,9),false,(402147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[113, 7, 3, 137, 5, 12],⟨areaIndex (1,5,8),true,(118743/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[114, 8, 4, 138, 150, 117],⟨areaIndex (1,8,9),false,(200299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,5, false⟩,[2, 128, 130, 24, 4, 122],⟨areaIndex (0,5,7),false,(136519/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,1,8, false⟩,[3, 129, 131, 25, 2, 1],⟨areaIndex (1,7,8),false,(80197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,9, false⟩,[4, 130, 132, 26, 16, 24],⟨areaIndex (1,7,9),true,(243191/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 6, 27],⟨areaIndex (0,5,8),false,(57843/200000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 10, 28],⟨areaIndex (1,5,7),true,(523813/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 2, 135],⟨areaIndex (1,5,9),true,(215001/250000)⟩⟩,
   .regular ⟨.polynomial 48,[124, 1, 136],⟨areaIndex (1,7,9),false,(334401/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 16, 1, 146, 122],⟨areaIndex (1,5,8),true,(123269/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(123269/500000)⟩, ⟨areaIndex (1,7,9),false,(334401/1000000)⟩, ⟨areaIndex (1,5,9),true,(215001/250000)⟩,
   ⟨areaIndex (1,5,7),true,(523813/1000000)⟩, ⟨areaIndex (0,5,8),false,(57843/200000)⟩, ⟨areaIndex (1,7,9),true,(243191/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(80197/500000)⟩, ⟨areaIndex (0,5,7),false,(136519/250000)⟩, ⟨areaIndex (1,8,9),false,(200299/500000)⟩,
   ⟨areaIndex (1,5,8),true,(118743/500000)⟩, ⟨areaIndex (5,8,9),false,(402147/1000000)⟩, ⟨areaIndex (0,7,8),true,(113429/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[3, 136, 14, 138, 1],⟨areaIndex (5,7,8),true,(185417/1000000)⟩⟩, .regular ⟨.polynomial 62,[71, 0, 12, 1, 7],⟨areaIndex (0,5,8),true,(72783/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(72783/250000)⟩, ⟨areaIndex (5,7,8),true,(185417/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 6)
    (index := areaIndex (0,5,8)) (low := (72783/250000))
    (high := (57843/200000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmppStage0
