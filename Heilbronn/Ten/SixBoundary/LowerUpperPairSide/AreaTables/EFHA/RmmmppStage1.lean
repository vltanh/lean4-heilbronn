module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(143593/500000)), ((21139/200000),(278873/500000)), ((214763/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((73049/500000),(5029/8000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39033/100000),(907/1000)), ((196269/500000),(8707/10000)), ((178999/1000000),(69567/100000)), ((87081/250000),(352177/500000)), ((71/100),(1)), ((119863/1000000),(371989/500000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(2489611/4000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,8),false,(17293988961/31250000000)⟩,
   ⟨areaIndex (2,7,9),false,(32867042093/62500000000)⟩, ⟨areaIndex (2,5,9),false,(222507973607/250000000000)⟩, ⟨areaIndex (2,3,9),false,(224520596469/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(480027041/500000000)⟩, ⟨areaIndex (1,5,9),false,(97293975471/100000000000)⟩, ⟨areaIndex (1,4,9),false,(889462175211/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(5029/8000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(175499753221/200000000000)⟩, ⟨areaIndex (1,2,9),false,(144309784649/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(209219272501/250000000000)⟩, ⟨areaIndex (0,2,9),false,(86235415123/125000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩, ⟨areaIndex (0,2,3),false,(416799883339/500000000000)⟩, ⟨areaIndex (0,1,2),false,(55705612013/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(138577506789/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(37394067/100000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(113110732551/500000000000)⟩,
   ⟨areaIndex (0,2,4),true,(43516180799/125000000000)⟩, ⟨areaIndex (0,2,3),true,(61761626913/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(110537824789/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (2489611/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (17293988961/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (32867042093/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (222507973607/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (224520596469/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480027041/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (97293975471/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (889462175211/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (5029/8000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (175499753221/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (144309784649/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (209219272501/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (86235415123/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (106407176803/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (416799883339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (55705612013/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (138577506789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (37394067/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (113110732551/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (43516180799/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (61761626913/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (110537824789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 7 8 0 1 3 5

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 7 8 0 2 3 5

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,3,5,7)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,5,7,8)

def clause8 : Clause := [(relation8.index facts false).getD []]

def terms9 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,3,5) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 0 3 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,4,5)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   clause9_holds S hbox hs,
   clause10_holds S hbox hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 34],⟨areaIndex (0,7,8),false,(59257/250000)⟩⟩, .regular ⟨.polynomial 0,[22, 54],⟨areaIndex (3,7,8),false,(59257/250000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 60, 41],⟨areaIndex (0,4,7),false,(325439/500000)⟩⟩, .regular ⟨.polynomial 2,[63, 56, 61, 58, 0],⟨areaIndex (0,3,8),true,(112449/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 38, 0, 43, 6],⟨areaIndex (0,3,7),true,(135523/1000000)⟩⟩, .regular ⟨.polynomial 4,[67, 40, 64, 46, 11],⟨areaIndex (0,5,8),true,(132969/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[74, 34, 56, 59, 72, 40, 26],⟨areaIndex (1,7,8),true,(9913/100000)⟩⟩, .regular ⟨.polynomial 6,[71, 35, 54, 60, 69, 41, 27],⟨areaIndex (2,7,8),true,(123339/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[28, 3, 44],⟨areaIndex (0,5,7),false,(325807/500000)⟩⟩, .regular ⟨.polynomial 8,[3, 62, 37],⟨areaIndex (0,5,7),true,(318969/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[70],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 10,[51],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,5,7),true,(318969/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(325807/500000)⟩, ⟨areaIndex (2,7,8),true,(123339/1000000)⟩, ⟨areaIndex (1,7,8),true,(9913/100000)⟩,
   ⟨areaIndex (0,5,8),true,(132969/1000000)⟩, ⟨areaIndex (0,3,7),true,(135523/1000000)⟩, ⟨areaIndex (0,3,8),true,(112449/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(325439/500000)⟩, ⟨areaIndex (3,7,8),false,(59257/250000)⟩, ⟨areaIndex (0,7,8),false,(59257/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 11,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 12,[59],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, true⟩,[36, 54, 71, 10, 4, 27],⟨areaIndex (1,3,7),false,(65181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[36, 52, 6, 11, 37, 73],⟨areaIndex (0,4,7),false,(605267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[37, 53, 7, 12, 85, 67],⟨areaIndex (1,3,7),true,(61417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[38, 54, 8, 13, 82, 65],⟨areaIndex (2,3,7),true,(26593/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[39, 55, 9, 14, 81, 6],⟨areaIndex (2,5,7),false,(647599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[3, 50, 73, 75, 80, 15],⟨areaIndex (0,3,8),true,(127457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[12, 49, 74, 15, 89, 71, 3],⟨areaIndex (1,3,8),true,(104197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 50, 75, 16, 86, 69, 3],⟨areaIndex (2,3,8),true,(229319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 58, 64, 0, 92, 91, 89],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (2,3,8),true,(229319/1000000)⟩, ⟨areaIndex (1,3,8),true,(104197/500000)⟩,
   ⟨areaIndex (0,3,8),true,(127457/1000000)⟩, ⟨areaIndex (2,5,7),false,(647599/1000000)⟩, ⟨areaIndex (2,3,7),true,(26593/200000)⟩,
   ⟨areaIndex (1,3,7),true,(61417/500000)⟩, ⟨areaIndex (0,4,7),false,(605267/1000000)⟩, ⟨areaIndex (1,3,7),false,(65181/125000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[11, 59, 65, 1, 86, 83],⟨areaIndex (0,5,8),true,(140747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[12, 60, 66, 2, 86, 44, 42],⟨areaIndex (0,8,9),false,(571257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[13, 61, 67, 3, 42, 40],⟨areaIndex (1,2,8),false,(26441/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[14, 62, 68, 4, 78, 37, 34],⟨areaIndex (1,8,9),false,(617467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 63, 69, 5, 15],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[16, 64, 70, 6, 34, 33],⟨areaIndex (2,8,9),false,(114207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[17, 65, 71, 7, 15, 16],⟨areaIndex (3,4,8),false,(542147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[18, 66, 72, 8, 18],⟨areaIndex (3,5,8),false,(584681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[19, 67, 73, 9, 37, 20],⟨areaIndex (3,8,9),false,(602427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 63, 67, 72, 93, 12],⟨areaIndex (0,3,7),true,(8807/62500)⟩⟩,
   .regular ⟨.polynomial 13,[27, 68],⟨areaIndex (1,3,5),true,(34949/50000)⟩⟩, .regular ⟨.polynomial 14,[27, 69],⟨areaIndex (2,3,5),true,(723189/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(723189/1000000)⟩, ⟨areaIndex (1,3,5),true,(34949/50000)⟩, ⟨areaIndex (0,3,7),true,(8807/62500)⟩,
   ⟨areaIndex (3,8,9),false,(602427/1000000)⟩, ⟨areaIndex (3,5,8),false,(584681/1000000)⟩, ⟨areaIndex (3,4,8),false,(542147/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(114207/200000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,8,9),false,(617467/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(26441/50000)⟩, ⟨areaIndex (0,8,9),false,(571257/1000000)⟩, ⟨areaIndex (0,5,8),true,(140747/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 14,[23, 70],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩, .regular ⟨.polynomial 15,[57, 3, 73],⟨areaIndex (0,5,7),false,(25849/40000)⟩⟩,
   .regular ⟨.polynomial 16,[107, 97, 104, 102, 27],⟨areaIndex (0,2,5),true,(71501/250000)⟩⟩, .regular ⟨.polynomial 17,[98, 92, 5, 14, 1],⟨areaIndex (0,3,8),true,(26113/200000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 5, 106, 92, 29],⟨areaIndex (1,2,5),true,(240699/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 87, 92, 5, 45],⟨areaIndex (1,2,3),true,(100717/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[102, 76, 2, 81, 11],⟨areaIndex (0,3,7),true,(70723/500000)⟩⟩, .regular ⟨.polynomial 20,[8, 77, 21, 79, 11],⟨areaIndex (1,3,7),true,(144327/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 78, 21, 80, 12],⟨areaIndex (2,3,7),true,(75753/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 80, 104, 86, 32],⟨areaIndex (0,5,8),true,(4973/31250)⟩⟩,
   .regular ⟨.polynomial 22,[89, 81, 87, 84, 17],⟨areaIndex (4,5,8),true,(48499/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 88, 81, 8, 100, 11, 27],⟨areaIndex (0,3,8),true,(4131/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(4131/25000)⟩, ⟨areaIndex (4,5,8),true,(48499/500000)⟩, ⟨areaIndex (0,5,8),true,(4973/31250)⟩,
   ⟨areaIndex (2,3,7),true,(75753/500000)⟩, ⟨areaIndex (1,3,7),true,(144327/1000000)⟩, ⟨areaIndex (0,3,7),true,(70723/500000)⟩,
   ⟨areaIndex (1,2,3),true,(100717/1000000)⟩, ⟨areaIndex (1,2,5),true,(240699/1000000)⟩, ⟨areaIndex (0,3,8),true,(26113/200000)⟩,
   ⟨areaIndex (0,2,5),true,(71501/250000)⟩, ⟨areaIndex (0,5,7),false,(25849/40000)⟩, ⟨areaIndex (2,7,8),false,(6143/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[116, 76, 13, 101, 114, 82, 68],⟨areaIndex (1,7,8),true,(99657/1000000)⟩⟩, .regular ⟨.polynomial 6,[113, 77, 13, 102, 10, 83, 69],⟨areaIndex (2,7,8),true,(132741/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[70, 7, 86],⟨areaIndex (0,5,7),false,(645691/1000000)⟩⟩, .regular ⟨.polynomial 24,[71, 5, 86],⟨areaIndex (0,3,8),false,(442001/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[72, 4, 6],⟨areaIndex (3,5,8),false,(555761/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 106, 81],⟨areaIndex (0,5,7),true,(21571/62500)⟩⟩,
   .regular ⟨.polynomial 25,[97, 95, 7],⟨areaIndex (2,4,5),true,(141499/500000)⟩⟩, .regular ⟨.polynomial 26,[0],⟨areaIndex (2,4,9),false,(358501/500000)⟩⟩,
   .regular ⟨.polynomial 11,[20],⟨areaIndex (3,4,5),false,(276811/1000000)⟩⟩, .regular ⟨.polynomial 12,[2],⟨areaIndex (2,3,4),false,(358501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,3, true⟩,[78, 94, 4, 15, 78],⟨areaIndex (0,3,7),false,(442001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[79, 95, 5, 16, 20, 46],⟨areaIndex (2,5,7),false,(317589/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(317589/500000)⟩, ⟨areaIndex (0,3,7),false,(442001/1000000)⟩, ⟨areaIndex (2,3,4),false,(358501/500000)⟩,
   ⟨areaIndex (3,4,5),false,(276811/1000000)⟩, ⟨areaIndex (2,4,9),false,(358501/500000)⟩, ⟨areaIndex (2,4,5),true,(141499/500000)⟩,
   ⟨areaIndex (0,5,7),true,(21571/62500)⟩, ⟨areaIndex (3,5,8),false,(555761/1000000)⟩, ⟨areaIndex (0,3,8),false,(442001/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(645691/1000000)⟩, ⟨areaIndex (2,7,8),true,(132741/1000000)⟩, ⟨areaIndex (1,7,8),true,(99657/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[9, 88, 113, 14, 128, 25, 16],⟨areaIndex (1,3,8),true,(112599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[10, 89, 114, 15, 125, 25, 16],⟨areaIndex (2,3,8),true,(247607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[4, 101, 106, 17, 123, 81, 80],⟨areaIndex (0,7,9),false,(185463/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[5, 102, 107, 18, 79, 78],⟨areaIndex (1,2,7),false,(5317/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[6, 103, 108, 19, 115, 74, 72],⟨areaIndex (1,7,9),false,(737967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[52, 100, 106, 3, 7, 8],⟨areaIndex (3,4,8),false,(261657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 96, 100, 105, 126, 18],⟨areaIndex (0,3,7),true,(76349/500000)⟩⟩, .regular ⟨.polynomial 13,[18, 101],⟨areaIndex (1,3,5),true,(699507/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 102],⟨areaIndex (2,3,5),true,(732591/1000000)⟩⟩, .regular ⟨.polynomial 15,[89, 2, 105],⟨areaIndex (0,5,7),false,(634439/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[139, 2, 136, 28, 59],⟨areaIndex (1,2,5),true,(48641/200000)⟩⟩, .regular ⟨.polynomial 19,[0, 117, 122, 2, 75],⟨areaIndex (1,2,3),true,(101961/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(101961/1000000)⟩, ⟨areaIndex (1,2,5),true,(48641/200000)⟩, ⟨areaIndex (0,5,7),false,(634439/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(732591/1000000)⟩, ⟨areaIndex (1,3,5),true,(699507/1000000)⟩, ⟨areaIndex (0,3,7),true,(76349/500000)⟩,
   ⟨areaIndex (3,4,8),false,(261657/500000)⟩, ⟨areaIndex (1,7,9),false,(737967/1000000)⟩, ⟨areaIndex (1,2,7),false,(5317/8000)⟩,
   ⟨areaIndex (0,7,9),false,(185463/250000)⟩, ⟨areaIndex (2,3,8),true,(247607/1000000)⟩, ⟨areaIndex (1,3,8),true,(112599/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 27,[136, 109, 132, 118, 14],⟨areaIndex (0,3,9),true,(6103/50000)⟩⟩, .regular ⟨.polynomial 20,[5, 107, 12, 109, 20],⟨areaIndex (1,3,7),true,(77369/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 108, 12, 110, 21],⟨areaIndex (2,3,7),true,(20503/125000)⟩⟩, .regular ⟨.polynomial 23,[8, 116, 109, 36, 128, 6, 15],⟨areaIndex (0,3,8),true,(34299/200000)⟩⟩,
   .regular ⟨.polynomial 5,[144, 104, 8, 129, 142, 110, 96],⟨areaIndex (1,7,8),true,(1558/15625)⟩⟩, .regular ⟨.polynomial 6,[141, 105, 8, 130, 38, 111, 97],⟨areaIndex (2,7,8),true,(66867/500000)⟩⟩,
   .regular ⟨.polynomial 24,[98, 2, 32],⟨areaIndex (3,5,8),false,(274753/500000)⟩⟩, .regular ⟨.polynomial 11,[10],⟨areaIndex (3,4,5),false,(267409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[100, 116, 26, 13, 41, 67],⟨areaIndex (2,5,7),false,(623583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[11, 109, 134, 35, 149, 13, 7],⟨areaIndex (1,3,8),true,(232437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 110, 135, 36, 146, 13, 7],⟨areaIndex (2,3,8),true,(129769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[70, 118, 124, 0, 25, 3],⟨areaIndex (3,4,8),false,(514833/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(514833/1000000)⟩, ⟨areaIndex (2,3,8),true,(129769/500000)⟩, ⟨areaIndex (1,3,8),true,(232437/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(623583/1000000)⟩, ⟨areaIndex (3,4,5),false,(267409/1000000)⟩, ⟨areaIndex (3,5,8),false,(274753/500000)⟩,
   ⟨areaIndex (2,7,8),true,(66867/500000)⟩, ⟨areaIndex (1,7,8),true,(1558/15625)⟩, ⟨areaIndex (0,3,8),true,(34299/200000)⟩,
   ⟨areaIndex (2,3,7),true,(20503/125000)⟩, ⟨areaIndex (1,3,7),true,(77369/500000)⟩, ⟨areaIndex (0,3,9),true,(6103/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 114, 118, 123, 144, 8],⟨areaIndex (0,3,7),true,(156343/1000000)⟩⟩, .regular ⟨.polynomial 13,[8, 119],⟨areaIndex (1,3,5),true,(349781/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 120],⟨areaIndex (2,3,5),true,(45849/62500)⟩⟩, .regular ⟨.polynomial 15,[107, 2, 123],⟨areaIndex (0,5,7),false,(315397/500000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 106, 155, 15, 148],⟨areaIndex (0,1,9),false,(368631/1000000)⟩⟩, .regular ⟨.polynomial 29,[149, 143, 16, 146, 109],⟨areaIndex (0,4,9),true,(153877/500000)⟩⟩,
   .regular ⟨.polynomial 18,[159, 4, 156, 18, 79],⟨areaIndex (1,2,5),true,(609/2500)⟩⟩, .regular ⟨.polynomial 19,[0, 137, 142, 4, 95],⟨areaIndex (1,2,3),true,(51053/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 126, 10, 128, 13],⟨areaIndex (1,3,7),true,(78867/500000)⟩⟩, .regular ⟨.polynomial 21,[6, 127, 10, 129, 14],⟨areaIndex (2,3,7),true,(84039/500000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 135, 128, 55, 147, 7, 13],⟨areaIndex (0,3,8),true,(10961/62500)⟩⟩, .regular ⟨.polynomial 5,[163, 123, 9, 148, 161, 129, 115],⟨areaIndex (1,7,8),true,(49859/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(49859/500000)⟩, ⟨areaIndex (0,3,8),true,(10961/62500)⟩, ⟨areaIndex (2,3,7),true,(84039/500000)⟩,
   ⟨areaIndex (1,3,7),true,(78867/500000)⟩, ⟨areaIndex (1,2,3),true,(51053/500000)⟩, ⟨areaIndex (1,2,5),true,(609/2500)⟩,
   ⟨areaIndex (0,4,9),true,(153877/500000)⟩, ⟨areaIndex (0,1,9),false,(368631/1000000)⟩, ⟨areaIndex (0,5,7),false,(315397/500000)⟩,
   ⟨areaIndex (2,3,5),true,(45849/62500)⟩, ⟨areaIndex (1,3,5),true,(349781/500000)⟩, ⟨areaIndex (0,3,7),true,(156343/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[160, 124, 9, 149, 57, 130, 116],⟨areaIndex (2,7,8),true,(133839/1000000)⟩⟩, .regular ⟨.polynomial 24,[117, 2, 51],⟨areaIndex (3,5,8),false,(873/1600)⟩⟩,
   .regular ⟨.polynomial 30,[139, 1, 126],⟨areaIndex (2,5,7),true,(319839/1000000)⟩⟩, .regular ⟨.polynomial 11,[12],⟨areaIndex (3,4,5),false,(16651/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[120, 136, 46, 15, 61, 87],⟨areaIndex (2,5,7),false,(309913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[13, 129, 154, 55, 169, 15, 8],⟨areaIndex (1,3,8),true,(23367/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 130, 155, 56, 166, 15, 8],⟨areaIndex (2,3,8),true,(131547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[90, 139, 4, 9, 172, 171, 169],⟨areaIndex (0,1,7),true,(113509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[91, 139, 145, 1, 46, 4],⟨areaIndex (3,4,8),false,(256391/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 135, 139, 144, 165, 10],⟨areaIndex (0,3,7),true,(157673/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 140],⟨areaIndex (1,3,5),true,(43723/62500)⟩⟩, .regular ⟨.polynomial 14,[10, 141],⟨areaIndex (2,3,5),true,(733689/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(733689/1000000)⟩, ⟨areaIndex (1,3,5),true,(43723/62500)⟩, ⟨areaIndex (0,3,7),true,(157673/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(256391/500000)⟩, ⟨areaIndex (0,1,7),true,(113509/1000000)⟩, ⟨areaIndex (2,3,8),true,(131547/500000)⟩,
   ⟨areaIndex (1,3,8),true,(23367/100000)⟩, ⟨areaIndex (2,5,7),false,(309913/500000)⟩, ⟨areaIndex (3,4,5),false,(16651/62500)⟩,
   ⟨areaIndex (2,5,7),true,(319839/1000000)⟩, ⟨areaIndex (3,5,8),false,(873/1600)⟩, ⟨areaIndex (2,7,8),true,(133839/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[128, 2, 144],⟨areaIndex (0,5,7),false,(78683/125000)⟩⟩, .regular ⟨.polynomial 18,[178, 2, 175, 17, 98],⟨areaIndex (1,2,5),true,(121823/500000)⟩⟩,
   .regular ⟨.polynomial 31,[176, 159, 175, 3, 99],⟨areaIndex (1,5,9),true,(120439/500000)⟩⟩, .regular ⟨.polynomial 19,[1, 157, 162, 3, 115],⟨areaIndex (1,2,3),true,(51061/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 146, 10, 148, 14],⟨areaIndex (1,3,7),true,(159067/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 147, 10, 149, 15],⟨areaIndex (2,3,7),true,(84949/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 155, 148, 75, 167, 6, 13],⟨areaIndex (0,3,8),true,(88327/500000)⟩⟩, .regular ⟨.polynomial 5,[183, 143, 8, 168, 181, 149, 135],⟨areaIndex (1,7,8),true,(99719/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[180, 144, 8, 169, 77, 150, 136],⟨areaIndex (2,7,8),true,(2677/20000)⟩⟩, .regular ⟨.polynomial 24,[137, 2, 71],⟨areaIndex (3,5,8),false,(544347/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[10],⟨areaIndex (3,4,5),false,(266311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[139, 155, 65, 13, 80, 106],⟨areaIndex (2,5,7),false,(77307/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(77307/125000)⟩, ⟨areaIndex (3,4,5),false,(266311/1000000)⟩, ⟨areaIndex (3,5,8),false,(544347/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(2677/20000)⟩, ⟨areaIndex (1,7,8),true,(99719/1000000)⟩, ⟨areaIndex (0,3,8),true,(88327/500000)⟩,
   ⟨areaIndex (2,3,7),true,(84949/500000)⟩, ⟨areaIndex (1,3,7),true,(159067/1000000)⟩, ⟨areaIndex (1,2,3),true,(51061/500000)⟩,
   ⟨areaIndex (1,5,9),true,(120439/500000)⟩, ⟨areaIndex (1,2,5),true,(121823/500000)⟩, ⟨areaIndex (0,5,7),false,(78683/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[11, 148, 173, 74, 188, 13, 7],⟨areaIndex (1,3,8),true,(234183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 149, 174, 75, 185, 13, 7],⟨areaIndex (2,3,8),true,(264593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[109, 157, 163, 0, 64, 3],⟨areaIndex (3,4,8),false,(512007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 153, 157, 162, 183, 8],⟨areaIndex (0,3,7),true,(158143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[6, 152, 158, 160, 17, 3],⟨areaIndex (1,3,7),true,(19941/125000)⟩⟩, .regular ⟨.polynomial 13,[9, 159],⟨areaIndex (1,3,5),true,(699569/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 160],⟨areaIndex (2,3,5),true,(7337/10000)⟩⟩, .regular ⟨.polynomial 15,[147, 3, 163],⟨areaIndex (0,5,7),false,(314497/500000)⟩⟩,
   .regular ⟨.polynomial 18,[197, 2, 194, 16, 117],⟨areaIndex (1,2,5),true,(243651/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 175, 180, 2, 133],⟨areaIndex (1,2,3),true,(25531/250000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 176, 181, 3, 146],⟨areaIndex (2,5,9),true,(13097/100000)⟩⟩, .regular ⟨.polynomial 32,[4, 168, 177, 171, 73],⟨areaIndex (3,5,9),true,(26807/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(26807/250000)⟩, ⟨areaIndex (2,5,9),true,(13097/100000)⟩, ⟨areaIndex (1,2,3),true,(25531/250000)⟩,
   ⟨areaIndex (1,2,5),true,(243651/1000000)⟩, ⟨areaIndex (0,5,7),false,(314497/500000)⟩, ⟨areaIndex (2,3,5),true,(7337/10000)⟩,
   ⟨areaIndex (1,3,5),true,(699569/1000000)⟩, ⟨areaIndex (1,3,7),true,(19941/125000)⟩, ⟨areaIndex (0,3,7),true,(158143/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(512007/1000000)⟩, ⟨areaIndex (2,3,8),true,(264593/1000000)⟩, ⟨areaIndex (1,3,8),true,(234183/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[5, 166, 10, 168, 14],⟨areaIndex (2,3,7),true,(34111/200000)⟩⟩, .regular ⟨.polynomial 33,[4, 168, 7, 174, 120],⟨areaIndex (1,5,8),true,(146679/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 175, 168, 95, 187, 7, 14],⟨areaIndex (0,3,8),true,(88559/500000)⟩⟩, .regular ⟨.polynomial 6,[199, 163, 8, 188, 96, 169, 155],⟨areaIndex (2,7,8),true,(133851/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[156, 1, 90],⟨areaIndex (3,5,8),false,(543883/1000000)⟩⟩, .regular ⟨.polynomial 34,[3, 21, 165],⟨areaIndex (1,5,7),true,(169699/500000)⟩⟩,
   .regular ⟨.polynomial 30,[179, 2, 166],⟨areaIndex (2,5,7),true,(319851/1000000)⟩⟩, .regular ⟨.polynomial 11,[12],⟨areaIndex (3,4,5),false,(2663/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[160, 176, 86, 16, 101, 127],⟨areaIndex (2,5,7),false,(154493/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[13, 169, 194, 95, 209, 15, 16],⟨areaIndex (1,3,8),true,(234361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 170, 195, 96, 206, 15, 9],⟨areaIndex (2,3,8),true,(33141/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[130, 179, 4, 10, 130],⟨areaIndex (2,3,7),false,(494149/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(494149/1000000)⟩, ⟨areaIndex (2,3,8),true,(33141/125000)⟩, ⟨areaIndex (1,3,8),true,(234361/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(154493/250000)⟩, ⟨areaIndex (3,4,5),false,(2663/10000)⟩, ⟨areaIndex (2,5,7),true,(319851/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(169699/500000)⟩, ⟨areaIndex (3,5,8),false,(543883/1000000)⟩, ⟨areaIndex (2,7,8),true,(133851/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(88559/500000)⟩, ⟨areaIndex (1,5,8),true,(146679/1000000)⟩, ⟨areaIndex (2,3,7),true,(34111/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[131, 180, 5, 11, 149, 132],⟨areaIndex (3,7,9),false,(474889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[132, 180, 186, 2, 15, 156],⟨areaIndex (1,3,8),false,(110529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[133, 181, 187, 3, 88, 6],⟨areaIndex (3,4,8),false,(255869/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 177, 181, 186, 207, 12],⟨areaIndex (0,3,7),true,(158311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[11, 176, 182, 184, 22, 6],⟨areaIndex (1,3,7),true,(31939/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[12, 177, 183, 185, 22, 6],⟨areaIndex (2,3,7),true,(21349/125000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 184],⟨areaIndex (2,3,5),true,(733701/1000000)⟩⟩, .regular ⟨.polynomial 15,[171, 3, 187],⟨areaIndex (0,5,7),false,(314413/500000)⟩⟩,
   .regular ⟨.polynomial 35,[212, 26, 141, 12, 172],⟨areaIndex (1,3,4),true,(229517/500000)⟩⟩, .regular ⟨.polynomial 23,[5, 194, 187, 114, 206, 2, 12],⟨areaIndex (0,3,8),true,(88641/500000)⟩⟩,
   .regular ⟨.polynomial 24,[174, 0, 108],⟨areaIndex (3,5,8),false,(543719/1000000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (0,1,4),false,(270483/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(270483/500000)⟩, ⟨areaIndex (3,5,8),false,(543719/1000000)⟩, ⟨areaIndex (0,3,8),true,(88641/500000)⟩,
   ⟨areaIndex (1,3,4),true,(229517/500000)⟩, ⟨areaIndex (0,5,7),false,(314413/500000)⟩, ⟨areaIndex (2,3,5),true,(733701/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(21349/125000)⟩, ⟨areaIndex (1,3,7),true,(31939/200000)⟩, ⟨areaIndex (0,3,7),true,(158311/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(255869/500000)⟩, ⟨areaIndex (1,3,8),false,(110529/200000)⟩, ⟨areaIndex (3,7,9),false,(474889/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 37 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [212, 0] ⟨areaIndex (1,4,7),true,(131463/1000000)⟩, .regular ⟨.polynomial 11,[6],⟨areaIndex (3,4,5),false,(266299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[178, 194, 104, 10, 119, 145],⟨areaIndex (2,5,7),false,(308899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[7, 187, 212, 113, 227, 33, 10],⟨areaIndex (1,3,8),true,(117213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[8, 188, 213, 114, 224, 9, 10],⟨areaIndex (2,3,8),true,(6633/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[9, 189, 214, 115, 88, 29, 194],⟨areaIndex (3,8,9),true,(49701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[149, 197, 203, 1, 104, 4],⟨areaIndex (3,4,8),false,(255821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 193, 197, 202, 223, 9],⟨areaIndex (0,3,7),true,(15837/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[9, 192, 198, 200, 38, 4],⟨areaIndex (1,3,7),true,(79877/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[10, 193, 199, 201, 14, 4],⟨areaIndex (2,3,7),true,(42719/250000)⟩⟩,
   .regular ⟨.polynomial 15,[186, 2, 202],⟨areaIndex (0,5,7),false,(628767/1000000)⟩⟩, .regular ⟨.polynomial 38,[236, 14, 234, 37, 156],⟨areaIndex (1,2,4),true,(176401/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(176401/1000000)⟩, ⟨areaIndex (0,5,7),false,(628767/1000000)⟩, ⟨areaIndex (2,3,7),true,(42719/250000)⟩,
   ⟨areaIndex (1,3,7),true,(79877/500000)⟩, ⟨areaIndex (0,3,7),true,(15837/100000)⟩, ⟨areaIndex (3,4,8),false,(255821/500000)⟩,
   ⟨areaIndex (3,8,9),true,(49701/500000)⟩, ⟨areaIndex (2,3,8),true,(6633/25000)⟩, ⟨areaIndex (1,3,8),true,(117213/500000)⟩,
   ⟨areaIndex (2,5,7),false,(308899/500000)⟩, ⟨areaIndex (3,4,5),false,(266299/1000000)⟩, ⟨areaIndex (1,4,7),true,(131463/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[235, 217, 233, 15, 157],⟨areaIndex (1,4,9),true,(34621/200000)⟩⟩, .regular ⟨.polynomial 23,[5, 210, 203, 130, 222, 18, 10],⟨areaIndex (0,3,8),true,(177341/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[230, 190, 12],⟨areaIndex (0,4,5),false,(113109/250000)⟩⟩, .regular ⟨.polynomial 24,[191, 1, 125],⟨areaIndex (3,5,8),false,(27183/50000)⟩⟩,
   .regular ⟨.polynomial 41,[1],⟨areaIndex (0,1,5),false,(113109/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[193, 209, 119, 9, 162, 0],⟨areaIndex (0,1,7),false,(173603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[194, 210, 120, 10, 135, 161],⟨areaIndex (2,5,7),false,(308869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[195, 210, 129, 5, 164, 2],⟨areaIndex (0,1,8),false,(282539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[9, 204, 229, 130, 244, 50, 11],⟨areaIndex (1,3,8),true,(234449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[10, 205, 230, 131, 241, 26, 11],⟨areaIndex (2,3,8),true,(66347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[189, 213, 44, 1, 229, 224, 47],⟨areaIndex (2,8,9),true,(10199/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[166, 214, 220, 1, 121, 21],⟨areaIndex (3,4,8),false,(511609/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(511609/1000000)⟩, ⟨areaIndex (2,8,9),true,(10199/100000)⟩, ⟨areaIndex (2,3,8),true,(66347/250000)⟩,
   ⟨areaIndex (1,3,8),true,(234449/1000000)⟩, ⟨areaIndex (0,1,8),false,(282539/1000000)⟩, ⟨areaIndex (2,5,7),false,(308869/500000)⟩,
   ⟨areaIndex (0,1,7),false,(173603/500000)⟩, ⟨areaIndex (0,1,5),false,(113109/250000)⟩, ⟨areaIndex (3,5,8),false,(27183/50000)⟩,
   ⟨areaIndex (0,4,5),false,(113109/250000)⟩, ⟨areaIndex (0,3,8),true,(177341/1000000)⟩, ⟨areaIndex (1,4,9),true,(34621/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 210, 214, 219, 240, 10],⟨areaIndex (0,3,7),true,(158391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[9, 209, 215, 217, 55, 4],⟨areaIndex (1,3,7),true,(6391/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[10, 210, 216, 218, 31, 4],⟨areaIndex (2,3,7),true,(85453/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[11, 211, 217, 219, 229, 52, 4],⟨areaIndex (2,7,9),true,(101033/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[204, 3, 220],⟨areaIndex (0,5,7),false,(314373/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 226, 219, 146, 238, 34, 10],⟨areaIndex (0,3,8),true,(177361/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[206, 0, 140],⟨areaIndex (3,5,8),false,(13591/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, true⟩,[207, 223, 133, 6, 212, 210],⟨areaIndex (0,2,7),false,(147027/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[208, 224, 134, 7, 149, 175],⟨areaIndex (2,5,7),false,(154429/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[209, 224, 143, 3, 254, 238, 78],⟨areaIndex (1,8,9),true,(122799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[210, 225, 144, 4, 19, 32],⟨areaIndex (4,5,8),false,(327609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[6, 219, 244, 145, 259, 65, 9],⟨areaIndex (1,3,8),true,(234457/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(234457/1000000)⟩, ⟨areaIndex (4,5,8),false,(327609/1000000)⟩, ⟨areaIndex (1,8,9),true,(122799/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(154429/250000)⟩, ⟨areaIndex (0,2,7),false,(147027/200000)⟩, ⟨areaIndex (3,5,8),false,(13591/25000)⟩,
   ⟨areaIndex (0,3,8),true,(177361/1000000)⟩, ⟨areaIndex (0,5,7),false,(314373/500000)⟩, ⟨areaIndex (2,7,9),true,(101033/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(85453/500000)⟩, ⟨areaIndex (1,3,7),true,(6391/40000)⟩, ⟨areaIndex (0,3,7),true,(158391/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[7, 220, 245, 146, 256, 41, 9],⟨areaIndex (2,3,8),true,(265413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[180, 228, 234, 0, 135, 35],⟨areaIndex (3,4,8),false,(127899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 224, 228, 233, 254, 8],⟨areaIndex (0,3,7),true,(158399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[1, 225, 229, 234, 37, 4],⟨areaIndex (4,5,7),false,(25691/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[9, 224, 230, 232, 70, 4],⟨areaIndex (1,3,7),true,(79891/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,9, false⟩,[10, 225, 231, 233, 246, 86, 7],⟨areaIndex (1,7,9),true,(24679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[11, 226, 232, 234, 47, 5],⟨areaIndex (2,3,7),true,(170917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[12, 227, 233, 235, 141, 144, 242],⟨areaIndex (2,4,7),false,(407367/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[220, 5, 236],⟨areaIndex (0,5,7),false,(314369/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 245, 240],⟨areaIndex (2,3,4),true,(356917/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[271, 16, 178, 266, 191],⟨areaIndex (0,2,8),true,(669/5000)⟩⟩, .regular ⟨.polynomial 23,[8, 244, 237, 164, 256, 52, 14],⟨areaIndex (0,3,8),true,(177369/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(177369/1000000)⟩, ⟨areaIndex (0,2,8),true,(669/5000)⟩, ⟨areaIndex (2,3,4),true,(356917/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(314369/500000)⟩, ⟨areaIndex (2,4,7),false,(407367/1000000)⟩, ⟨areaIndex (2,3,7),true,(170917/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(24679/200000)⟩, ⟨areaIndex (1,3,7),true,(79891/500000)⟩, ⟨areaIndex (4,5,7),false,(25691/100000)⟩,
   ⟨areaIndex (0,3,7),true,(158399/1000000)⟩, ⟨areaIndex (3,4,8),false,(127899/250000)⟩, ⟨areaIndex (2,3,8),true,(265413/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[225, 0, 242],⟨areaIndex (0,4,8),false,(380509/1000000)⟩⟩, .regular ⟨.polynomial 24,[225, 1, 240],⟨areaIndex (0,5,8),false,(52971/125000)⟩⟩,
   .regular ⟨.polynomial 24,[226, 2, 160],⟨areaIndex (3,5,8),false,(33977/62500)⟩⟩, .regular ⟨.polynomial 45,[243, 0, 241],⟨areaIndex (5,7,8),false,(5588/15625)⟩⟩,
   .regular ⟨.polynomial 12,[6],⟨areaIndex (2,4,5),false,(643083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[230, 247, 264, 5, 227, 246],⟨areaIndex (4,8,9),false,(292729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[230, 246, 156, 15, 231, 267],⟨areaIndex (0,4,7),false,(290549/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[231, 247, 157, 16, 278, 223, 259],⟨areaIndex (1,4,7),false,(295117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[232, 248, 158, 17, 278, 223],⟨areaIndex (1,5,7),false,(139503/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[233, 249, 159, 18, 174, 200],⟨areaIndex (2,5,7),false,(154427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[234, 249, 168, 10, 239, 237],⟨areaIndex (0,2,8),false,(278863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[235, 250, 169, 11, 142, 269],⟨areaIndex (0,8,9),true,(97427/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(97427/1000000)⟩, ⟨areaIndex (0,2,8),false,(278863/500000)⟩, ⟨areaIndex (2,5,7),false,(154427/250000)⟩,
   ⟨areaIndex (1,5,7),false,(139503/200000)⟩, ⟨areaIndex (1,4,7),false,(295117/500000)⟩, ⟨areaIndex (0,4,7),false,(290549/500000)⟩,
   ⟨areaIndex (4,8,9),false,(292729/500000)⟩, ⟨areaIndex (2,4,5),false,(643083/1000000)⟩, ⟨areaIndex (5,7,8),false,(5588/15625)⟩,
   ⟨areaIndex (3,5,8),false,(33977/62500)⟩, ⟨areaIndex (0,5,8),false,(52971/125000)⟩, ⟨areaIndex (0,4,8),false,(380509/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[236, 251, 170, 12, 285, 86, 87],⟨areaIndex (1,2,8),true,(125009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[237, 252, 171, 13, 283, 228],⟨areaIndex (1,5,8),false,(447267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[238, 253, 172, 14, 283, 267, 107],⟨areaIndex (1,8,9),true,(122801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[239, 254, 173, 15, 180, 206],⟨areaIndex (2,5,8),false,(8651/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[240, 255, 174, 16, 49, 62],⟨areaIndex (4,5,8),false,(65521/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[20, 249, 274, 175, 289, 95, 24],⟨areaIndex (1,3,8),true,(11723/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[21, 250, 275, 176, 286, 71, 23],⟨areaIndex (2,3,8),true,(132711/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[210, 258, 264, 0, 21, 14],⟨areaIndex (2,4,8),false,(342731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[211, 259, 265, 1, 166, 66],⟨areaIndex (3,4,8),false,(63949/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[212, 260, 266, 2, 25, 264, 29],⟨areaIndex (4,7,8),false,(312033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[1, 256, 260, 265, 290, 289, 23],⟨areaIndex (0,2,7),true,(48337/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 257, 261, 266, 287, 23],⟨areaIndex (0,3,7),true,(79201/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(79201/500000)⟩, ⟨areaIndex (0,2,7),true,(48337/250000)⟩, ⟨areaIndex (4,7,8),false,(312033/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(63949/125000)⟩, ⟨areaIndex (2,4,8),false,(342731/1000000)⟩, ⟨areaIndex (2,3,8),true,(132711/500000)⟩,
   ⟨areaIndex (1,3,8),true,(11723/50000)⟩, ⟨areaIndex (4,5,8),false,(65521/200000)⟩, ⟨areaIndex (2,5,8),false,(8651/25000)⟩,
   ⟨areaIndex (1,8,9),true,(122801/1000000)⟩, ⟨areaIndex (1,5,8),false,(447267/1000000)⟩, ⟨areaIndex (1,2,8),true,(125009/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[3, 258, 262, 267, 3],⟨areaIndex (3,4,7),false,(40699/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[4, 259, 263, 268, 269, 22],⟨areaIndex (3,5,7),false,(164539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[5, 260, 264, 269, 72, 9],⟨areaIndex (4,5,7),false,(256907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[6, 261, 265, 270, 198, 21],⟨areaIndex (7,8,9),false,(48983/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,0,9, false⟩,[25, 260, 266, 268, 159, 286, 16],⟨areaIndex (0,7,9),true,(9309/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,2, false⟩,[26, 261, 267, 269, 103, 104, 16],⟨areaIndex (1,2,7),true,(521/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[27, 262, 268, 270, 108, 12],⟨areaIndex (1,3,7),true,(31957/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,8, false⟩,[28, 263, 269, 271, 89, 101],⟨areaIndex (1,7,8),false,(338469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[29, 264, 270, 272, 85, 13],⟨areaIndex (2,3,7),true,(170921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[30, 265, 271, 273, 179, 182, 280],⟨areaIndex (2,4,7),false,(407363/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(407363/1000000)⟩, ⟨areaIndex (2,3,7),true,(170921/1000000)⟩, ⟨areaIndex (1,7,8),false,(338469/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(31957/200000)⟩, ⟨areaIndex (1,2,7),true,(521/4000)⟩, ⟨areaIndex (0,7,9),true,(9309/62500)⟩,
   ⟨areaIndex (7,8,9),false,(48983/100000)⟩, ⟨areaIndex (4,5,7),false,(256907/1000000)⟩, ⟨areaIndex (3,5,7),false,(164539/500000)⟩,
   ⟨areaIndex (3,4,7),false,(40699/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(55705612013/250000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(110537824789/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(270483/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(113109/250000)⟩, ⟨areaIndex (0,1,7),true,(113509/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(173603/500000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,8),false,(282539/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(368631/1000000)⟩, ⟨areaIndex (0,2,3),true,(61761626913/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(416799883339/500000000000)⟩, ⟨areaIndex (0,2,4),true,(43516180799/125000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩,
   ⟨areaIndex (0,2,5),true,(71501/250000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(48337/250000)⟩,
   ⟨areaIndex (0,2,7),false,(147027/200000)⟩, ⟨areaIndex (0,2,8),true,(669/5000)⟩, ⟨areaIndex (0,2,8),false,(278863/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(86235415123/125000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(209219272501/250000000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(79201/500000)⟩, ⟨areaIndex (0,3,7),false,(442001/1000000)⟩, ⟨areaIndex (0,3,8),true,(177369/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(442001/1000000)⟩, ⟨areaIndex (0,3,9),true,(6103/50000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(113109/250000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),false,(290549/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(380509/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(153877/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(21571/62500)⟩,
   ⟨areaIndex (0,5,7),false,(314369/500000)⟩, ⟨areaIndex (0,5,8),true,(4973/31250)⟩, ⟨areaIndex (0,5,8),false,(52971/125000)⟩,
   ⟨areaIndex (0,5,9),true,(37394067/100000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(59257/250000)⟩, ⟨areaIndex (0,7,9),true,(9309/62500)⟩, ⟨areaIndex (0,7,9),false,(185463/250000)⟩,
   ⟨areaIndex (0,8,9),true,(97427/1000000)⟩, ⟨areaIndex (0,8,9),false,(571257/1000000)⟩, ⟨areaIndex (1,2,3),true,(25531/250000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(176401/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(243651/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(521/4000)⟩,
   ⟨areaIndex (1,2,7),false,(5317/8000)⟩, ⟨areaIndex (1,2,8),true,(125009/1000000)⟩, ⟨areaIndex (1,2,8),false,(26441/50000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(144309784649/250000000000)⟩, ⟨areaIndex (1,3,4),true,(229517/500000)⟩,
   ⟨areaIndex (1,3,4),false,(175499753221/200000000000)⟩, ⟨areaIndex (1,3,5),true,(699569/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(31957/200000)⟩, ⟨areaIndex (1,3,7),false,(65181/125000)⟩, ⟨areaIndex (1,3,8),true,(11723/50000)⟩,
   ⟨areaIndex (1,3,8),false,(110529/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(138577506789/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩, ⟨areaIndex (1,4,7),true,(131463/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(295117/500000)⟩, ⟨areaIndex (1,4,9),true,(34621/200000)⟩, ⟨areaIndex (1,4,9),false,(889462175211/1000000000000)⟩,
   ⟨areaIndex (1,5,7),true,(169699/500000)⟩, ⟨areaIndex (1,5,7),false,(139503/200000)⟩, ⟨areaIndex (1,5,8),true,(146679/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(447267/1000000)⟩, ⟨areaIndex (1,5,9),true,(120439/500000)⟩, ⟨areaIndex (1,5,9),false,(97293975471/100000000000)⟩,
   ⟨areaIndex (1,7,8),true,(99719/1000000)⟩, ⟨areaIndex (1,7,8),false,(338469/1000000)⟩, ⟨areaIndex (1,7,9),true,(24679/200000)⟩,
   ⟨areaIndex (1,7,9),false,(737967/1000000)⟩, ⟨areaIndex (1,8,9),true,(122801/1000000)⟩, ⟨areaIndex (1,8,9),false,(617467/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(356917/1000000)⟩, ⟨areaIndex (2,3,4),false,(358501/500000)⟩, ⟨areaIndex (2,3,5),true,(733701/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(170921/1000000)⟩, ⟨areaIndex (2,3,7),false,(494149/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(132711/500000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(224520596469/500000000000)⟩, ⟨areaIndex (2,4,5),true,(141499/500000)⟩, ⟨areaIndex (2,4,5),false,(643083/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(407363/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),false,(342731/1000000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(358501/500000)⟩,
   ⟨areaIndex (2,5,7),true,(319851/1000000)⟩, ⟨areaIndex (2,5,7),false,(154427/250000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),false,(8651/25000)⟩, ⟨areaIndex (2,5,9),true,(13097/100000)⟩, ⟨areaIndex (2,5,9),false,(222507973607/250000000000)⟩,
   ⟨areaIndex (2,7,8),true,(133851/1000000)⟩, ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,7,9),true,(101033/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(32867042093/62500000000)⟩, ⟨areaIndex (2,8,9),true,(10199/100000)⟩, ⟨areaIndex (2,8,9),false,(114207/200000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(266299/1000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),false,(40699/125000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(63949/125000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(164539/500000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,8),false,(33977/62500)⟩,
   ⟨areaIndex (3,5,9),true,(26807/250000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(59257/250000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(474889/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(49701/500000)⟩, ⟨areaIndex (3,8,9),false,(602427/1000000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),false,(256907/1000000)⟩, ⟨areaIndex (4,5,8),true,(48499/500000)⟩, ⟨areaIndex (4,5,8),false,(65521/200000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),false,(2489611/4000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(312033/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(292729/500000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(5588/15625)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(48983/100000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppStage1
