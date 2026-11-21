module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(143593/500000)), ((21139/200000),(278873/500000)), ((214763/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((73049/500000),(5029/8000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((196069/500000),(907/1000)), ((394377/1000000),(217633/250000)), ((22601/125000),(69567/100000)), ((350769/1000000),(140837/200000)), ((71/100),(1)), ((119863/1000000),(371989/500000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(2489611/4000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,8),false,(275575809681/500000000000)⟩,
   ⟨areaIndex (2,7,9),false,(16388491301/31250000000)⟩, ⟨areaIndex (2,5,9),false,(222507973607/250000000000)⟩, ⟨areaIndex (2,3,9),false,(224520596469/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(480027041/500000000)⟩, ⟨areaIndex (1,5,9),false,(97293975471/100000000000)⟩, ⟨areaIndex (1,4,9),false,(889462175211/1000000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(175499753221/200000000000)⟩,
   ⟨areaIndex (1,2,9),false,(144309784649/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(209219272501/250000000000)⟩,
   ⟨areaIndex (0,2,9),false,(86235415123/125000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(416799883339/500000000000)⟩, ⟨areaIndex (0,1,2),false,(55705612013/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(138577506789/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(37394067/100000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(113110732551/500000000000)⟩, ⟨areaIndex (0,2,4),true,(43516180799/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(61761626913/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(110537824789/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (275575809681/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (16388491301/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (138577506789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (37394067/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 1 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,3,5) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 5 0 3 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .fan (0,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .affine (0,3,4,5)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,3,4,5)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,3,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 8 0 1 3 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(0,1,5),(0,5,8)]), ((-1023/1000),[(0,1,5)]), ((1023/1000),[(0,1,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((1023/1000),[(0,5,9)]), ((-1023/1000),[(1,5,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   clause56_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 33],⟨areaIndex (0,7,8),false,(59257/250000)⟩⟩, .regular ⟨.polynomial 0,[21, 54],⟨areaIndex (3,7,8),false,(59257/250000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 35],⟨areaIndex (1,7,8),false,(277649/1000000)⟩⟩, .regular ⟨.polynomial 2,[23, 60, 41],⟨areaIndex (0,4,7),false,(325439/500000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 51, 41],⟨areaIndex (1,3,8),false,(505499/1000000)⟩⟩, .regular ⟨.polynomial 4,[64, 58, 62, 60, 1],⟨areaIndex (0,3,8),true,(112449/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[58, 55, 57, 56, 14],⟨areaIndex (1,2,3),true,(50867/500000)⟩⟩, .regular ⟨.polynomial 6,[74, 44, 1, 57, 27],⟨areaIndex (1,3,8),true,(35911/250000)⟩⟩,
   .regular ⟨.polynomial 7,[67, 41, 2, 46, 10],⟨areaIndex (0,3,7),true,(68039/500000)⟩⟩, .regular ⟨.polynomial 8,[59, 42, 1, 47, 11],⟨areaIndex (1,3,7),true,(70671/500000)⟩⟩,
   .regular ⟨.polynomial 9,[76, 47, 69, 57, 21],⟨areaIndex (0,4,8),true,(108697/1000000)⟩⟩, .regular ⟨.polynomial 10,[72, 45, 69, 51, 17],⟨areaIndex (0,5,8),true,(132969/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(132969/1000000)⟩, ⟨areaIndex (0,4,8),true,(108697/1000000)⟩, ⟨areaIndex (1,3,7),true,(70671/500000)⟩,
   ⟨areaIndex (0,3,7),true,(68039/500000)⟩, ⟨areaIndex (1,3,8),true,(35911/250000)⟩, ⟨areaIndex (1,2,3),true,(50867/500000)⟩,
   ⟨areaIndex (0,3,8),true,(112449/1000000)⟩, ⟨areaIndex (1,3,8),false,(505499/1000000)⟩, ⟨areaIndex (0,4,7),false,(325439/500000)⟩,
   ⟨areaIndex (1,7,8),false,(277649/1000000)⟩, ⟨areaIndex (3,7,8),false,(59257/250000)⟩, ⟨areaIndex (0,7,8),false,(59257/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[79, 41, 62, 65, 78, 45, 32],⟨areaIndex (1,7,8),true,(26551/250000)⟩⟩, .regular ⟨.polynomial 12,[76, 40, 59, 66, 74, 46, 32],⟨areaIndex (2,7,8),true,(123339/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 5, 49],⟨areaIndex (0,5,7),false,(651059/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 68, 44],⟨areaIndex (0,4,7),true,(294697/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 69, 43],⟨areaIndex (0,5,7),true,(318969/1000000)⟩⟩, .regular ⟨.polynomial 16,[76],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[57],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 18,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 18,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 19,[65],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[42, 60, 6, 13, 90, 15, 74],⟨areaIndex (1,2,7),true,(126319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[42, 58, 6, 14, 43, 79],⟨areaIndex (0,4,7),false,(15117/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(15117/25000)⟩, ⟨areaIndex (1,2,7),true,(126319/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,5,7),true,(318969/1000000)⟩, ⟨areaIndex (0,4,7),true,(294697/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(651059/1000000)⟩, ⟨areaIndex (2,7,8),true,(123339/1000000)⟩, ⟨areaIndex (1,7,8),true,(26551/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[43, 59, 7, 15, 87, 70],⟨areaIndex (2,3,7),true,(133403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[44, 60, 8, 16, 86, 5],⟨areaIndex (2,5,7),false,(647027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[2, 55, 79, 15, 85, 17],⟨areaIndex (0,3,8),true,(65599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 56, 80, 16, 95, 79, 4],⟨areaIndex (1,2,8),true,(31899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[4, 57, 81, 17, 95, 78, 18],⟨areaIndex (1,3,8),true,(4557/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 56, 82, 17, 92, 75, 4],⟨areaIndex (2,3,8),true,(114857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[41, 67, 77, 1, 98, 54, 53],⟨areaIndex (0,2,8),false,(549161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[42, 68, 78, 2, 98, 51],⟨areaIndex (0,3,8),false,(434037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[43, 69, 79, 3, 97, 90, 88],⟨areaIndex (0,5,8),true,(31339/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[44, 70, 80, 4, 97, 51, 50],⟨areaIndex (0,8,9),false,(560873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[45, 71, 81, 5, 49, 48],⟨areaIndex (1,2,8),false,(520513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[46, 72, 82, 6, 44, 43],⟨areaIndex (1,8,9),false,(586997/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(586997/1000000)⟩, ⟨areaIndex (1,2,8),false,(520513/1000000)⟩, ⟨areaIndex (0,8,9),false,(560873/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31339/200000)⟩, ⟨areaIndex (0,3,8),false,(434037/1000000)⟩, ⟨areaIndex (0,2,8),false,(549161/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114857/500000)⟩, ⟨areaIndex (1,3,8),true,(4557/20000)⟩, ⟨areaIndex (1,2,8),true,(31899/250000)⟩,
   ⟨areaIndex (0,3,8),true,(65599/500000)⟩, ⟨areaIndex (2,5,7),false,(647027/1000000)⟩, ⟨areaIndex (2,3,7),true,(133403/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 70, 76, 6, 104, 103, 101],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 71, 77, 7, 17],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[18, 72, 78, 8, 16, 17],⟨areaIndex (3,4,8),false,(270983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[19, 73, 79, 9, 19],⟨areaIndex (3,5,8),false,(292143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 69, 73, 78, 99, 13],⟨areaIndex (0,3,7),true,(141601/1000000)⟩⟩, .regular ⟨.polynomial 1,[28, 74],⟨areaIndex (1,3,4),true,(353027/500000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 75],⟨areaIndex (2,3,5),true,(723189/1000000)⟩⟩, .regular ⟨.polynomial 20,[23, 76],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 21,[63, 3, 79],⟨areaIndex (0,5,7),false,(20173/31250)⟩⟩, .regular ⟨.polynomial 22,[17, 92, 87],⟨areaIndex (1,2,4),true,(78399/250000)⟩⟩,
   .regular ⟨.polynomial 23,[114, 104, 111, 109, 28],⟨areaIndex (0,2,5),true,(71501/250000)⟩⟩, .regular ⟨.polynomial 24,[105, 100, 6, 14, 2],⟨areaIndex (0,3,8),true,(134353/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(134353/1000000)⟩, ⟨areaIndex (0,2,5),true,(71501/250000)⟩, ⟨areaIndex (1,2,4),true,(78399/250000)⟩,
   ⟨areaIndex (0,5,7),false,(20173/31250)⟩, ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(723189/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(353027/500000)⟩, ⟨areaIndex (0,3,7),true,(141601/1000000)⟩, ⟨areaIndex (3,5,8),false,(292143/500000)⟩,
   ⟨areaIndex (3,4,8),false,(270983/500000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[2, 97, 99, 6, 56],⟨areaIndex (1,2,3),true,(26653/250000)⟩⟩, .regular ⟨.polynomial 7,[108, 82, 1, 87, 10],⟨areaIndex (0,3,7),true,(142143/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 86, 8, 95, 28],⟨areaIndex (1,3,9),true,(104823/1000000)⟩⟩, .regular ⟨.polynomial 8,[9, 84, 22, 89, 12],⟨areaIndex (1,3,7),true,(32051/200000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 85, 22, 87, 12],⟨areaIndex (2,3,7),true,(18959/125000)⟩⟩, .regular ⟨.polynomial 10,[6, 87, 111, 93, 33],⟨areaIndex (0,5,8),true,(4973/31250)⟩⟩,
   .regular ⟨.polynomial 27,[0, 87, 107, 88, 22],⟨areaIndex (5,7,8),true,(46939/500000)⟩⟩, .regular ⟨.polynomial 28,[97, 89, 95, 92, 17],⟨areaIndex (4,5,8),true,(48499/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 96, 89, 9, 109, 13, 30],⟨areaIndex (0,3,8),true,(82743/500000)⟩⟩, .regular ⟨.polynomial 11,[124, 86, 15, 110, 123, 90, 77],⟨areaIndex (1,7,8),true,(107543/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[121, 3, 15, 111, 11, 91, 77],⟨areaIndex (2,7,8),true,(132987/1000000)⟩⟩, .regular ⟨.polynomial 13,[78, 9, 94],⟨areaIndex (0,5,7),false,(322497/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(322497/500000)⟩, ⟨areaIndex (2,7,8),true,(132987/1000000)⟩, ⟨areaIndex (1,7,8),true,(107543/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(82743/500000)⟩, ⟨areaIndex (4,5,8),true,(48499/500000)⟩, ⟨areaIndex (5,7,8),true,(46939/500000)⟩,
   ⟨areaIndex (0,5,8),true,(4973/31250)⟩, ⟨areaIndex (2,3,7),true,(18959/125000)⟩, ⟨areaIndex (1,3,7),true,(32051/200000)⟩,
   ⟨areaIndex (1,3,9),true,(104823/1000000)⟩, ⟨areaIndex (0,3,7),true,(142143/1000000)⟩, ⟨areaIndex (1,2,3),true,(26653/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[6, 113, 5],⟨areaIndex (0,5,7),true,(173007/500000)⟩⟩, .regular ⟨.polynomial 30,[103, 101, 5],⟨areaIndex (2,4,5),true,(141499/500000)⟩⟩,
   .regular ⟨.polynomial 31,[97, 95, 7],⟨areaIndex (3,5,8),true,(139939/500000)⟩⟩, .regular ⟨.polynomial 18,[20],⟨areaIndex (3,4,5),false,(276811/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(358501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[85, 102, 54, 8, 133, 16, 19],⟨areaIndex (1,2,8),true,(138389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[85, 101, 5, 16, 86, 122],⟨areaIndex (0,4,7),false,(598273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[86, 102, 6, 17, 20, 47],⟨areaIndex (2,5,7),false,(31723/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 97, 121, 57, 135, 26, 16],⟨areaIndex (1,3,8),true,(59767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[9, 14, 122, 15, 132, 26, 16],⟨areaIndex (2,3,8),true,(247959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[50, 7, 110, 0, 23, 128],⟨areaIndex (0,5,8),true,(159413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[51, 8, 111, 1, 51],⟨areaIndex (2,3,8),false,(267061/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(267061/500000)⟩, ⟨areaIndex (0,5,8),true,(159413/1000000)⟩, ⟨areaIndex (2,3,8),true,(247959/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(59767/250000)⟩, ⟨areaIndex (2,5,7),false,(31723/50000)⟩, ⟨areaIndex (0,4,7),false,(598273/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(138389/1000000)⟩, ⟨areaIndex (2,3,4),false,(358501/500000)⟩, ⟨areaIndex (3,4,5),false,(276811/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(139939/500000)⟩, ⟨areaIndex (2,4,5),true,(141499/500000)⟩, ⟨areaIndex (0,5,7),true,(173007/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[52, 9, 112, 2, 7, 8],⟨areaIndex (3,4,8),false,(523143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 102, 106, 111, 132, 16],⟨areaIndex (0,3,7),true,(19099/125000)⟩⟩,
   .support 32 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [32, 75] ⟨areaIndex (1,4,9),true,(326353/1000000)⟩, .regular ⟨.polynomial 1,[17, 108],⟨areaIndex (1,3,4),true,(707393/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 109],⟨areaIndex (2,3,5),true,(732837/1000000)⟩⟩, .regular ⟨.polynomial 21,[96, 3, 112],⟨areaIndex (0,5,7),false,(126869/200000)⟩⟩,
   .regular ⟨.polynomial 33,[97, 21, 7],⟨areaIndex (3,5,8),false,(277619/500000)⟩⟩, .regular ⟨.polynomial 22,[13, 126, 121],⟨areaIndex (1,2,4),true,(324389/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 29, 131, 4, 88],⟨areaIndex (1,2,3),true,(1753/15625)⟩⟩, .regular ⟨.polynomial 25,[0, 117, 5, 126, 16],⟨areaIndex (1,3,9),true,(21261/200000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 115, 13, 120, 9],⟨areaIndex (1,3,7),true,(168253/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 116, 13, 118, 4],⟨areaIndex (2,3,7),true,(164279/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(164279/1000000)⟩, ⟨areaIndex (1,3,7),true,(168253/1000000)⟩, ⟨areaIndex (1,3,9),true,(21261/200000)⟩,
   ⟨areaIndex (1,2,3),true,(1753/15625)⟩, ⟨areaIndex (1,2,4),true,(324389/1000000)⟩, ⟨areaIndex (3,5,8),false,(277619/500000)⟩,
   ⟨areaIndex (0,5,7),false,(126869/200000)⟩, ⟨areaIndex (2,3,5),true,(732837/1000000)⟩, ⟨areaIndex (1,3,4),true,(707393/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(326353/1000000)⟩, ⟨areaIndex (0,3,7),true,(19099/125000)⟩, ⟨areaIndex (3,4,8),false,(523143/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[13, 117, 137, 21, 52],⟨areaIndex (5,7,8),true,(753/8000)⟩⟩, .regular ⟨.polynomial 28,[127, 22, 125, 122, 13],⟨areaIndex (4,5,8),true,(9731/100000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 126, 119, 39, 139, 9, 18],⟨areaIndex (0,3,8),true,(171739/1000000)⟩⟩, .regular ⟨.polynomial 11,[154, 116, 11, 140, 153, 120, 107],⟨areaIndex (1,7,8),true,(26923/250000)⟩⟩,
   .regular ⟨.polynomial 12,[151, 3, 11, 141, 41, 121, 107],⟨areaIndex (2,7,8),true,(33519/250000)⟩⟩, .regular ⟨.polynomial 15,[18, 142, 4],⟨areaIndex (0,5,7),true,(173269/500000)⟩⟩,
   .regular ⟨.polynomial 30,[132, 130, 4],⟨areaIndex (2,4,5),true,(28331/100000)⟩⟩, .regular ⟨.polynomial 31,[126, 124, 6],⟨areaIndex (3,5,8),true,(2241/8000)⟩⟩,
   .regular ⟨.polynomial 18,[15],⟨areaIndex (3,4,5),false,(267163/1000000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(71669/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[114, 131, 83, 7, 162, 13, 14],⟨areaIndex (1,2,8),true,(142977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[115, 132, 84, 8, 159, 13, 20],⟨areaIndex (1,8,9),true,(28523/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(28523/200000)⟩, ⟨areaIndex (1,2,8),true,(142977/1000000)⟩, ⟨areaIndex (2,3,4),false,(71669/100000)⟩,
   ⟨areaIndex (3,4,5),false,(267163/1000000)⟩, ⟨areaIndex (3,5,8),true,(2241/8000)⟩, ⟨areaIndex (2,4,5),true,(28331/100000)⟩,
   ⟨areaIndex (0,5,7),true,(173269/500000)⟩, ⟨areaIndex (2,7,8),true,(33519/250000)⟩, ⟨areaIndex (1,7,8),true,(26923/250000)⟩,
   ⟨areaIndex (0,3,8),true,(171739/1000000)⟩, ⟨areaIndex (4,5,8),true,(9731/100000)⟩, ⟨areaIndex (5,7,8),true,(753/8000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[115, 131, 6, 22, 116, 152],⟨areaIndex (0,4,7),false,(293511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[116, 132, 7, 23, 50, 77],⟨areaIndex (2,5,7),false,(311743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 127, 151, 87, 165, 22, 15],⟨areaIndex (1,3,8),true,(121223/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[21, 14, 152, 28, 162, 22, 15],⟨areaIndex (2,3,8),true,(51983/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[80, 8, 140, 0, 53, 158],⟨areaIndex (0,5,8),true,(159491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[81, 9, 141, 1, 81],⟨areaIndex (2,3,8),false,(4271/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[82, 10, 142, 2, 8, 9],⟨areaIndex (3,4,8),false,(102877/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 132, 136, 141, 162, 16],⟨areaIndex (0,3,7),true,(39131/250000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 137],⟨areaIndex (1,3,4),true,(353771/500000)⟩⟩, .regular ⟨.polynomial 20,[16, 138],⟨areaIndex (2,3,5),true,(366963/500000)⟩⟩,
   .regular ⟨.polynomial 21,[125, 2, 141],⟨areaIndex (0,5,7),false,(630613/1000000)⟩⟩, .regular ⟨.polynomial 33,[126, 20, 6],⟨areaIndex (3,5,8),false,(548907/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(548907/1000000)⟩, ⟨areaIndex (0,5,7),false,(630613/1000000)⟩, ⟨areaIndex (2,3,5),true,(366963/500000)⟩,
   ⟨areaIndex (1,3,4),true,(353771/500000)⟩, ⟨areaIndex (0,3,7),true,(39131/250000)⟩, ⟨areaIndex (3,4,8),false,(102877/200000)⟩,
   ⟨areaIndex (2,3,8),false,(4271/8000)⟩, ⟨areaIndex (0,5,8),true,(159491/1000000)⟩, ⟨areaIndex (2,3,8),true,(51983/200000)⟩,
   ⟨areaIndex (1,3,8),true,(121223/500000)⟩, ⟨areaIndex (2,5,7),false,(311743/500000)⟩, ⟨areaIndex (0,4,7),false,(293511/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 22,[13, 155, 150],⟨areaIndex (1,2,4),true,(328977/1000000)⟩⟩, .regular ⟨.polynomial 34,[156, 13, 137],⟨areaIndex (1,4,9),true,(65723/200000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 28, 161, 5, 118],⟨areaIndex (1,2,3),true,(7081/62500)⟩⟩, .regular ⟨.polynomial 25,[0, 147, 6, 156, 17],⟨areaIndex (1,3,9),true,(53257/500000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 145, 13, 150, 9],⟨areaIndex (1,3,7),true,(42939/250000)⟩⟩, .regular ⟨.polynomial 26,[7, 146, 13, 148, 5],⟨areaIndex (2,3,7),true,(2631/15625)⟩⟩,
   .regular ⟨.polynomial 27,[13, 147, 167, 22, 82],⟨areaIndex (5,7,8),true,(18839/200000)⟩⟩, .regular ⟨.polynomial 28,[157, 23, 155, 152, 13],⟨areaIndex (4,5,8),true,(48699/500000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 156, 149, 69, 169, 10, 18],⟨areaIndex (0,3,8),true,(175481/1000000)⟩⟩, .regular ⟨.polynomial 11,[184, 146, 12, 170, 183, 150, 137],⟨areaIndex (1,7,8),true,(107709/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[181, 3, 12, 171, 71, 151, 137],⟨areaIndex (2,7,8),true,(13421/100000)⟩⟩, .regular ⟨.polynomial 15,[18, 172, 4],⟨areaIndex (0,5,7),true,(173343/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(173343/500000)⟩, ⟨areaIndex (2,7,8),true,(13421/100000)⟩, ⟨areaIndex (1,7,8),true,(107709/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(175481/1000000)⟩, ⟨areaIndex (4,5,8),true,(48699/500000)⟩, ⟨areaIndex (5,7,8),true,(18839/200000)⟩,
   ⟨areaIndex (2,3,7),true,(2631/15625)⟩, ⟨areaIndex (1,3,7),true,(42939/250000)⟩, ⟨areaIndex (1,3,9),true,(53257/500000)⟩,
   ⟨areaIndex (1,2,3),true,(7081/62500)⟩, ⟨areaIndex (1,4,9),true,(65723/200000)⟩, ⟨areaIndex (1,2,4),true,(328977/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[162, 160, 4],⟨areaIndex (2,4,5),true,(141699/500000)⟩⟩, .regular ⟨.polynomial 31,[156, 154, 6],⟨areaIndex (3,5,8),true,(56039/200000)⟩⟩,
   .regular ⟨.polynomial 18,[16],⟨areaIndex (3,4,5),false,(133037/500000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(358301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[144, 161, 113, 7, 192, 13, 15],⟨areaIndex (1,2,8),true,(145117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[145, 162, 114, 8, 189, 13, 15],⟨areaIndex (1,8,9),true,(901/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[145, 161, 6, 22, 146, 182],⟨areaIndex (0,4,7),false,(583079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[146, 162, 7, 23, 80, 107],⟨areaIndex (2,5,7),false,(15491/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 157, 181, 117, 195, 23, 15],⟨areaIndex (1,3,8),true,(243741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[22, 14, 182, 28, 192, 23, 15],⟨areaIndex (2,3,8),true,(263537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[110, 8, 170, 0, 83, 188],⟨areaIndex (0,5,8),true,(159513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[111, 9, 171, 1, 111],⟨areaIndex (2,3,8),false,(106761/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(106761/200000)⟩, ⟨areaIndex (0,5,8),true,(159513/1000000)⟩, ⟨areaIndex (2,3,8),true,(263537/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(243741/1000000)⟩, ⟨areaIndex (2,5,7),false,(15491/25000)⟩, ⟨areaIndex (0,4,7),false,(583079/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(901/6250)⟩, ⟨areaIndex (1,2,8),true,(145117/1000000)⟩, ⟨areaIndex (2,3,4),false,(358301/500000)⟩,
   ⟨areaIndex (3,4,5),false,(133037/500000)⟩, ⟨areaIndex (3,5,8),true,(56039/200000)⟩, ⟨areaIndex (2,4,5),true,(141699/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[112, 10, 172, 2, 8, 9],⟨areaIndex (3,4,8),false,(25611/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 162, 166, 171, 192, 16],⟨areaIndex (0,3,7),true,(31573/200000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 167],⟨areaIndex (1,3,4),true,(707559/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 168],⟨areaIndex (2,3,5),true,(36703/50000)⟩⟩,
   .regular ⟨.polynomial 21,[155, 2, 171],⟨areaIndex (0,5,7),false,(78659/125000)⟩⟩, .regular ⟨.polynomial 33,[156, 20, 6],⟨areaIndex (3,5,8),false,(545143/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 185, 180],⟨areaIndex (1,2,4),true,(331117/1000000)⟩⟩, .regular ⟨.polynomial 34,[186, 13, 167],⟨areaIndex (1,4,9),true,(4127/12500)⟩⟩,
   .regular ⟨.polynomial 5,[1, 28, 191, 5, 148],⟨areaIndex (1,2,3),true,(3551/31250)⟩⟩, .regular ⟨.polynomial 35,[204, 177, 200, 186, 17],⟨areaIndex (0,3,9),true,(7633/62500)⟩⟩,
   .regular ⟨.polynomial 25,[1, 178, 7, 187, 18],⟨areaIndex (1,3,9),true,(106573/1000000)⟩⟩, .regular ⟨.polynomial 8,[8, 176, 14, 181, 10],⟨areaIndex (1,3,7),true,(2159/12500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(2159/12500)⟩, ⟨areaIndex (1,3,9),true,(106573/1000000)⟩, ⟨areaIndex (0,3,9),true,(7633/62500)⟩,
   ⟨areaIndex (1,2,3),true,(3551/31250)⟩, ⟨areaIndex (1,4,9),true,(4127/12500)⟩, ⟨areaIndex (1,2,4),true,(331117/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(545143/1000000)⟩, ⟨areaIndex (0,5,7),false,(78659/125000)⟩, ⟨areaIndex (2,3,5),true,(36703/50000)⟩,
   ⟨areaIndex (1,3,4),true,(707559/1000000)⟩, ⟨areaIndex (0,3,7),true,(31573/200000)⟩, ⟨areaIndex (3,4,8),false,(25611/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[8, 177, 14, 179, 6],⟨areaIndex (2,3,7),true,(170187/1000000)⟩⟩, .regular ⟨.polynomial 27,[14, 178, 198, 23, 113],⟨areaIndex (5,7,8),true,(18843/200000)⟩⟩,
   .regular ⟨.polynomial 28,[188, 24, 186, 183, 14],⟨areaIndex (4,5,8),true,(97423/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 187, 180, 100, 200, 11, 19],⟨areaIndex (0,3,8),true,(22099/125000)⟩⟩,
   .regular ⟨.polynomial 11,[215, 177, 13, 201, 214, 181, 168],⟨areaIndex (1,7,8),true,(10771/100000)⟩⟩, .regular ⟨.polynomial 12,[212, 3, 13, 202, 102, 182, 168],⟨areaIndex (2,7,8),true,(13423/100000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 203, 4],⟨areaIndex (0,5,7),true,(43341/125000)⟩⟩, .regular ⟨.polynomial 36,[198, 2, 180],⟨areaIndex (1,4,7),true,(29371/100000)⟩⟩,
   .regular ⟨.polynomial 30,[194, 192, 5],⟨areaIndex (2,4,5),true,(283423/1000000)⟩⟩, .regular ⟨.polynomial 31,[188, 186, 7],⟨areaIndex (3,5,8),true,(56043/200000)⟩⟩,
   .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(13297/50000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(716577/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(716577/1000000)⟩, ⟨areaIndex (3,4,5),false,(13297/50000)⟩, ⟨areaIndex (3,5,8),true,(56043/200000)⟩,
   ⟨areaIndex (2,4,5),true,(283423/1000000)⟩, ⟨areaIndex (1,4,7),true,(29371/100000)⟩, ⟨areaIndex (0,5,7),true,(43341/125000)⟩,
   ⟨areaIndex (2,7,8),true,(13423/100000)⟩, ⟨areaIndex (1,7,8),true,(10771/100000)⟩, ⟨areaIndex (0,3,8),true,(22099/125000)⟩,
   ⟨areaIndex (4,5,8),true,(97423/1000000)⟩, ⟨areaIndex (5,7,8),true,(18843/200000)⟩, ⟨areaIndex (2,3,7),true,(170187/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[176, 193, 145, 8, 224, 15, 17],⟨areaIndex (1,2,8),true,(72991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[177, 194, 146, 9, 221, 14, 17],⟨areaIndex (1,8,9),true,(144863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[177, 193, 7, 24, 178, 214],⟨areaIndex (0,4,7),false,(290831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[178, 194, 8, 25, 112, 139],⟨areaIndex (2,5,7),false,(309129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 189, 213, 149, 227, 25, 16],⟨areaIndex (1,3,8),true,(244149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[24, 15, 214, 30, 224, 25, 16],⟨areaIndex (2,3,8),true,(265029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, true⟩,[173, 200, 10, 18, 171, 170],⟨areaIndex (1,7,9),false,(366549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[143, 9, 203, 1, 116, 221],⟨areaIndex (0,5,8),true,(159519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[144, 10, 204, 2, 144],⟨areaIndex (2,3,8),false,(106757/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[145, 11, 205, 3, 9, 10],⟨areaIndex (3,4,8),false,(20457/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 195, 199, 204, 225, 18],⟨areaIndex (0,3,7),true,(158349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 196, 200, 205, 32, 6],⟨areaIndex (1,3,7),true,(173063/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(173063/1000000)⟩, ⟨areaIndex (0,3,7),true,(158349/1000000)⟩, ⟨areaIndex (3,4,8),false,(20457/40000)⟩,
   ⟨areaIndex (2,3,8),false,(106757/200000)⟩, ⟨areaIndex (0,5,8),true,(159519/1000000)⟩, ⟨areaIndex (1,7,9),false,(366549/500000)⟩,
   ⟨areaIndex (2,3,8),true,(265029/1000000)⟩, ⟨areaIndex (1,3,8),true,(244149/1000000)⟩, ⟨areaIndex (2,5,7),false,(309129/500000)⟩,
   ⟨areaIndex (0,4,7),false,(290831/500000)⟩, ⟨areaIndex (1,8,9),true,(144863/1000000)⟩, ⟨areaIndex (1,2,8),true,(72991/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[19, 201],⟨areaIndex (1,3,4),true,(17689/25000)⟩⟩, .regular ⟨.polynomial 20,[19, 202],⟨areaIndex (2,3,5),true,(2294/3125)⟩⟩,
   .regular ⟨.polynomial 21,[189, 3, 205],⟨areaIndex (0,5,7),false,(157197/250000)⟩⟩, .regular ⟨.polynomial 33,[190, 23, 7],⟨areaIndex (3,5,8),false,(271913/500000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 219, 214],⟨areaIndex (1,2,4),true,(165991/500000)⟩⟩, .regular ⟨.polynomial 34,[220, 15, 201],⟨areaIndex (1,4,9),true,(330863/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[233, 228, 32, 230, 193],⟨areaIndex (0,4,9),true,(153881/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 32, 226, 6, 183],⟨areaIndex (1,2,3),true,(113757/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 212, 7, 221, 20],⟨areaIndex (1,3,9),true,(106593/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 210, 15, 212, 5],⟨areaIndex (2,3,7),true,(85429/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 211, 231, 24, 146],⟨areaIndex (5,7,8),true,(4711/50000)⟩⟩, .regular ⟨.polynomial 28,[221, 25, 219, 216, 14],⟨areaIndex (4,5,8),true,(9743/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(9743/100000)⟩, ⟨areaIndex (5,7,8),true,(4711/50000)⟩, ⟨areaIndex (2,3,7),true,(85429/500000)⟩,
   ⟨areaIndex (1,3,9),true,(106593/1000000)⟩, ⟨areaIndex (1,2,3),true,(113757/1000000)⟩, ⟨areaIndex (0,4,9),true,(153881/500000)⟩,
   ⟨areaIndex (1,4,9),true,(330863/1000000)⟩, ⟨areaIndex (1,2,4),true,(165991/500000)⟩, ⟨areaIndex (3,5,8),false,(271913/500000)⟩,
   ⟨areaIndex (0,5,7),false,(157197/250000)⟩, ⟨areaIndex (2,3,5),true,(2294/3125)⟩, ⟨areaIndex (1,3,4),true,(17689/25000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[13, 220, 213, 133, 233, 10, 20],⟨areaIndex (0,3,8),true,(177263/1000000)⟩⟩, .regular ⟨.polynomial 11,[248, 210, 12, 234, 247, 214, 201],⟨areaIndex (1,7,8),true,(107711/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[245, 3, 12, 235, 135, 215, 201],⟨areaIndex (2,7,8),true,(67117/500000)⟩⟩, .regular ⟨.polynomial 15,[19, 236, 4],⟨areaIndex (0,5,7),true,(346739/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[231, 2, 213],⟨areaIndex (1,4,7),true,(293711/1000000)⟩⟩, .regular ⟨.polynomial 30,[227, 225, 5],⟨areaIndex (2,4,5),true,(28343/100000)⟩⟩,
   .regular ⟨.polynomial 38,[226, 3, 7],⟨areaIndex (2,5,7),true,(160727/500000)⟩⟩, .regular ⟨.polynomial 31,[222, 220, 8],⟨areaIndex (3,5,8),true,(14011/50000)⟩⟩,
   .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(831/3125)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (2,3,4),false,(71657/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[210, 227, 179, 9, 258, 14, 17],⟨areaIndex (1,2,8),true,(29263/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[211, 228, 180, 10, 255, 14, 17],⟨areaIndex (1,8,9),true,(36287/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(36287/250000)⟩, ⟨areaIndex (1,2,8),true,(29263/200000)⟩, ⟨areaIndex (2,3,4),false,(71657/100000)⟩,
   ⟨areaIndex (3,4,5),false,(831/3125)⟩, ⟨areaIndex (3,5,8),true,(14011/50000)⟩, ⟨areaIndex (2,5,7),true,(160727/500000)⟩,
   ⟨areaIndex (2,4,5),true,(28343/100000)⟩, ⟨areaIndex (1,4,7),true,(293711/1000000)⟩, ⟨areaIndex (0,5,7),true,(346739/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(67117/500000)⟩, ⟨areaIndex (1,7,8),true,(107711/1000000)⟩, ⟨areaIndex (0,3,8),true,(177263/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[211, 227, 8, 25, 212, 248],⟨areaIndex (0,4,7),false,(581151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[212, 228, 9, 26, 146, 173],⟨areaIndex (2,5,7),false,(617759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 223, 247, 183, 261, 25, 26],⟨areaIndex (1,3,8),true,(48859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[24, 16, 248, 31, 258, 25, 17],⟨areaIndex (2,3,8),true,(33197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[207, 234, 11, 28, 207],⟨areaIndex (1,3,7),false,(122697/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[177, 232, 10, 19, 265, 264, 262],⟨areaIndex (0,1,7),true,(28403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[178, 10, 238, 2, 151, 256],⟨areaIndex (0,5,8),true,(159521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[179, 11, 239, 3, 179],⟨areaIndex (2,3,8),false,(26689/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[180, 12, 240, 4, 10, 11],⟨areaIndex (3,4,8),false,(511143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 230, 234, 239, 260, 20],⟨areaIndex (0,3,7),true,(79261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 231, 235, 240, 33, 7],⟨areaIndex (1,3,7),true,(34637/200000)⟩⟩, .regular ⟨.polynomial 1,[21, 236],⟨areaIndex (1,3,4),true,(707561/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(707561/1000000)⟩, ⟨areaIndex (1,3,7),true,(34637/200000)⟩, ⟨areaIndex (0,3,7),true,(79261/500000)⟩,
   ⟨areaIndex (3,4,8),false,(511143/1000000)⟩, ⟨areaIndex (2,3,8),false,(26689/50000)⟩, ⟨areaIndex (0,5,8),true,(159521/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(28403/250000)⟩, ⟨areaIndex (1,3,7),false,(122697/250000)⟩, ⟨areaIndex (2,3,8),true,(33197/125000)⟩,
   ⟨areaIndex (1,3,8),true,(48859/200000)⟩, ⟨areaIndex (2,5,7),false,(617759/1000000)⟩, ⟨areaIndex (0,4,7),false,(581151/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[22, 237],⟨areaIndex (1,3,5),true,(707561/1000000)⟩⟩, .regular ⟨.polynomial 20,[22, 238],⟨areaIndex (2,3,5),true,(183521/250000)⟩⟩,
   .regular ⟨.polynomial 21,[225, 4, 241],⟨areaIndex (0,5,7),false,(125723/200000)⟩⟩, .regular ⟨.polynomial 33,[226, 26, 8],⟨areaIndex (3,5,8),false,(543353/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 255, 250],⟨areaIndex (1,2,4),true,(66463/200000)⟩⟩, .regular ⟨.polynomial 34,[256, 17, 237],⟨areaIndex (1,4,9),true,(82787/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 33, 261, 6, 218],⟨areaIndex (1,2,3),true,(22761/200000)⟩⟩, .regular ⟨.polynomial 25,[0, 247, 7, 256, 21],⟨areaIndex (1,3,9),true,(533/5000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 248, 257, 251, 22],⟨areaIndex (3,5,9),true,(107343/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 246, 17, 248, 5],⟨areaIndex (2,3,7),true,(171101/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15, 247, 267, 26, 182],⟨areaIndex (5,7,8),true,(47111/500000)⟩⟩, .regular ⟨.polynomial 28,[257, 27, 255, 252, 15],⟨areaIndex (4,5,8),true,(12179/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(12179/125000)⟩, ⟨areaIndex (5,7,8),true,(47111/500000)⟩, ⟨areaIndex (2,3,7),true,(171101/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(107343/1000000)⟩, ⟨areaIndex (1,3,9),true,(533/5000)⟩, ⟨areaIndex (1,2,3),true,(22761/200000)⟩,
   ⟨areaIndex (1,4,9),true,(82787/250000)⟩, ⟨areaIndex (1,2,4),true,(66463/200000)⟩, ⟨areaIndex (3,5,8),false,(543353/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(125723/200000)⟩, ⟨areaIndex (2,3,5),true,(183521/250000)⟩, ⟨areaIndex (1,3,5),true,(707561/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[14, 256, 249, 169, 269, 10, 22],⟨areaIndex (0,3,8),true,(22179/125000)⟩⟩, .regular ⟨.polynomial 12,[280, 2, 11, 270, 170, 250, 236],⟨areaIndex (2,7,8),true,(26847/200000)⟩⟩,
   .regular ⟨.polynomial 41,[237, 1, 19],⟨areaIndex (3,5,8),false,(33949/62500)⟩⟩, .regular ⟨.polynomial 15,[20, 272, 4],⟨areaIndex (0,5,7),true,(346743/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[262, 260, 4],⟨areaIndex (2,4,5),true,(35429/125000)⟩⟩, .regular ⟨.polynomial 38,[261, 3, 6],⟨areaIndex (2,5,7),true,(321457/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[257, 255, 7],⟨areaIndex (3,5,8),true,(140111/500000)⟩⟩, .regular ⟨.polynomial 42,[19],⟨areaIndex (0,1,4),false,(292439/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18],⟨areaIndex (3,4,5),false,(66479/250000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(89571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[246, 263, 215, 9, 294, 15, 17],⟨areaIndex (1,2,8),true,(146441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[247, 264, 216, 10, 291, 15, 17],⟨areaIndex (1,8,9),true,(145257/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(145257/1000000)⟩, ⟨areaIndex (1,2,8),true,(146441/1000000)⟩, ⟨areaIndex (2,3,4),false,(89571/125000)⟩,
   ⟨areaIndex (3,4,5),false,(66479/250000)⟩, ⟨areaIndex (0,1,4),false,(292439/1000000)⟩, ⟨areaIndex (3,5,8),true,(140111/500000)⟩,
   ⟨areaIndex (2,5,7),true,(321457/1000000)⟩, ⟨areaIndex (2,4,5),true,(35429/125000)⟩, ⟨areaIndex (0,5,7),true,(346743/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(33949/62500)⟩, ⟨areaIndex (2,7,8),true,(26847/200000)⟩, ⟨areaIndex (0,3,8),true,(22179/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[247, 263, 8, 26, 248, 284],⟨areaIndex (0,4,7),false,(72621/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[248, 264, 9, 27, 182, 209],⟨areaIndex (2,5,7),false,(617581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 259, 283, 219, 297, 26, 27],⟨areaIndex (1,3,8),true,(244347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[24, 16, 284, 32, 294, 25, 17],⟨areaIndex (2,3,8),true,(132887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[243, 270, 47, 29, 247, 6],⟨areaIndex (2,3,7),false,(474331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[7, 271, 276, 19, 248, 247],⟨areaIndex (1,2,7),false,(664557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[214, 11, 274, 2, 187, 292],⟨areaIndex (0,5,8),true,(79761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[215, 12, 275, 3, 215],⟨areaIndex (2,3,8),false,(266889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[216, 13, 276, 4, 241, 240],⟨areaIndex (2,8,9),false,(113967/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[217, 14, 277, 5, 11, 12],⟨areaIndex (3,4,8),false,(255521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[218, 15, 278, 6, 243, 219],⟨areaIndex (3,8,9),false,(601971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 268, 272, 277, 298, 22],⟨areaIndex (0,3,7),true,(19823/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(19823/125000)⟩, ⟨areaIndex (3,8,9),false,(601971/1000000)⟩, ⟨areaIndex (3,4,8),false,(255521/500000)⟩,
   ⟨areaIndex (2,8,9),false,(113967/200000)⟩, ⟨areaIndex (2,3,8),false,(266889/500000)⟩, ⟨areaIndex (0,5,8),true,(79761/500000)⟩,
   ⟨areaIndex (1,2,7),false,(664557/1000000)⟩, ⟨areaIndex (2,3,7),false,(474331/1000000)⟩, ⟨areaIndex (2,3,8),true,(132887/500000)⟩,
   ⟨areaIndex (1,3,8),true,(244347/1000000)⟩, ⟨areaIndex (2,5,7),false,(617581/1000000)⟩, ⟨areaIndex (0,4,7),false,(72621/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[2, 269, 273, 278, 36, 9],⟨areaIndex (1,3,7),true,(173229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[22, 26, 274, 276, 35, 9],⟨areaIndex (2,3,7),true,(42797/250000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 275],⟨areaIndex (2,3,5),true,(146817/200000)⟩⟩, .regular ⟨.polynomial 21,[262, 3, 278],⟨areaIndex (0,5,7),false,(628553/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 297, 29],⟨areaIndex (0,5,7),true,(43343/125000)⟩⟩, .regular ⟨.polynomial 22,[18, 292, 287],⟨areaIndex (1,2,4),true,(332441/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[293, 18, 274],⟨areaIndex (1,4,9),true,(331257/1000000)⟩⟩, .regular ⟨.polynomial 44,[315, 42, 312, 36, 229],⟨areaIndex (1,2,5),true,(24963/100000)⟩⟩,
   .regular ⟨.polynomial 45,[230, 256, 314, 36, 44],⟨areaIndex (0,1,9),false,(184007/500000)⟩⟩, .regular ⟨.polynomial 5,[3, 37, 300, 45, 257],⟨areaIndex (1,2,3),true,(113823/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 295, 301, 7, 265],⟨areaIndex (2,5,9),true,(131823/1000000)⟩⟩, .regular ⟨.polynomial 35,[314, 287, 310, 296, 25],⟨areaIndex (0,3,9),true,(61067/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(61067/500000)⟩, ⟨areaIndex (2,5,9),true,(131823/1000000)⟩, ⟨areaIndex (1,2,3),true,(113823/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(184007/500000)⟩, ⟨areaIndex (1,2,5),true,(24963/100000)⟩, ⟨areaIndex (1,4,9),true,(331257/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(332441/1000000)⟩, ⟨areaIndex (0,5,7),true,(43343/125000)⟩, ⟨areaIndex (0,5,7),false,(628553/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(146817/200000)⟩, ⟨areaIndex (2,3,7),true,(42797/250000)⟩, ⟨areaIndex (1,3,7),true,(173229/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[2, 288, 48, 297, 26],⟨areaIndex (1,3,9),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 30, 48, 293, 233],⟨areaIndex (1,5,8),true,(74837/500000)⟩⟩,
   .regular ⟨.polynomial 28,[296, 31, 294, 291, 18],⟨areaIndex (4,5,8),true,(97433/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 295, 288, 208, 308, 12, 25],⟨areaIndex (0,3,8),true,(177493/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[275, 11, 291],⟨areaIndex (0,3,7),false,(440393/1000000)⟩⟩, .regular ⟨.polynomial 41,[276, 1, 22],⟨areaIndex (3,5,8),false,(271561/500000)⟩⟩,
   .regular ⟨.polynomial 30,[300, 298, 3],⟨areaIndex (2,4,5),true,(283433/1000000)⟩⟩, .regular ⟨.polynomial 48,[0],⟨areaIndex (2,4,9),false,(716567/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17],⟨areaIndex (3,4,5),false,(53183/200000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (2,3,4),false,(716567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[282, 299, 251, 6, 244, 38],⟨areaIndex (0,1,8),false,(201109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[283, 300, 252, 7, 331, 13, 17],⟨areaIndex (1,2,8),true,(146487/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(146487/1000000)⟩, ⟨areaIndex (0,1,8),false,(201109/1000000)⟩, ⟨areaIndex (2,3,4),false,(716567/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(53183/200000)⟩, ⟨areaIndex (2,4,9),false,(716567/1000000)⟩, ⟨areaIndex (2,4,5),true,(283433/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(271561/500000)⟩, ⟨areaIndex (0,3,7),false,(440393/1000000)⟩, ⟨areaIndex (0,3,8),true,(177493/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97433/1000000)⟩, ⟨areaIndex (1,5,8),true,(74837/500000)⟩, ⟨areaIndex (1,3,9),true,(106603/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[284, 301, 253, 8, 328, 11, 17],⟨areaIndex (1,8,9),true,(72649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[284, 300, 20, 25, 285, 321],⟨areaIndex (0,4,7),false,(290451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[285, 301, 21, 26, 219, 246],⟨areaIndex (2,5,7),false,(617517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 296, 320, 256, 334, 63, 26],⟨areaIndex (1,3,8),true,(122183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[24, 53, 321, 33, 331, 25, 26],⟨areaIndex (2,3,8),true,(53169/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[25, 54, 322, 34, 17, 56, 301],⟨areaIndex (3,8,9),true,(99489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,9, false⟩,[281, 308, 85, 29, 279, 271],⟨areaIndex (3,7,9),false,(11659/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[281, 48, 17, 3, 322, 316, 20],⟨areaIndex (2,8,9),true,(102581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[10, 310, 315, 30, 332, 290, 289],⟨areaIndex (0,7,9),false,(92721/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[253, 50, 313, 4, 11, 12],⟨areaIndex (3,4,8),false,(255503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 303, 307, 312, 333, 18],⟨areaIndex (0,3,7),true,(79303/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 304, 308, 313, 71, 7],⟨areaIndex (1,3,7),true,(43311/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(43311/250000)⟩, ⟨areaIndex (0,3,7),true,(79303/500000)⟩, ⟨areaIndex (3,4,8),false,(255503/500000)⟩,
   ⟨areaIndex (0,7,9),false,(92721/125000)⟩, ⟨areaIndex (2,8,9),true,(102581/1000000)⟩, ⟨areaIndex (3,7,9),false,(11659/25000)⟩,
   ⟨areaIndex (3,8,9),true,(99489/1000000)⟩, ⟨areaIndex (2,3,8),true,(53169/200000)⟩, ⟨areaIndex (1,3,8),true,(122183/500000)⟩,
   ⟨areaIndex (2,5,7),false,(617517/1000000)⟩, ⟨areaIndex (0,4,7),false,(290451/500000)⟩, ⟨areaIndex (1,8,9),true,(72649/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[18, 61, 309, 311, 33, 7],⟨areaIndex (2,3,7),true,(8561/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[19, 62, 310, 312, 322, 26, 5],⟨areaIndex (2,7,9),true,(12661/125000)⟩⟩,
   .regular ⟨.polynomial 21,[297, 3, 313],⟨areaIndex (0,5,7),false,(628531/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 326, 321],⟨areaIndex (1,2,4),true,(332487/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[327, 15, 308],⟨areaIndex (1,4,9),true,(165649/500000)⟩⟩, .regular ⟨.polynomial 44,[349, 76, 346, 31, 263],⟨areaIndex (1,2,5),true,(62409/250000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 29, 333, 78, 290],⟨areaIndex (1,2,3),true,(113829/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 328, 334, 40, 298],⟨areaIndex (2,5,9),true,(8239/62500)⟩⟩,
   .regular ⟨.polynomial 25,[1, 320, 80, 329, 22],⟨areaIndex (1,3,9),true,(26651/250000)⟩⟩, .regular ⟨.polynomial 29,[10, 325, 318, 238, 338, 42, 18],⟨areaIndex (0,3,8),true,(35503/200000)⟩⟩,
   .regular ⟨.polynomial 49,[345, 305, 25],⟨areaIndex (0,4,5),false,(113013/250000)⟩⟩, .regular ⟨.polynomial 41,[306, 1, 52],⟨areaIndex (3,5,8),false,(5431/10000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(5431/10000)⟩, ⟨areaIndex (0,4,5),false,(113013/250000)⟩, ⟨areaIndex (0,3,8),true,(35503/200000)⟩,
   ⟨areaIndex (1,3,9),true,(26651/250000)⟩, ⟨areaIndex (2,5,9),true,(8239/62500)⟩, ⟨areaIndex (1,2,3),true,(113829/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(62409/250000)⟩, ⟨areaIndex (1,4,9),true,(165649/500000)⟩, ⟨areaIndex (1,2,4),true,(332487/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(628531/1000000)⟩, ⟨areaIndex (2,7,9),true,(12661/125000)⟩, ⟨areaIndex (2,3,7),true,(8561/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[84, 298, 27],⟨areaIndex (1,4,5),false,(21941/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[309, 327, 273, 14, 271, 65],⟨areaIndex (0,1,7),false,(10777/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[310, 327, 279, 4, 358, 7, 10],⟨areaIndex (1,2,8),true,(18313/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[311, 328, 280, 5, 355, 6, 10],⟨areaIndex (1,8,9),true,(145313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, true⟩,[311, 327, 47, 17, 316, 314],⟨areaIndex (0,2,7),false,(735121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[312, 328, 48, 18, 313, 349],⟨areaIndex (0,4,7),false,(580879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[313, 329, 49, 19, 247, 274],⟨areaIndex (2,5,7),false,(308747/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[314, 72, 60, 9, 8, 34],⟨areaIndex (4,5,8),false,(327141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[2, 325, 349, 285, 363, 92, 20],⟨areaIndex (1,3,8),true,(244373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[18, 82, 350, 62, 360, 54, 20],⟨areaIndex (2,3,8),true,(26587/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[278, 75, 338, 0, 36, 37],⟨areaIndex (3,4,8),false,(255497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 328, 332, 337, 358, 13],⟨areaIndex (0,3,7),true,(79307/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(79307/500000)⟩, ⟨areaIndex (3,4,8),false,(255497/500000)⟩, ⟨areaIndex (2,3,8),true,(26587/100000)⟩,
   ⟨areaIndex (1,3,8),true,(244373/1000000)⟩, ⟨areaIndex (4,5,8),false,(327141/1000000)⟩, ⟨areaIndex (2,5,7),false,(308747/500000)⟩,
   ⟨areaIndex (0,4,7),false,(580879/1000000)⟩, ⟨areaIndex (0,2,7),false,(735121/1000000)⟩, ⟨areaIndex (1,8,9),true,(145313/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(18313/125000)⟩, ⟨areaIndex (0,1,7),false,(10777/40000)⟩, ⟨areaIndex (1,4,5),false,(21941/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 329, 333, 338, 96, 3],⟨areaIndex (1,3,7),true,(693/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 330, 334, 339, 40, 5],⟨areaIndex (4,5,7),false,(256459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[14, 87, 335, 337, 59, 4],⟨areaIndex (2,3,7),true,(171231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[15, 88, 336, 338, 41, 44, 345],⟨areaIndex (2,4,7),false,(406699/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[323, 4, 339],⟨areaIndex (0,5,7),false,(628523/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 352, 347],⟨areaIndex (1,2,4),true,(41563/125000)⟩⟩,
   .regular ⟨.polynomial 34,[353, 14, 334],⟨areaIndex (1,4,9),true,(331313/1000000)⟩⟩, .regular ⟨.polynomial 51,[4, 350, 345],⟨areaIndex (2,3,4),true,(357231/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[376, 103, 373, 25, 290],⟨areaIndex (1,2,5),true,(124819/500000)⟩⟩, .regular ⟨.polynomial 5,[3, 24, 360, 105, 317],⟨areaIndex (1,2,3),true,(14229/125000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 87, 105, 350, 290],⟨areaIndex (1,5,8),true,(149677/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 351, 344, 264, 364, 68, 16],⟨areaIndex (0,3,8),true,(88761/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(88761/500000)⟩, ⟨areaIndex (1,5,8),true,(149677/1000000)⟩, ⟨areaIndex (1,2,3),true,(14229/125000)⟩,
   ⟨areaIndex (1,2,5),true,(124819/500000)⟩, ⟨areaIndex (2,3,4),true,(357231/1000000)⟩, ⟨areaIndex (1,4,9),true,(331313/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(41563/125000)⟩, ⟨areaIndex (0,5,7),false,(628523/1000000)⟩, ⟨areaIndex (2,4,7),false,(406699/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(171231/1000000)⟩, ⟨areaIndex (4,5,7),false,(256459/1000000)⟩, ⟨areaIndex (1,3,7),true,(693/4000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 52,[379, 352, 370, 21, 377, 14, 322],⟨areaIndex (0,2,8),true,(141851/1000000)⟩⟩, .regular ⟨.polynomial 53,[333, 1, 350],⟨areaIndex (0,4,8),false,(95089/250000)⟩⟩,
   .regular ⟨.polynomial 41,[333, 2, 91],⟨areaIndex (0,5,8),false,(422393/1000000)⟩⟩, .regular ⟨.polynomial 41,[334, 3, 80],⟨areaIndex (3,5,8),false,(543093/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 134, 101],⟨areaIndex (1,5,7),true,(35161/100000)⟩⟩, .regular ⟨.polynomial 31,[352, 1, 350],⟨areaIndex (5,7,8),false,(357093/1000000)⟩⟩,
   .support 55 ⟨areaIndex (0,1,5), areaIndex (0,5,8), areaIndex (0,1,8), (1023/1000)⟩ [55, 3] ⟨areaIndex (0,1,5),false,(68509/200000)⟩, .support 56 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (1023/1000)⟩ [373, 0] ⟨areaIndex (1,5,9),true,(248729/1000000)⟩,
   .regular ⟨.polynomial 19,[12],⟨areaIndex (2,4,5),false,(642769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[341, 358, 310, 9, 389, 11, 15],⟨areaIndex (1,2,8),true,(14651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[342, 359, 311, 10, 386, 37, 15],⟨areaIndex (1,8,9),true,(72659/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[342, 358, 78, 23, 343, 379],⟨areaIndex (0,4,7),false,(580871/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(580871/1000000)⟩, ⟨areaIndex (1,8,9),true,(72659/500000)⟩, ⟨areaIndex (1,2,8),true,(14651/100000)⟩,
   ⟨areaIndex (2,4,5),false,(642769/1000000)⟩, ⟨areaIndex (1,5,9),true,(248729/1000000)⟩, ⟨areaIndex (0,1,5),false,(68509/200000)⟩,
   ⟨areaIndex (5,7,8),false,(357093/1000000)⟩, ⟨areaIndex (1,5,7),true,(35161/100000)⟩, ⟨areaIndex (3,5,8),false,(543093/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(422393/1000000)⟩, ⟨areaIndex (0,4,8),false,(95089/250000)⟩, ⟨areaIndex (0,2,8),true,(141851/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[343, 359, 79, 24, 390, 335, 372],⟨areaIndex (1,4,7),false,(294993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[344, 360, 80, 25, 390, 335],⟨areaIndex (1,5,7),false,(348637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[345, 361, 81, 26, 279, 306],⟨areaIndex (2,5,7),false,(308743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[346, 104, 92, 15, 75, 381],⟨areaIndex (0,8,9),true,(97559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[347, 105, 93, 16, 393, 338],⟨areaIndex (1,5,8),false,(445591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[348, 106, 94, 17, 282, 309],⟨areaIndex (2,5,8),false,(172113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[349, 107, 95, 18, 43, 69],⟨areaIndex (4,5,8),false,(163569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[7, 360, 384, 320, 398, 127, 30],⟨areaIndex (1,3,8),true,(391/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[27, 117, 385, 97, 395, 89, 29],⟨areaIndex (2,3,8),true,(265879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[344, 370, 380, 1, 344],⟨areaIndex (1,4,8),false,(88531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[345, 371, 381, 2, 342, 370],⟨areaIndex (4,8,9),false,(16801/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[315, 112, 375, 2, 27, 14],⟨areaIndex (2,4,8),false,(341647/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(341647/1000000)⟩, ⟨areaIndex (4,8,9),false,(16801/31250)⟩, ⟨areaIndex (1,4,8),false,(88531/250000)⟩,
   ⟨areaIndex (2,3,8),true,(265879/1000000)⟩, ⟨areaIndex (1,3,8),true,(391/1600)⟩, ⟨areaIndex (4,5,8),false,(163569/500000)⟩,
   ⟨areaIndex (2,5,8),false,(172113/500000)⟩, ⟨areaIndex (1,5,8),false,(445591/1000000)⟩, ⟨areaIndex (0,8,9),true,(97559/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(308743/500000)⟩, ⟨areaIndex (1,5,7),false,(348637/500000)⟩, ⟨areaIndex (1,4,7),false,(294993/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[316, 113, 376, 3, 74, 75],⟨areaIndex (3,4,8),false,(510989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[317, 114, 377, 4, 33, 375, 35],⟨areaIndex (4,7,8),false,(311421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[1, 367, 371, 376, 401, 400, 25],⟨areaIndex (0,2,7),true,(198539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 368, 372, 377, 398, 27],⟨areaIndex (0,3,7),true,(158617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[3, 369, 373, 378, 30, 34, 18],⟨areaIndex (1,2,7),true,(159577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[4, 370, 374, 379, 137, 9],⟨areaIndex (1,3,7),true,(43313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[5, 371, 375, 380, 57, 35, 19],⟨areaIndex (1,7,9),true,(77273/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[6, 372, 376, 381, 6],⟨areaIndex (3,4,7),false,(324989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[7, 373, 377, 382, 383, 28],⟨areaIndex (3,5,7),false,(164241/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[8, 374, 378, 383, 84, 14],⟨areaIndex (4,5,7),false,(256457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[9, 375, 379, 384, 107, 11],⟨areaIndex (7,8,9),false,(480703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,0,9, false⟩,[31, 132, 380, 382, 95, 401, 19],⟨areaIndex (0,7,9),true,(2983/20000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(2983/20000)⟩, ⟨areaIndex (7,8,9),false,(480703/1000000)⟩, ⟨areaIndex (4,5,7),false,(256457/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(164241/500000)⟩, ⟨areaIndex (3,4,7),false,(324989/1000000)⟩, ⟨areaIndex (1,7,9),true,(77273/500000)⟩,
   ⟨areaIndex (1,3,7),true,(43313/250000)⟩, ⟨areaIndex (1,2,7),true,(159577/1000000)⟩, ⟨areaIndex (0,3,7),true,(158617/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(198539/1000000)⟩, ⟨areaIndex (4,7,8),false,(311421/1000000)⟩, ⟨areaIndex (3,4,8),false,(510989/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[32, 133, 381, 383, 105, 15],⟨areaIndex (2,3,7),true,(34247/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[33, 134, 382, 384, 87, 90, 391],⟨areaIndex (2,4,7),false,(81339/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(81339/200000)⟩, ⟨areaIndex (2,3,7),true,(34247/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(55705612013/250000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(110537824789/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(292439/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(68509/200000)⟩, ⟨areaIndex (0,1,7),true,(28403/250000)⟩,
   ⟨areaIndex (0,1,7),false,(10777/40000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,8),false,(201109/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(184007/500000)⟩, ⟨areaIndex (0,2,3),true,(61761626913/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(416799883339/500000000000)⟩, ⟨areaIndex (0,2,4),true,(43516180799/125000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩,
   ⟨areaIndex (0,2,5),true,(71501/250000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(198539/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(735121/1000000)⟩, ⟨areaIndex (0,2,8),true,(141851/1000000)⟩, ⟨areaIndex (0,2,8),false,(549161/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(86235415123/125000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(209219272501/250000000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(158617/1000000)⟩, ⟨areaIndex (0,3,7),false,(440393/1000000)⟩, ⟨areaIndex (0,3,8),true,(88761/500000)⟩,
   ⟨areaIndex (0,3,8),false,(434037/1000000)⟩, ⟨areaIndex (0,3,9),true,(61067/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(113013/250000)⟩, ⟨areaIndex (0,4,7),true,(294697/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(580871/1000000)⟩, ⟨areaIndex (0,4,8),true,(108697/1000000)⟩, ⟨areaIndex (0,4,8),false,(95089/250000)⟩,
   ⟨areaIndex (0,4,9),true,(153881/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(43343/125000)⟩,
   ⟨areaIndex (0,5,7),false,(628523/1000000)⟩, ⟨areaIndex (0,5,8),true,(79761/500000)⟩, ⟨areaIndex (0,5,8),false,(422393/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(37394067/100000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(59257/250000)⟩, ⟨areaIndex (0,7,9),true,(2983/20000)⟩, ⟨areaIndex (0,7,9),false,(92721/125000)⟩,
   ⟨areaIndex (0,8,9),true,(97559/1000000)⟩, ⟨areaIndex (0,8,9),false,(560873/1000000)⟩, ⟨areaIndex (1,2,3),true,(14229/125000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(41563/125000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(124819/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(159577/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(664557/1000000)⟩, ⟨areaIndex (1,2,8),true,(14651/100000)⟩, ⟨areaIndex (1,2,8),false,(520513/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(144309784649/250000000000)⟩, ⟨areaIndex (1,3,4),true,(707561/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(175499753221/200000000000)⟩, ⟨areaIndex (1,3,5),true,(707561/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(43313/250000)⟩, ⟨areaIndex (1,3,7),false,(122697/250000)⟩, ⟨areaIndex (1,3,8),true,(391/1600)⟩,
   ⟨areaIndex (1,3,8),false,(505499/1000000)⟩, ⟨areaIndex (1,3,9),true,(26651/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(138577506789/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(21941/40000)⟩, ⟨areaIndex (1,4,7),true,(293711/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(294993/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(88531/250000)⟩,
   ⟨areaIndex (1,4,9),true,(331313/1000000)⟩, ⟨areaIndex (1,4,9),false,(889462175211/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(35161/100000)⟩,
   ⟨areaIndex (1,5,7),false,(348637/500000)⟩, ⟨areaIndex (1,5,8),true,(149677/1000000)⟩, ⟨areaIndex (1,5,8),false,(445591/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(248729/1000000)⟩, ⟨areaIndex (1,5,9),false,(97293975471/100000000000)⟩, ⟨areaIndex (1,7,8),true,(107711/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(277649/1000000)⟩, ⟨areaIndex (1,7,9),true,(77273/500000)⟩, ⟨areaIndex (1,7,9),false,(366549/500000)⟩,
   ⟨areaIndex (1,8,9),true,(72659/500000)⟩, ⟨areaIndex (1,8,9),false,(586997/1000000)⟩, ⟨areaIndex (2,3,4),true,(357231/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(716567/1000000)⟩, ⟨areaIndex (2,3,5),true,(146817/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(34247/200000)⟩, ⟨areaIndex (2,3,7),false,(474331/1000000)⟩, ⟨areaIndex (2,3,8),true,(265879/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(266889/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(224520596469/500000000000)⟩,
   ⟨areaIndex (2,4,5),true,(283433/1000000)⟩, ⟨areaIndex (2,4,5),false,(642769/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(81339/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(341647/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(716567/1000000)⟩, ⟨areaIndex (2,5,7),true,(321457/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(308743/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(172113/500000)⟩,
   ⟨areaIndex (2,5,9),true,(8239/62500)⟩, ⟨areaIndex (2,5,9),false,(222507973607/250000000000)⟩, ⟨areaIndex (2,7,8),true,(26847/200000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,7,9),true,(12661/125000)⟩, ⟨areaIndex (2,7,9),false,(16388491301/31250000000)⟩,
   ⟨areaIndex (2,8,9),true,(102581/1000000)⟩, ⟨areaIndex (2,8,9),false,(113967/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(53183/200000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(324989/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(510989/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(164241/500000)⟩,
   ⟨areaIndex (3,5,8),true,(140111/500000)⟩, ⟨areaIndex (3,5,8),false,(543093/1000000)⟩, ⟨areaIndex (3,5,9),true,(107343/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(59257/250000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(11659/25000)⟩, ⟨areaIndex (3,8,9),true,(99489/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(601971/1000000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(256457/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97433/1000000)⟩, ⟨areaIndex (4,5,8),false,(163569/500000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),false,(2489611/4000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(311421/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(16801/31250)⟩, ⟨areaIndex (5,7,8),true,(47111/500000)⟩,
   ⟨areaIndex (5,7,8),false,(357093/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(480703/1000000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmStage0
