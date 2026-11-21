module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((153363/500000),(907/1000)), ((21133/200000),(69567/100000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(37522456427/200000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116534508677/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30599867711/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (46222782209/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (114865754018243/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (268607632813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83465491323/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (37522456427/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 0 8 1 3 4 5

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 4 8 0 2 3 5

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (0,3,5,8)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (1,3,4,7)

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (2,3,4,7)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (2,4,5,8)

def clause7 : Clause := [(relation7.index facts true).getD []]

def terms8 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms9 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms10 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms11 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[(0,2,3),(0,2,8)]), ((-1156/625),[(0,2,3)]), ((1156/625),[(2,3,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 3)
        (c := 4) (d := 8) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 8) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(3,4,8),(2,3,4)]), ((-1181569/1000000),[(3,4,8)]), ((1181569/1000000),[(2,4,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 8)
        (c := 0) (d := 2) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (0,2,3) true true
          [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((479/1000) : ℝ)^2 ≤ sarea (W 0) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (479/1000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation16 : Relation := .fan (1,3,4) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (1,5,7) 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .fan (2,3,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (2,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,5,7) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 5 0 3 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 7 0 2 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 7 0 2 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 7 1 3 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 7 2 3 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,4,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(2,4,5),(2,5,9)]), ((-1156/625),[(2,4,5)]), ((1156/625),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation32 : Relation := .fan (0,3,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 9 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 5 7 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 0 3 8 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 9 0 2 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[(0,3,5),(3,5,9)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   clause8_holds S hbox hs,
   clause9_holds S hbox hs,
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[56, 34, 55, 37, 1],⟨areaIndex (1,3,7),true,(27919/250000)⟩⟩, .regular ⟨.polynomial 1,[49, 35, 48, 38, 2],⟨areaIndex (2,3,7),true,(5557/50000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 65, 40, 77, 57, 66, 7],⟨areaIndex (0,3,8),true,(25811/250000)⟩⟩, .regular ⟨.polynomial 3,[76, 32, 50, 67, 74, 39, 20],⟨areaIndex (2,4,8),true,(48941/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 67, 37],⟨areaIndex (0,3,5),true,(72311/250000)⟩⟩, .regular ⟨.polynomial 5,[4, 57, 42],⟨areaIndex (1,3,4),true,(74419/250000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 51, 43],⟨areaIndex (2,3,4),true,(14857/50000)⟩⟩, .regular ⟨.polynomial 7,[3, 49, 36],⟨areaIndex (2,4,5),true,(141941/500000)⟩⟩,
   .regular ⟨.polynomial 8,[43],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 9,[47],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩,
   .support 10 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [65, 0] ⟨areaIndex (1,5,9),true,(4337/25000)⟩, .regular ⟨.polynomial 11,[77],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(4337/25000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (2,4,5),true,(141941/500000)⟩, ⟨areaIndex (2,3,4),true,(14857/50000)⟩,
   ⟨areaIndex (1,3,4),true,(74419/250000)⟩, ⟨areaIndex (0,3,5),true,(72311/250000)⟩, ⟨areaIndex (2,4,8),true,(48941/500000)⟩,
   ⟨areaIndex (0,3,8),true,(25811/250000)⟩, ⟨areaIndex (2,3,7),true,(5557/50000)⟩, ⟨areaIndex (1,3,7),true,(27919/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 13,[6],⟨areaIndex (2,4,5),false,(35143/50000)⟩⟩,
   .regular ⟨.polynomial 13,[6],⟨areaIndex (2,3,4),false,(358059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[33, 52, 80, 82, 3, 2, 1],⟨areaIndex (2,5,7),false,(152363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[31, 45, 79, 80, 92, 68, 66],⟨areaIndex (1,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[32, 46, 80, 81, 90, 10, 64],⟨areaIndex (2,3,8),true,(26051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[33, 47, 81, 82, 88, 63, 61],⟨areaIndex (2,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[4, 56, 64, 17, 41, 40],⟨areaIndex (0,2,7),false,(95887/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 53, 62, 2, 100, 99, 97],⟨areaIndex (0,1,8),true,(100501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[8, 54, 63, 3, 94, 38],⟨areaIndex (0,3,8),false,(124683/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[9, 55, 64, 4, 84, 29],⟨areaIndex (1,3,8),false,(45171/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 56, 65, 5, 10],⟨areaIndex (2,3,8),false,(107/200)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(45171/62500)⟩, ⟨areaIndex (0,3,8),false,(124683/200000)⟩,
   ⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (0,2,7),false,(95887/125000)⟩, ⟨areaIndex (2,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(26051/100000)⟩, ⟨areaIndex (1,7,8),true,(115293/1000000)⟩, ⟨areaIndex (2,5,7),false,(152363/250000)⟩,
   ⟨areaIndex (2,3,4),false,(358059/500000)⟩, ⟨areaIndex (2,4,5),false,(35143/50000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 57, 66, 6, 9, 25],⟨areaIndex (3,4,8),false,(143883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[12, 58, 67, 7, 27, 15],⟨areaIndex (3,8,9),false,(509821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[10, 52, 7, 68, 46, 6],⟨areaIndex (0,2,8),false,(164041/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[28, 57, 61, 64, 100, 99, 15],⟨areaIndex (0,2,7),true,(104483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[29, 58, 62, 65, 22, 83],⟨areaIndex (1,3,7),true,(3583/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[30, 59, 63, 66, 22, 76],⟨areaIndex (2,3,7),true,(22807/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[31, 60, 64, 67, 17, 16],⟨areaIndex (2,5,7),false,(603027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 59, 63, 68, 110, 109, 10],⟨areaIndex (0,1,7),true,(54763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[32, 59, 63, 69, 14, 28, 71],⟨areaIndex (2,7,8),true,(116101/1000000)⟩⟩, .support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [9, 6] ⟨areaIndex (0,2,3),false,(829149/1000000)⟩,
   .support 15 ⟨areaIndex (3,4,8), areaIndex (2,3,4), areaIndex (2,4,8), (1181569/1000000)⟩ [70, 19] ⟨areaIndex (2,4,8),true,(21981/200000)⟩, .regular ⟨.polynomial 16,[6, 87, 72],⟨areaIndex (1,3,4),true,(18791/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(18791/62500)⟩, ⟨areaIndex (2,4,8),true,(21981/200000)⟩, ⟨areaIndex (0,2,3),false,(829149/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(116101/1000000)⟩, ⟨areaIndex (0,1,7),true,(54763/500000)⟩, ⟨areaIndex (2,5,7),false,(603027/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(22807/200000)⟩, ⟨areaIndex (1,3,7),true,(3583/31250)⟩, ⟨areaIndex (0,2,7),true,(104483/500000)⟩,
   ⟨areaIndex (0,2,8),false,(164041/250000)⟩, ⟨areaIndex (3,8,9),false,(509821/1000000)⟩, ⟨areaIndex (3,4,8),false,(143883/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 17,[85, 19, 62],⟨areaIndex (1,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 82, 74],⟨areaIndex (2,3,4),true,(60007/200000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 80, 71],⟨areaIndex (2,3,5),true,(44651/100000)⟩⟩, .regular ⟨.polynomial 20,[4, 81, 68],⟨areaIndex (2,4,5),true,(59181/200000)⟩⟩,
   .regular ⟨.polynomial 21,[82, 7, 66],⟨areaIndex (2,5,7),true,(302101/1000000)⟩⟩, .regular ⟨.polynomial 22,[114, 1, 29, 3, 28],⟨areaIndex (0,2,4),true,(210501/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 76, 97, 79, 43],⟨areaIndex (1,3,7),true,(28783/250000)⟩⟩, .regular ⟨.polynomial 1,[5, 77, 4, 80, 44],⟨areaIndex (2,3,7),true,(23831/200000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 79, 88, 82, 29],⟨areaIndex (4,5,9),true,(151517/1000000)⟩⟩, .regular ⟨.polynomial 24,[113, 87, 81, 33, 109, 6, 31],⟨areaIndex (0,3,8),true,(41349/200000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 80, 112, 2, 34, 83, 32],⟨areaIndex (0,3,7),true,(112067/1000000)⟩⟩, .regular ⟨.polynomial 26,[120, 77, 42, 92, 35, 84, 34],⟨areaIndex (0,4,7),true,(20593/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(20593/200000)⟩, ⟨areaIndex (0,3,7),true,(112067/1000000)⟩, ⟨areaIndex (0,3,8),true,(41349/200000)⟩,
   ⟨areaIndex (4,5,9),true,(151517/1000000)⟩, ⟨areaIndex (2,3,7),true,(23831/200000)⟩, ⟨areaIndex (1,3,7),true,(28783/250000)⟩,
   ⟨areaIndex (0,2,4),true,(210501/1000000)⟩, ⟨areaIndex (2,5,7),true,(302101/1000000)⟩, ⟨areaIndex (2,4,5),true,(59181/200000)⟩,
   ⟨areaIndex (2,3,5),true,(44651/100000)⟩, ⟨areaIndex (2,3,4),true,(60007/200000)⟩, ⟨areaIndex (1,5,7),true,(301293/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[103, 75, 37, 85, 102, 78, 38],⟨areaIndex (1,4,7),true,(26577/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 76, 90, 86, 95, 79, 39],⟨areaIndex (2,4,7),true,(97853/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[123, 79, 11, 114, 38, 86, 67],⟨areaIndex (2,4,8),true,(79963/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 3, 88],⟨areaIndex (0,3,4),true,(4813/15625)⟩⟩,
   .regular ⟨.polynomial 4,[6, 115, 85],⟨areaIndex (0,3,5),true,(78549/200000)⟩⟩, .regular ⟨.polynomial 5,[10, 4, 90],⟨areaIndex (1,3,4),true,(7861/25000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 4, 91],⟨areaIndex (2,3,4),true,(38751/125000)⟩⟩, .regular ⟨.polynomial 7,[4, 97, 84],⟨areaIndex (2,4,5),true,(172963/500000)⟩⟩,
   .regular ⟨.polynomial 30,[11],⟨areaIndex (2,5,9),false,(848483/1000000)⟩⟩, .regular ⟨.polynomial 12,[18],⟨areaIndex (3,4,5),false,(55349/100000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(86249/125000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,4),false,(327037/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(327037/500000)⟩, ⟨areaIndex (2,4,5),false,(86249/125000)⟩, ⟨areaIndex (3,4,5),false,(55349/100000)⟩,
   ⟨areaIndex (2,5,9),false,(848483/1000000)⟩, ⟨areaIndex (2,4,5),true,(172963/500000)⟩, ⟨areaIndex (2,3,4),true,(38751/125000)⟩,
   ⟨areaIndex (1,3,4),true,(7861/25000)⟩, ⟨areaIndex (0,3,5),true,(78549/200000)⟩, ⟨areaIndex (0,3,4),true,(4813/15625)⟩,
   ⟨areaIndex (2,4,8),true,(79963/500000)⟩, ⟨areaIndex (2,4,7),true,(97853/1000000)⟩, ⟨areaIndex (1,4,7),true,(26577/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[75, 89, 123, 124, 28, 11, 23],⟨areaIndex (1,7,8),true,(8129/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[76, 90, 124, 125, 134, 6, 22],⟨areaIndex (2,3,8),true,(5311/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[77, 91, 125, 126, 34, 12, 21],⟨areaIndex (2,7,8),true,(33913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 100, 13, 19, 29, 84],⟨areaIndex (0,2,7),false,(374193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[51, 97, 106, 2, 4, 6],⟨areaIndex (3,4,8),false,(532661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[34, 91, 2, 107, 85, 1],⟨areaIndex (0,2,8),false,(326001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[8, 96, 100, 103, 139, 24, 54],⟨areaIndex (0,2,7),true,(225289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[9, 97, 101, 104, 15, 14],⟨areaIndex (0,3,7),true,(117747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[10, 98, 102, 105, 14, 123],⟨areaIndex (1,3,7),true,(61759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[11, 99, 103, 106, 14, 30],⟨areaIndex (2,3,7),true,(127113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 100, 104, 107, 57, 11],⟨areaIndex (2,5,7),false,(118929/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 99, 103, 108, 150, 149, 50],⟨areaIndex (0,1,7),true,(27563/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(27563/250000)⟩, ⟨areaIndex (2,5,7),false,(118929/200000)⟩, ⟨areaIndex (2,3,7),true,(127113/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(61759/500000)⟩, ⟨areaIndex (0,3,7),true,(117747/1000000)⟩, ⟨areaIndex (0,2,7),true,(225289/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(326001/500000)⟩, ⟨areaIndex (3,4,8),false,(532661/1000000)⟩, ⟨areaIndex (0,2,7),false,(374193/500000)⟩,
   ⟨areaIndex (2,7,8),true,(33913/250000)⟩, ⟨areaIndex (2,3,8),true,(5311/20000)⟩, ⟨areaIndex (1,7,8),true,(8129/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [48, 6] ⟨areaIndex (0,2,3),false,(206567/250000)⟩, .support 31 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [17, 16] ⟨areaIndex (4,5,9),true,(46809/250000)⟩,
   .regular ⟨.polynomial 32,[6, 26, 111],⟨areaIndex (0,3,4),true,(19607/62500)⟩⟩, .regular ⟨.polynomial 16,[6, 26, 112],⟨areaIndex (1,3,4),true,(161413/500000)⟩⟩,
   .regular ⟨.polynomial 17,[125, 15, 102],⟨areaIndex (1,5,7),true,(9877/31250)⟩⟩, .regular ⟨.polynomial 18,[7, 27, 114],⟨areaIndex (2,3,4),true,(158983/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 120, 111],⟨areaIndex (2,3,5),true,(9031/20000)⟩⟩, .regular ⟨.polynomial 21,[121, 16, 105],⟨areaIndex (2,5,7),true,(80413/250000)⟩⟩,
   .regular ⟨.polynomial 22,[153, 24, 68, 2, 67],⟨areaIndex (0,2,4),true,(116699/500000)⟩⟩, .regular ⟨.polynomial 0,[5, 115, 136, 118, 23],⟨areaIndex (1,3,7),true,(1952/15625)⟩⟩,
   .regular ⟨.polynomial 1,[4, 116, 3, 119, 24],⟨areaIndex (2,3,7),true,(129297/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 125, 119, 71, 147, 4, 24],⟨areaIndex (0,3,8),true,(215959/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(215959/1000000)⟩, ⟨areaIndex (2,3,7),true,(129297/1000000)⟩, ⟨areaIndex (1,3,7),true,(1952/15625)⟩,
   ⟨areaIndex (0,2,4),true,(116699/500000)⟩, ⟨areaIndex (2,5,7),true,(80413/250000)⟩, ⟨areaIndex (2,3,5),true,(9031/20000)⟩,
   ⟨areaIndex (2,3,4),true,(158983/500000)⟩, ⟨areaIndex (1,5,7),true,(9877/31250)⟩, ⟨areaIndex (1,3,4),true,(161413/500000)⟩,
   ⟨areaIndex (0,3,4),true,(19607/62500)⟩, ⟨areaIndex (4,5,9),true,(46809/250000)⟩, ⟨areaIndex (0,2,3),false,(206567/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[3, 118, 150, 1, 72, 121, 25],⟨areaIndex (0,3,7),true,(1896/15625)⟩⟩, .regular ⟨.polynomial 26,[158, 115, 32, 35, 73, 122, 72],⟨areaIndex (0,4,7),true,(118959/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 113, 127, 123, 132, 116, 76],⟨areaIndex (2,4,7),true,(98633/1000000)⟩⟩, .regular ⟨.polynomial 3,[160, 116, 8, 151, 75, 123, 104],⟨areaIndex (2,4,8),true,(160459/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 2, 125],⟨areaIndex (0,3,4),true,(333303/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 152, 122],⟨areaIndex (0,3,5),true,(401959/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 41, 127],⟨areaIndex (1,3,4),true,(81059/250000)⟩⟩, .regular ⟨.polynomial 6,[8, 4, 128],⟨areaIndex (2,3,4),true,(32093/100000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 134, 121],⟨areaIndex (2,4,5),true,(346459/1000000)⟩⟩, .regular ⟨.polynomial 30,[19],⟨areaIndex (2,5,9),false,(203191/250000)⟩⟩,
   .regular ⟨.polynomial 12,[15],⟨areaIndex (3,4,5),false,(10969/20000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(67907/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(67907/100000)⟩, ⟨areaIndex (3,4,5),false,(10969/20000)⟩, ⟨areaIndex (2,5,9),false,(203191/250000)⟩,
   ⟨areaIndex (2,4,5),true,(346459/1000000)⟩, ⟨areaIndex (2,3,4),true,(32093/100000)⟩, ⟨areaIndex (1,3,4),true,(81059/250000)⟩,
   ⟨areaIndex (0,3,5),true,(401959/1000000)⟩, ⟨areaIndex (0,3,4),true,(333303/1000000)⟩, ⟨areaIndex (2,4,8),true,(160459/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(98633/1000000)⟩, ⟨areaIndex (0,4,7),true,(118959/1000000)⟩, ⟨areaIndex (0,3,7),true,(1896/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,4),false,(653541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[112, 126, 160, 161, 25, 48, 20],⟨areaIndex (1,7,8),true,(131921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[113, 127, 161, 162, 171, 6, 19],⟨areaIndex (2,3,8),true,(267463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[114, 128, 162, 163, 32, 12, 19],⟨areaIndex (2,7,8),true,(2196/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 137, 13, 17, 27, 121],⟨areaIndex (0,2,7),false,(37389/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[88, 134, 143, 2, 4, 6],⟨areaIndex (3,4,8),false,(265129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[31, 128, 2, 144, 122, 1],⟨areaIndex (0,2,8),false,(650161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[8, 133, 137, 140, 176, 22, 91],⟨areaIndex (0,2,7),true,(238893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[9, 134, 138, 141, 15, 14],⟨areaIndex (0,3,7),true,(124677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[10, 135, 139, 142, 14, 160],⟨areaIndex (1,3,7),true,(25263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[11, 136, 140, 143, 14, 27],⟨areaIndex (2,3,7),true,(32747/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 137, 141, 144, 94, 11],⟨areaIndex (2,5,7),false,(591631/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(591631/1000000)⟩, ⟨areaIndex (2,3,7),true,(32747/250000)⟩, ⟨areaIndex (1,3,7),true,(25263/200000)⟩,
   ⟨areaIndex (0,3,7),true,(124677/1000000)⟩, ⟨areaIndex (0,2,7),true,(238893/1000000)⟩, ⟨areaIndex (0,2,8),false,(650161/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(265129/500000)⟩, ⟨areaIndex (0,2,7),false,(37389/50000)⟩, ⟨areaIndex (2,7,8),true,(2196/15625)⟩,
   ⟨areaIndex (2,3,8),true,(267463/1000000)⟩, ⟨areaIndex (1,7,8),true,(131921/1000000)⟩, ⟨areaIndex (2,3,4),false,(653541/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 136, 140, 145, 187, 186, 87],⟨areaIndex (0,1,7),true,(13787/125000)⟩⟩, .support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [85, 6] ⟨areaIndex (0,2,3),false,(33/40)⟩,
   .support 31 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [17, 16] ⟨areaIndex (4,5,9),true,(38843/200000)⟩, .regular ⟨.polynomial 32,[6, 25, 148],⟨areaIndex (0,3,4),true,(84159/250000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 63, 149],⟨areaIndex (1,3,4),true,(325623/1000000)⟩⟩, .regular ⟨.polynomial 17,[162, 15, 139],⟨areaIndex (1,5,7),true,(317921/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 27, 151],⟨areaIndex (2,3,4),true,(322621/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 157, 148],⟨areaIndex (2,3,5),true,(453463/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[158, 16, 142],⟨areaIndex (2,5,7),true,(20409/62500)⟩⟩, .regular ⟨.polynomial 22,[190, 24, 105, 2, 104],⟨areaIndex (0,2,4),true,(235369/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 152, 28, 155, 23],⟨areaIndex (0,3,7),true,(62621/500000)⟩⟩, .regular ⟨.polynomial 0,[6, 153, 174, 156, 24],⟨areaIndex (1,3,7),true,(2531/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(2531/20000)⟩, ⟨areaIndex (0,3,7),true,(62621/500000)⟩, ⟨areaIndex (0,2,4),true,(235369/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(20409/62500)⟩, ⟨areaIndex (2,3,5),true,(453463/1000000)⟩, ⟨areaIndex (2,3,4),true,(322621/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(317921/1000000)⟩, ⟨areaIndex (1,3,4),true,(325623/1000000)⟩, ⟨areaIndex (0,3,4),true,(84159/250000)⟩,
   ⟨areaIndex (4,5,9),true,(38843/200000)⟩, ⟨areaIndex (0,2,3),false,(33/40)⟩, ⟨areaIndex (0,1,7),true,(13787/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 1,[5, 154, 4, 157, 25],⟨areaIndex (2,3,7),true,(131599/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 163, 157, 109, 185, 5, 25],⟨areaIndex (0,3,8),true,(111417/500000)⟩⟩,
   .regular ⟨.polynomial 26,[195, 152, 32, 35, 110, 159, 109],⟨areaIndex (0,4,7),true,(30161/250000)⟩⟩, .regular ⟨.polynomial 28,[7, 150, 164, 160, 169, 153, 113],⟨areaIndex (2,4,7),true,(98929/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[197, 153, 8, 188, 112, 160, 141],⟨areaIndex (2,4,8),true,(160661/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 2, 162],⟨areaIndex (0,3,4),true,(169443/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 189, 159],⟨areaIndex (0,3,5),true,(204417/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 78, 164],⟨areaIndex (1,3,4),true,(162929/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 4, 165],⟨areaIndex (2,3,4),true,(40441/125000)⟩⟩, .regular ⟨.polynomial 7,[4, 171, 158],⟨areaIndex (2,4,5),true,(346661/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19],⟨areaIndex (2,5,9),false,(161157/200000)⟩⟩, .regular ⟨.polynomial 12,[15],⟨areaIndex (3,4,5),false,(546537/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(546537/1000000)⟩, ⟨areaIndex (2,5,9),false,(161157/200000)⟩, ⟨areaIndex (2,4,5),true,(346661/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(40441/125000)⟩, ⟨areaIndex (1,3,4),true,(162929/500000)⟩, ⟨areaIndex (0,3,5),true,(204417/500000)⟩,
   ⟨areaIndex (0,3,4),true,(169443/500000)⟩, ⟨areaIndex (2,4,8),true,(160661/1000000)⟩, ⟨areaIndex (2,4,7),true,(98929/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(30161/250000)⟩, ⟨areaIndex (0,3,8),true,(111417/500000)⟩, ⟨areaIndex (2,3,7),true,(131599/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(84559/125000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,4),false,(653339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[149, 163, 197, 198, 25, 85, 20],⟨areaIndex (1,7,8),true,(132149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[150, 164, 198, 199, 208, 6, 19],⟨areaIndex (2,3,8),true,(67001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[151, 165, 199, 200, 32, 12, 19],⟨areaIndex (2,7,8),true,(71493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 174, 13, 16, 27, 158],⟨areaIndex (0,2,7),false,(373761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[125, 171, 180, 2, 4, 6],⟨areaIndex (3,4,8),false,(529367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[31, 165, 2, 181, 159, 1],⟨areaIndex (0,2,8),false,(16237/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[8, 170, 174, 177, 213, 22, 128],⟨areaIndex (0,2,7),true,(11963/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[9, 171, 175, 178, 15, 14],⟨areaIndex (0,3,7),true,(127233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[10, 172, 176, 179, 14, 197],⟨areaIndex (1,3,7),true,(127033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[11, 173, 177, 180, 14, 27],⟨areaIndex (2,3,7),true,(66107/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(66107/500000)⟩, ⟨areaIndex (1,3,7),true,(127033/1000000)⟩, ⟨areaIndex (0,3,7),true,(127233/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(11963/50000)⟩, ⟨areaIndex (0,2,8),false,(16237/25000)⟩, ⟨areaIndex (3,4,8),false,(529367/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(373761/500000)⟩, ⟨areaIndex (2,7,8),true,(71493/500000)⟩, ⟨areaIndex (2,3,8),true,(67001/250000)⟩,
   ⟨areaIndex (1,7,8),true,(132149/1000000)⟩, ⟨areaIndex (2,3,4),false,(653339/1000000)⟩, ⟨areaIndex (2,4,5),false,(84559/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 174, 178, 181, 131, 11],⟨areaIndex (2,5,7),false,(36921/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 173, 177, 182, 224, 223, 124],⟨areaIndex (0,1,7),true,(110313/1000000)⟩⟩,
   .support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [122, 6] ⟨areaIndex (0,2,3),false,(824531/1000000)⟩, .support 31 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [17, 16] ⟨areaIndex (4,5,9),true,(48909/250000)⟩,
   .regular ⟨.polynomial 32,[6, 25, 185],⟨areaIndex (0,3,4),true,(340877/1000000)⟩⟩, .regular ⟨.polynomial 16,[6, 100, 186],⟨areaIndex (1,3,4),true,(326341/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[199, 15, 176],⟨areaIndex (1,5,7),true,(318149/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 27, 188],⟨areaIndex (2,3,4),true,(324143/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 194, 185],⟨areaIndex (2,3,5),true,(113501/250000)⟩⟩, .regular ⟨.polynomial 21,[195, 16, 179],⟨areaIndex (2,5,7),true,(164493/500000)⟩⟩,
   .regular ⟨.polynomial 22,[227, 24, 142, 2, 141],⟨areaIndex (0,2,4),true,(118011/500000)⟩⟩, .regular ⟨.polynomial 33,[6, 189, 28, 192, 23],⟨areaIndex (0,3,7),true,(31893/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(31893/250000)⟩, ⟨areaIndex (0,2,4),true,(118011/500000)⟩, ⟨areaIndex (2,5,7),true,(164493/500000)⟩,
   ⟨areaIndex (2,3,5),true,(113501/250000)⟩, ⟨areaIndex (2,3,4),true,(324143/1000000)⟩, ⟨areaIndex (1,5,7),true,(318149/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(326341/1000000)⟩, ⟨areaIndex (0,3,4),true,(340877/1000000)⟩, ⟨areaIndex (4,5,9),true,(48909/250000)⟩,
   ⟨areaIndex (0,2,3),false,(824531/1000000)⟩, ⟨areaIndex (0,1,7),true,(110313/1000000)⟩, ⟨areaIndex (2,5,7),false,(36921/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[6, 190, 211, 193, 24],⟨areaIndex (1,3,7),true,(25423/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 191, 4, 194, 25],⟨areaIndex (2,3,7),true,(132411/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 200, 194, 146, 222, 5, 25],⟨areaIndex (0,3,8),true,(224347/1000000)⟩⟩, .regular ⟨.polynomial 26,[232, 189, 32, 35, 147, 196, 146],⟨areaIndex (0,4,7),true,(15219/125000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 187, 201, 197, 206, 190, 150],⟨areaIndex (2,4,7),true,(24753/250000)⟩⟩, .regular ⟨.polynomial 3,[234, 190, 8, 225, 149, 197, 178],⟨areaIndex (2,4,8),true,(80359/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 2, 199],⟨areaIndex (0,3,4),true,(85581/250000)⟩⟩, .regular ⟨.polynomial 4,[4, 226, 196],⟨areaIndex (0,3,5),true,(410347/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 115, 201],⟨areaIndex (1,3,4),true,(326423/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 4, 202],⟨areaIndex (2,3,4),true,(324423/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 208, 195],⟨areaIndex (2,4,5),true,(173359/500000)⟩⟩, .regular ⟨.polynomial 30,[19],⟨areaIndex (2,5,9),false,(201091/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(201091/250000)⟩, ⟨areaIndex (2,4,5),true,(173359/500000)⟩, ⟨areaIndex (2,3,4),true,(324423/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(326423/1000000)⟩, ⟨areaIndex (0,3,5),true,(410347/1000000)⟩, ⟨areaIndex (0,3,4),true,(85581/250000)⟩,
   ⟨areaIndex (2,4,8),true,(80359/500000)⟩, ⟨areaIndex (2,4,7),true,(24753/250000)⟩, ⟨areaIndex (0,4,7),true,(15219/125000)⟩,
   ⟨areaIndex (0,3,8),true,(224347/1000000)⟩, ⟨areaIndex (2,3,7),true,(132411/1000000)⟩, ⟨areaIndex (1,3,7),true,(25423/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[15],⟨areaIndex (3,4,5),false,(136499/250000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(675577/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,4),false,(326641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[186, 200, 234, 235, 25, 122, 20],⟨areaIndex (1,7,8),true,(132179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[187, 201, 235, 236, 245, 6, 19],⟨areaIndex (2,3,8),true,(16761/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[188, 202, 236, 237, 32, 12, 19],⟨areaIndex (2,7,8),true,(71693/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 211, 13, 16, 27, 195],⟨areaIndex (0,2,7),false,(93429/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[162, 208, 217, 2, 4, 6],⟨areaIndex (3,4,8),false,(66139/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[31, 202, 2, 218, 196, 1],⟨areaIndex (0,2,8),false,(324637/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[8, 207, 211, 214, 250, 22, 165],⟨areaIndex (0,2,7),true,(11969/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[9, 208, 212, 215, 15, 14],⟨areaIndex (0,3,7),true,(128203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[10, 209, 213, 216, 14, 234],⟨areaIndex (1,3,7),true,(25451/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(25451/200000)⟩, ⟨areaIndex (0,3,7),true,(128203/1000000)⟩, ⟨areaIndex (0,2,7),true,(11969/50000)⟩,
   ⟨areaIndex (0,2,8),false,(324637/500000)⟩, ⟨areaIndex (3,4,8),false,(66139/125000)⟩, ⟨areaIndex (0,2,7),false,(93429/125000)⟩,
   ⟨areaIndex (2,7,8),true,(71693/500000)⟩, ⟨areaIndex (2,3,8),true,(16761/62500)⟩, ⟨areaIndex (1,7,8),true,(132179/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(326641/500000)⟩, ⟨areaIndex (2,4,5),false,(675577/1000000)⟩, ⟨areaIndex (3,4,5),false,(136499/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[11, 210, 214, 217, 14, 27],⟨areaIndex (2,3,7),true,(13259/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 211, 215, 218, 168, 11],⟨areaIndex (2,5,7),false,(118091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 210, 214, 219, 261, 260, 161],⟨areaIndex (0,1,7),true,(110317/1000000)⟩⟩, .support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [159, 6] ⟨areaIndex (0,2,3),false,(82439/100000)⟩,
   .support 31 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [17, 16] ⟨areaIndex (4,5,9),true,(39187/200000)⟩, .regular ⟨.polynomial 32,[6, 25, 222],⟨areaIndex (0,3,4),true,(68591/200000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 137, 223],⟨areaIndex (1,3,4),true,(326563/1000000)⟩⟩, .regular ⟨.polynomial 17,[236, 15, 213],⟨areaIndex (1,5,7),true,(318179/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 27, 225],⟨areaIndex (2,3,4),true,(162301/500000)⟩⟩, .regular ⟨.polynomial 19,[16, 231, 222],⟨areaIndex (2,3,5),true,(14193/31250)⟩⟩,
   .regular ⟨.polynomial 21,[232, 16, 216],⟨areaIndex (2,5,7),true,(164693/500000)⟩⟩, .regular ⟨.polynomial 22,[264, 24, 179, 2, 178],⟨areaIndex (0,2,4),true,(118109/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(118109/500000)⟩, ⟨areaIndex (2,5,7),true,(164693/500000)⟩, ⟨areaIndex (2,3,5),true,(14193/31250)⟩,
   ⟨areaIndex (2,3,4),true,(162301/500000)⟩, ⟨areaIndex (1,5,7),true,(318179/1000000)⟩, ⟨areaIndex (1,3,4),true,(326563/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(68591/200000)⟩, ⟨areaIndex (4,5,9),true,(39187/200000)⟩, ⟨areaIndex (0,2,3),false,(82439/100000)⟩,
   ⟨areaIndex (0,1,7),true,(110317/1000000)⟩, ⟨areaIndex (2,5,7),false,(118091/200000)⟩, ⟨areaIndex (2,3,7),true,(13259/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[6, 226, 28, 229, 23],⟨areaIndex (0,3,7),true,(12831/100000)⟩⟩, .regular ⟨.polynomial 0,[6, 227, 248, 230, 24],⟨areaIndex (1,3,7),true,(127279/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 228, 4, 231, 25],⟨areaIndex (2,3,7),true,(132649/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 237, 231, 183, 259, 5, 25],⟨areaIndex (0,3,8),true,(112477/500000)⟩⟩,
   .regular ⟨.polynomial 26,[269, 226, 32, 35, 184, 233, 183],⟨areaIndex (0,4,7),true,(122007/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 224, 238, 234, 243, 227, 187],⟨areaIndex (2,4,7),true,(99039/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[271, 227, 8, 262, 186, 234, 215],⟨areaIndex (2,4,8),true,(5023/31250)⟩⟩, .regular ⟨.polynomial 29,[6, 2, 236],⟨areaIndex (0,3,4),true,(343317/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 263, 233],⟨areaIndex (0,3,5),true,(205477/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 152, 238],⟨areaIndex (1,3,4),true,(326587/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 4, 239],⟨areaIndex (2,3,4),true,(20293/62500)⟩⟩, .regular ⟨.polynomial 7,[4, 245, 232],⟨areaIndex (2,4,5),true,(21671/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(21671/62500)⟩, ⟨areaIndex (2,3,4),true,(20293/62500)⟩, ⟨areaIndex (1,3,4),true,(326587/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(205477/500000)⟩, ⟨areaIndex (0,3,4),true,(343317/1000000)⟩, ⟨areaIndex (2,4,8),true,(5023/31250)⟩,
   ⟨areaIndex (2,4,7),true,(99039/1000000)⟩, ⟨areaIndex (0,4,7),true,(122007/1000000)⟩, ⟨areaIndex (0,3,8),true,(112477/500000)⟩,
   ⟨areaIndex (2,3,7),true,(132649/1000000)⟩, ⟨areaIndex (1,3,7),true,(127279/1000000)⟩, ⟨areaIndex (0,3,7),true,(12831/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[19],⟨areaIndex (2,5,9),false,(160813/200000)⟩⟩, .regular ⟨.polynomial 12,[15],⟨areaIndex (3,4,5),false,(17057/31250)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(42207/62500)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,4),false,(40829/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[223, 237, 271, 272, 25, 159, 20],⟨areaIndex (1,7,8),true,(132183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[224, 238, 272, 273, 282, 6, 19],⟨areaIndex (2,3,8),true,(67057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[225, 239, 273, 274, 32, 12, 19],⟨areaIndex (2,7,8),true,(143469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 248, 13, 16, 27, 232],⟨areaIndex (0,2,7),false,(186851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[30, 238, 1, 254, 232, 0],⟨areaIndex (0,2,8),false,(649209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[7, 243, 247, 250, 286, 21, 201],⟨areaIndex (0,2,7),true,(29927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[8, 244, 248, 251, 14, 13],⟨areaIndex (0,3,7),true,(32129/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[9, 245, 249, 252, 13, 270],⟨areaIndex (1,3,7),true,(127323/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(127323/1000000)⟩, ⟨areaIndex (0,3,7),true,(32129/250000)⟩, ⟨areaIndex (0,2,7),true,(29927/125000)⟩,
   ⟨areaIndex (0,2,8),false,(649209/1000000)⟩, ⟨areaIndex (0,2,7),false,(186851/250000)⟩, ⟨areaIndex (2,7,8),true,(143469/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(67057/250000)⟩, ⟨areaIndex (1,7,8),true,(132183/1000000)⟩, ⟨areaIndex (2,3,4),false,(40829/62500)⟩,
   ⟨areaIndex (2,4,5),false,(42207/62500)⟩, ⟨areaIndex (3,4,5),false,(17057/31250)⟩, ⟨areaIndex (2,5,9),false,(160813/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[10, 246, 250, 253, 13, 26],⟨areaIndex (2,3,7),true,(66353/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[11, 247, 251, 254, 204, 10],⟨areaIndex (2,5,7),false,(590369/1000000)⟩⟩,
   .support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [194, 5] ⟨areaIndex (0,2,3),false,(164869/200000)⟩, .support 31 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [15, 14] ⟨areaIndex (4,5,9),true,(196001/1000000)⟩,
   .regular ⟨.polynomial 32,[5, 23, 257],⟨areaIndex (0,3,4),true,(343523/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 172, 258],⟨areaIndex (1,3,4),true,(326631/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[271, 13, 248],⟨areaIndex (1,5,7),true,(318183/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 25, 260],⟨areaIndex (2,3,4),true,(64949/200000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 266, 257],⟨areaIndex (2,3,5),true,(113557/250000)⟩⟩, .regular ⟨.polynomial 21,[267, 14, 251],⟨areaIndex (2,5,7),true,(329469/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[299, 22, 214, 2, 213],⟨areaIndex (0,2,4),true,(236279/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 261, 26, 264, 21],⟨areaIndex (0,3,7),true,(128551/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(128551/1000000)⟩, ⟨areaIndex (0,2,4),true,(236279/1000000)⟩, ⟨areaIndex (2,5,7),true,(329469/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(113557/250000)⟩, ⟨areaIndex (2,3,4),true,(64949/200000)⟩, ⟨areaIndex (1,5,7),true,(318183/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(326631/1000000)⟩, ⟨areaIndex (0,3,4),true,(343523/1000000)⟩, ⟨areaIndex (4,5,9),true,(196001/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(164869/200000)⟩, ⟨areaIndex (2,5,7),false,(590369/1000000)⟩, ⟨areaIndex (2,3,7),true,(66353/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 0,[6, 262, 283, 265, 22],⟨areaIndex (1,3,7),true,(12733/100000)⟩⟩, .regular ⟨.polynomial 1,[5, 263, 4, 266, 23],⟨areaIndex (2,3,7),true,(33181/250000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 272, 266, 218, 294, 5, 23],⟨areaIndex (0,3,8),true,(28141/125000)⟩⟩, .regular ⟨.polynomial 26,[304, 261, 30, 33, 219, 268, 218],⟨areaIndex (0,4,7),true,(61053/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 259, 273, 269, 278, 262, 222],⟨areaIndex (2,4,7),true,(99047/1000000)⟩⟩, .regular ⟨.polynomial 3,[306, 262, 8, 297, 221, 269, 250],⟨areaIndex (2,4,8),true,(80371/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 2, 271],⟨areaIndex (0,3,4),true,(343657/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 298, 268],⟨areaIndex (0,3,5),true,(51391/125000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 187, 273],⟨areaIndex (1,3,4),true,(163319/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 4, 274],⟨areaIndex (2,3,4),true,(324771/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 280, 267],⟨areaIndex (2,4,5),true,(173371/500000)⟩⟩, .regular ⟨.polynomial 30,[19],⟨areaIndex (2,5,9),false,(803999/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(803999/1000000)⟩, ⟨areaIndex (2,4,5),true,(173371/500000)⟩, ⟨areaIndex (2,3,4),true,(324771/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(163319/500000)⟩, ⟨areaIndex (0,3,5),true,(51391/125000)⟩, ⟨areaIndex (0,3,4),true,(343657/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(80371/500000)⟩, ⟨areaIndex (2,4,7),true,(99047/1000000)⟩, ⟨areaIndex (0,4,7),true,(61053/500000)⟩,
   ⟨areaIndex (0,3,8),true,(28141/125000)⟩, ⟨areaIndex (2,3,7),true,(33181/250000)⟩, ⟨areaIndex (1,3,7),true,(12733/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[15],⟨areaIndex (3,4,5),false,(136443/250000)⟩⟩, .regular ⟨.polynomial 13,[3],⟨areaIndex (2,4,5),false,(675229/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (2,3,4),false,(326629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[258, 272, 306, 307, 316, 5, 18],⟨areaIndex (2,3,8),true,(67061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[259, 273, 307, 308, 30, 11, 18],⟨areaIndex (2,7,8),true,(143489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[2, 282, 12, 15, 26, 266],⟨areaIndex (0,2,7),false,(186849/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[3, 283, 13, 16, 258, 257],⟨areaIndex (1,2,7),false,(65301/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[29, 273, 2, 289, 267, 1],⟨areaIndex (0,2,8),false,(64919/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[7, 278, 282, 285, 321, 21, 236],⟨areaIndex (0,2,7),true,(59857/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[8, 279, 283, 286, 14, 13],⟨areaIndex (0,3,7),true,(25723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[9, 280, 284, 287, 13, 305],⟨areaIndex (1,3,7),true,(7959/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[10, 281, 285, 288, 13, 26],⟨areaIndex (2,3,7),true,(66371/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(66371/500000)⟩, ⟨areaIndex (1,3,7),true,(7959/62500)⟩, ⟨areaIndex (0,3,7),true,(25723/200000)⟩,
   ⟨areaIndex (0,2,7),true,(59857/250000)⟩, ⟨areaIndex (0,2,8),false,(64919/100000)⟩, ⟨areaIndex (1,2,7),false,(65301/100000)⟩,
   ⟨areaIndex (0,2,7),false,(186849/250000)⟩, ⟨areaIndex (2,7,8),true,(143489/1000000)⟩, ⟨areaIndex (2,3,8),true,(67061/250000)⟩,
   ⟨areaIndex (2,3,4),false,(326629/500000)⟩, ⟨areaIndex (2,4,5),false,(675229/1000000)⟩, ⟨areaIndex (3,4,5),false,(136443/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[11, 282, 286, 289, 239, 10],⟨areaIndex (2,5,7),false,(295171/500000)⟩⟩, .support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [229, 5] ⟨areaIndex (0,2,3),false,(206083/250000)⟩,
   .support 31 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [15, 14] ⟨areaIndex (4,5,9),true,(196017/1000000)⟩, .regular ⟨.polynomial 32,[5, 23, 292],⟨areaIndex (0,3,4),true,(343721/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 207, 293],⟨areaIndex (1,3,4),true,(81663/250000)⟩⟩, .regular ⟨.polynomial 18,[5, 24, 294],⟨areaIndex (2,3,4),true,(324789/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 300, 291],⟨areaIndex (2,3,5),true,(113561/250000)⟩⟩, .regular ⟨.polynomial 21,[301, 14, 285],⟨areaIndex (2,5,7),true,(329489/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[333, 21, 248, 2, 247],⟨areaIndex (0,2,4),true,(118149/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 295, 25, 298, 20],⟨areaIndex (0,3,7),true,(64313/500000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 296, 317, 299, 21],⟨areaIndex (1,3,7),true,(63673/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 297, 4, 300, 22],⟨areaIndex (2,3,7),true,(132747/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(132747/1000000)⟩, ⟨areaIndex (1,3,7),true,(63673/500000)⟩, ⟨areaIndex (0,3,7),true,(64313/500000)⟩,
   ⟨areaIndex (0,2,4),true,(118149/500000)⟩, ⟨areaIndex (2,5,7),true,(329489/1000000)⟩, ⟨areaIndex (2,3,5),true,(113561/250000)⟩,
   ⟨areaIndex (2,3,4),true,(324789/1000000)⟩, ⟨areaIndex (1,3,4),true,(81663/250000)⟩, ⟨areaIndex (0,3,4),true,(343721/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(196017/1000000)⟩, ⟨areaIndex (0,2,3),false,(206083/250000)⟩, ⟨areaIndex (2,5,7),false,(295171/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[8, 306, 300, 252, 328, 5, 22],⟨areaIndex (0,3,8),true,(45037/200000)⟩⟩, .regular ⟨.polynomial 26,[338, 295, 29, 32, 253, 302, 252],⟨areaIndex (0,4,7),true,(61067/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 293, 307, 303, 312, 296, 256],⟨areaIndex (2,4,7),true,(1981/20000)⟩⟩, .regular ⟨.polynomial 3,[340, 296, 8, 331, 255, 303, 284],⟨areaIndex (2,4,8),true,(20093/125000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 2, 305],⟨areaIndex (0,3,4),true,(4297/12500)⟩⟩, .regular ⟨.polynomial 4,[4, 332, 302],⟨areaIndex (0,3,5),true,(82237/200000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 221, 307],⟨areaIndex (1,3,4),true,(163327/500000)⟩⟩, .regular ⟨.polynomial 6,[7, 4, 308],⟨areaIndex (2,3,4),true,(324797/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 314, 301],⟨areaIndex (2,4,5),true,(43343/125000)⟩⟩, .regular ⟨.polynomial 34,[0],⟨areaIndex (2,4,9),false,(81657/125000)⟩⟩,
   .regular ⟨.polynomial 30,[19],⟨areaIndex (2,5,9),false,(803983/1000000)⟩⟩, .regular ⟨.polynomial 12,[16],⟨areaIndex (3,4,5),false,(136439/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(136439/250000)⟩, ⟨areaIndex (2,5,9),false,(803983/1000000)⟩, ⟨areaIndex (2,4,9),false,(81657/125000)⟩,
   ⟨areaIndex (2,4,5),true,(43343/125000)⟩, ⟨areaIndex (2,3,4),true,(324797/1000000)⟩, ⟨areaIndex (1,3,4),true,(163327/500000)⟩,
   ⟨areaIndex (0,3,5),true,(82237/200000)⟩, ⟨areaIndex (0,3,4),true,(4297/12500)⟩, ⟨areaIndex (2,4,8),true,(20093/125000)⟩,
   ⟨areaIndex (2,4,7),true,(1981/20000)⟩, ⟨areaIndex (0,4,7),true,(61067/500000)⟩, ⟨areaIndex (0,3,8),true,(45037/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 13,[4],⟨areaIndex (2,4,5),false,(675203/1000000)⟩⟩, .regular ⟨.polynomial 13,[4],⟨areaIndex (2,3,4),false,(81657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[293, 307, 341, 342, 357, 7, 333],⟨areaIndex (1,3,8),true,(204499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[294, 308, 342, 343, 352, 7, 20],⟨areaIndex (2,3,8),true,(268249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[295, 309, 343, 344, 31, 13, 20],⟨areaIndex (2,7,8),true,(28699/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[3, 318, 14, 17, 27, 302],⟨areaIndex (0,2,7),false,(747393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[4, 319, 15, 18, 351, 298, 296],⟨areaIndex (0,7,9),false,(727497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[5, 320, 16, 19, 340, 289, 287],⟨areaIndex (1,7,9),false,(144977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, true⟩,[6, 321, 17, 20, 286, 10],⟨areaIndex (2,7,9),false,(268079/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[272, 318, 327, 5, 358, 273],⟨areaIndex (0,2,8),true,(133471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[273, 319, 328, 6, 8, 10],⟨areaIndex (3,4,8),false,(528999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[274, 320, 329, 7, 13, 322, 278],⟨areaIndex (4,8,9),false,(32101/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(32101/62500)⟩, ⟨areaIndex (3,4,8),false,(528999/1000000)⟩, ⟨areaIndex (0,2,8),true,(133471/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(268079/500000)⟩, ⟨areaIndex (1,7,9),false,(144977/200000)⟩, ⟨areaIndex (0,7,9),false,(727497/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(747393/1000000)⟩, ⟨areaIndex (2,7,8),true,(28699/200000)⟩, ⟨areaIndex (2,3,8),true,(268249/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(204499/1000000)⟩, ⟨areaIndex (2,3,4),false,(81657/125000)⟩, ⟨areaIndex (2,4,5),false,(675203/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[35, 314, 7, 330, 308, 6],⟨areaIndex (0,2,8),false,(649183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 319, 323, 326, 362, 28, 277],⟨areaIndex (0,2,7),true,(239431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[14, 320, 324, 327, 21, 20],⟨areaIndex (0,3,7),true,(128647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[15, 321, 325, 328, 20, 346],⟨areaIndex (1,3,7),true,(2547/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[16, 322, 326, 329, 20, 33],⟨areaIndex (2,3,7),true,(132753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 321, 325, 330, 372, 371, 272],⟨areaIndex (0,1,7),true,(1379/12500)⟩⟩,
   .support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [270, 5] ⟨areaIndex (0,2,3),false,(824327/1000000)⟩, .support 31 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [22, 20] ⟨areaIndex (4,5,9),true,(196021/1000000)⟩,
   .regular ⟨.polynomial 32,[5, 30, 333],⟨areaIndex (0,3,4),true,(343781/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 248, 334],⟨areaIndex (1,3,4),true,(163329/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 31, 335],⟨areaIndex (2,3,4),true,(324803/1000000)⟩⟩, .regular ⟨.polynomial 19,[19, 341, 332],⟨areaIndex (2,3,5),true,(454249/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(454249/1000000)⟩, ⟨areaIndex (2,3,4),true,(324803/1000000)⟩, ⟨areaIndex (1,3,4),true,(163329/500000)⟩,
   ⟨areaIndex (0,3,4),true,(343781/1000000)⟩, ⟨areaIndex (4,5,9),true,(196021/1000000)⟩, ⟨areaIndex (0,2,3),false,(824327/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1379/12500)⟩, ⟨areaIndex (2,3,7),true,(132753/1000000)⟩, ⟨areaIndex (1,3,7),true,(2547/20000)⟩,
   ⟨areaIndex (0,3,7),true,(128647/1000000)⟩, ⟨areaIndex (0,2,7),true,(239431/1000000)⟩, ⟨areaIndex (0,2,8),false,(649183/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[342, 19, 326],⟨areaIndex (2,5,7),true,(65899/200000)⟩⟩, .regular ⟨.polynomial 22,[374, 28, 289, 2, 288],⟨areaIndex (0,2,4),true,(14769/62500)⟩⟩,
   .regular ⟨.polynomial 35,[375, 337, 5, 348, 24],⟨areaIndex (0,3,9),true,(73589/500000)⟩⟩, .regular ⟨.polynomial 33,[6, 337, 33, 340, 27],⟨areaIndex (0,3,7),true,(2573/20000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 338, 359, 341, 28],⟨areaIndex (1,3,7),true,(127351/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 339, 5, 342, 29],⟨areaIndex (2,3,7),true,(66377/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 341, 352, 344, 28],⟨areaIndex (3,5,9),true,(9349/40000)⟩⟩, .regular ⟨.polynomial 37,[39, 342, 351, 343, 29],⟨areaIndex (4,8,9),true,(108371/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 297, 346, 365, 35, 362, 295],⟨areaIndex (1,4,9),true,(9929/62500)⟩⟩, .regular ⟨.polynomial 24,[12, 351, 345, 297, 373, 9, 32],⟨areaIndex (0,3,8),true,(225203/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[383, 340, 40, 43, 298, 347, 297],⟨areaIndex (0,4,7),true,(3817/31250)⟩⟩, .regular ⟨.polynomial 39,[346, 10, 355, 345, 357, 341, 33],⟨areaIndex (5,7,9),true,(41801/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(41801/250000)⟩, ⟨areaIndex (0,4,7),true,(3817/31250)⟩, ⟨areaIndex (0,3,8),true,(225203/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(9929/62500)⟩, ⟨areaIndex (4,8,9),true,(108371/1000000)⟩, ⟨areaIndex (3,5,9),true,(9349/40000)⟩,
   ⟨areaIndex (2,3,7),true,(66377/500000)⟩, ⟨areaIndex (1,3,7),true,(127351/1000000)⟩, ⟨areaIndex (0,3,7),true,(2573/20000)⟩,
   ⟨areaIndex (0,3,9),true,(73589/500000)⟩, ⟨areaIndex (0,2,4),true,(14769/62500)⟩, ⟨areaIndex (2,5,7),true,(65899/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[8, 1, 349],⟨areaIndex (0,3,4),true,(171897/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 376, 346],⟨areaIndex (0,3,5),true,(411203/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 265, 351],⟨areaIndex (1,3,4),true,(326659/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 48, 352],⟨areaIndex (2,3,4),true,(81201/250000)⟩⟩,
   .regular ⟨.polynomial 30,[20],⟨areaIndex (2,5,9),false,(803979/1000000)⟩⟩, .regular ⟨.polynomial 12,[17],⟨areaIndex (3,4,5),false,(545751/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2],⟨areaIndex (2,4,5),false,(168799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[334, 348, 382, 383, 25, 270, 96],⟨areaIndex (1,7,8),true,(16523/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[335, 349, 383, 384, 393, 4, 20],⟨areaIndex (2,3,8),true,(268251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[336, 350, 384, 385, 31, 54, 20],⟨areaIndex (2,7,8),true,(143497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[337, 351, 385, 386, 19, 357, 15],⟨areaIndex (3,8,9),true,(173351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[45, 360, 56, 17, 28, 344],⟨areaIndex (0,2,7),false,(11678/15625)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(11678/15625)⟩, ⟨areaIndex (3,8,9),true,(173351/1000000)⟩, ⟨areaIndex (2,7,8),true,(143497/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(268251/1000000)⟩, ⟨areaIndex (1,7,8),true,(16523/125000)⟩, ⟨areaIndex (2,4,5),false,(168799/250000)⟩,
   ⟨areaIndex (3,4,5),false,(545751/1000000)⟩, ⟨areaIndex (2,5,9),false,(803979/1000000)⟩, ⟨areaIndex (2,3,4),true,(81201/250000)⟩,
   ⟨areaIndex (1,3,4),true,(326659/1000000)⟩, ⟨areaIndex (0,3,5),true,(411203/1000000)⟩, ⟨areaIndex (0,3,4),true,(171897/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[46, 361, 57, 18, 38, 14, 388],⟨areaIndex (0,7,8),true,(59403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[312, 358, 367, 4, 47, 7],⟨areaIndex (3,4,8),false,(528997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 355, 368, 58, 366, 353, 14],⟨areaIndex (7,8,9),true,(22133/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 357, 361, 364, 400, 25, 315],⟨areaIndex (0,2,7),true,(29929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[10, 358, 362, 365, 15, 14],⟨areaIndex (0,3,7),true,(128657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[11, 359, 363, 366, 346, 344],⟨areaIndex (0,5,7),false,(356197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[12, 360, 364, 367, 15, 385],⟨areaIndex (1,3,7),true,(15919/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[13, 361, 365, 368, 338, 336],⟨areaIndex (1,5,7),false,(802933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[14, 362, 366, 369, 386, 23, 321],⟨areaIndex (1,7,9),true,(58969/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[15, 363, 367, 370, 17, 33],⟨areaIndex (2,3,7),true,(33189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[16, 364, 368, 371, 56, 61],⟨areaIndex (2,4,7),false,(371529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[17, 365, 369, 372, 322, 16],⟨areaIndex (2,5,7),false,(590331/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(590331/1000000)⟩, ⟨areaIndex (2,4,7),false,(371529/1000000)⟩, ⟨areaIndex (2,3,7),true,(33189/250000)⟩,
   ⟨areaIndex (1,7,9),true,(58969/500000)⟩, ⟨areaIndex (1,5,7),false,(802933/1000000)⟩, ⟨areaIndex (1,3,7),true,(15919/125000)⟩,
   ⟨areaIndex (0,5,7),false,(356197/500000)⟩, ⟨areaIndex (0,3,7),true,(128657/1000000)⟩, ⟨areaIndex (0,2,7),true,(29929/125000)⟩,
   ⟨areaIndex (7,8,9),true,(22133/200000)⟩, ⟨areaIndex (3,4,8),false,(528997/1000000)⟩, ⟨areaIndex (0,7,8),true,(59403/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[18, 366, 370, 373, 18],⟨areaIndex (4,5,7),false,(359751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[19, 367, 371, 374, 327, 328],⟨areaIndex (5,7,9),false,(498699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[12, 366, 370, 375, 312, 50],⟨areaIndex (7,8,9),false,(422653/1000000)⟩⟩, .support 31 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [66, 22] ⟨areaIndex (4,5,9),true,(98011/500000)⟩,
   .regular ⟨.polynomial 32,[11, 29, 377],⟨areaIndex (0,3,4),true,(343801/1000000)⟩⟩, .regular ⟨.polynomial 40,[404, 16, 367],⟨areaIndex (0,5,7),true,(152403/500000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 17, 368],⟨areaIndex (0,5,8),false,(125147/250000)⟩⟩, .regular ⟨.polynomial 16,[12, 294, 380],⟨areaIndex (1,3,4),true,(16333/50000)⟩⟩,
   .regular ⟨.polynomial 17,[393, 24, 370],⟨areaIndex (1,5,7),true,(39773/125000)⟩⟩, .regular ⟨.polynomial 18,[11, 78, 382],⟨areaIndex (2,3,4),true,(162403/500000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 388, 379],⟨areaIndex (2,3,5),true,(454251/1000000)⟩⟩, .regular ⟨.polynomial 21,[389, 25, 373],⟨areaIndex (2,5,7),true,(329497/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(329497/1000000)⟩, ⟨areaIndex (2,3,5),true,(454251/1000000)⟩, ⟨areaIndex (2,3,4),true,(162403/500000)⟩,
   ⟨areaIndex (1,5,7),true,(39773/125000)⟩, ⟨areaIndex (1,3,4),true,(16333/50000)⟩, ⟨areaIndex (0,5,8),false,(125147/250000)⟩,
   ⟨areaIndex (0,5,7),true,(152403/500000)⟩, ⟨areaIndex (0,3,4),true,(343801/1000000)⟩, ⟨areaIndex (4,5,9),true,(98011/500000)⟩,
   ⟨areaIndex (7,8,9),false,(422653/1000000)⟩, ⟨areaIndex (5,7,9),false,(498699/1000000)⟩, ⟨areaIndex (4,5,7),false,(359751/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 21,[12, 390, 374],⟨areaIndex (2,7,8),false,(404331/1000000)⟩⟩, .regular ⟨.polynomial 22,[422, 76, 337, 3, 336],⟨areaIndex (0,2,4),true,(47261/200000)⟩⟩,
   .regular ⟨.polynomial 35,[423, 385, 9, 396, 72],⟨areaIndex (0,3,9),true,(147181/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 385, 37, 388, 33],⟨areaIndex (0,3,7),true,(64329/500000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 386, 5, 389, 34],⟨areaIndex (2,3,7),true,(132757/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 388, 399, 391, 75],⟨areaIndex (3,5,9),true,(116863/500000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 396, 390, 342, 418, 7, 35],⟨areaIndex (0,3,8),true,(28151/125000)⟩⟩, .regular ⟨.polynomial 41,[0, 396, 32, 343, 4, 397, 342],⟨areaIndex (0,8,9),true,(115113/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[429, 386, 42, 89, 344, 393, 343],⟨areaIndex (0,4,7),true,(61073/500000)⟩⟩, .regular ⟨.polynomial 28,[10, 384, 398, 394, 403, 387, 347],⟨areaIndex (2,4,7),true,(99051/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[431, 18, 44, 402, 346, 393, 345],⟨areaIndex (0,4,9),true,(223537/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 2, 396],⟨areaIndex (0,3,4),true,(85951/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(85951/250000)⟩, ⟨areaIndex (0,4,9),true,(223537/1000000)⟩, ⟨areaIndex (2,4,7),true,(99051/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(61073/500000)⟩, ⟨areaIndex (0,8,9),true,(115113/1000000)⟩, ⟨areaIndex (0,3,8),true,(28151/125000)⟩,
   ⟨areaIndex (3,5,9),true,(116863/500000)⟩, ⟨areaIndex (2,3,7),true,(132757/1000000)⟩, ⟨areaIndex (0,3,7),true,(64329/500000)⟩,
   ⟨areaIndex (0,3,9),true,(147181/1000000)⟩, ⟨areaIndex (0,2,4),true,(47261/200000)⟩, ⟨areaIndex (2,7,8),false,(404331/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 4,[5, 423, 393],⟨areaIndex (0,3,5),true,(51401/125000)⟩⟩, .regular ⟨.polynomial 6,[8, 3, 398],⟨areaIndex (2,3,4),true,(40601/125000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 4, 399],⟨areaIndex (2,3,7),false,(92241/200000)⟩⟩, .regular ⟨.polynomial 43,[3],⟨areaIndex (0,1,3),false,(164049/250000)⟩⟩,
   .regular ⟨.polynomial 44,[20],⟨areaIndex (0,1,4),false,(33667/50000)⟩⟩, .regular ⟨.polynomial 30,[25],⟨areaIndex (2,5,9),false,(401989/500000)⟩⟩,
   .regular ⟨.polynomial 8,[26],⟨areaIndex (3,4,9),false,(136823/200000)⟩⟩, .support 45 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [6, 357] ⟨areaIndex (0,5,9),true,(169573/1000000)⟩,
   .regular ⟨.polynomial 12,[21],⟨areaIndex (3,4,5),false,(545749/1000000)⟩⟩, .regular ⟨.polynomial 13,[7],⟨areaIndex (2,4,5),false,(84399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[388, 407, 13, 18, 6, 5],⟨areaIndex (0,1,7),false,(298551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[388, 404, 434, 16, 445, 425, 360],⟨areaIndex (1,8,9),true,(113593/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(113593/1000000)⟩, ⟨areaIndex (0,1,7),false,(298551/500000)⟩, ⟨areaIndex (2,4,5),false,(84399/125000)⟩,
   ⟨areaIndex (3,4,5),false,(545749/1000000)⟩, ⟨areaIndex (0,5,9),true,(169573/1000000)⟩, ⟨areaIndex (3,4,9),false,(136823/200000)⟩,
   ⟨areaIndex (2,5,9),false,(401989/500000)⟩, ⟨areaIndex (0,1,4),false,(33667/50000)⟩, ⟨areaIndex (0,1,3),false,(164049/250000)⟩,
   ⟨areaIndex (2,3,7),false,(92241/200000)⟩, ⟨areaIndex (2,3,4),true,(40601/125000)⟩, ⟨areaIndex (0,3,5),true,(51401/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[387, 401, 435, 436, 445, 10, 25],⟨areaIndex (2,3,8),true,(67063/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[388, 402, 436, 437, 45, 15, 25],⟨areaIndex (2,7,8),true,(71749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[389, 403, 437, 438, 23, 409, 20],⟨areaIndex (3,8,9),true,(173353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[45, 401, 50, 438, 399, 4],⟨areaIndex (0,1,8),false,(253077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[46, 402, 51, 439, 453, 44],⟨areaIndex (1,5,8),false,(138017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, true⟩,[99, 414, 19, 24, 450, 395],⟨areaIndex (0,3,7),false,(113309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[100, 415, 20, 25, 92, 23, 442],⟨areaIndex (0,7,8),true,(118807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,3, true⟩,[101, 416, 21, 26, 441, 387],⟨areaIndex (1,3,7),false,(618149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, false⟩,[102, 417, 22, 27, 33, 11],⟨areaIndex (3,5,7),false,(80159/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,8, false⟩,[103, 418, 23, 28, 8, 55],⟨areaIndex (3,7,8),false,(41911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[369, 415, 424, 9, 455, 370],⟨areaIndex (0,2,8),true,(4171/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[370, 416, 425, 10, 105, 14],⟨areaIndex (3,4,8),false,(132249/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(132249/250000)⟩, ⟨areaIndex (0,2,8),true,(4171/31250)⟩, ⟨areaIndex (3,7,8),false,(41911/125000)⟩,
   ⟨areaIndex (3,5,7),false,(80159/250000)⟩, ⟨areaIndex (1,3,7),false,(618149/1000000)⟩, ⟨areaIndex (0,7,8),true,(118807/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(113309/200000)⟩, ⟨areaIndex (1,5,8),false,(138017/250000)⟩, ⟨areaIndex (0,1,8),false,(253077/500000)⟩,
   ⟨areaIndex (3,8,9),true,(173353/1000000)⟩, ⟨areaIndex (2,7,8),true,(71749/500000)⟩, ⟨areaIndex (2,3,8),true,(67063/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[371, 417, 426, 11, 371],⟨areaIndex (3,5,8),false,(89937/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[372, 418, 427, 12, 15, 16],⟨areaIndex (4,5,8),false,(407287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[373, 419, 428, 13, 51, 423, 49],⟨areaIndex (4,7,8),false,(307229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[51, 413, 13, 429, 407, 63],⟨areaIndex (0,2,8),false,(649181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[52, 414, 14, 430, 38, 403, 31],⟨areaIndex (0,4,8),false,(59371/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[53, 415, 15, 431, 61, 59],⟨areaIndex (0,7,8),false,(90043/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[54, 416, 16, 432, 459, 403, 107],⟨areaIndex (0,8,9),false,(10981/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[55, 417, 17, 433, 401, 144],⟨areaIndex (1,2,8),false,(317147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[56, 418, 18, 434, 453, 397, 343],⟨areaIndex (1,4,8),false,(286207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[57, 419, 19, 435, 452, 61],⟨areaIndex (1,7,8),false,(8364/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[58, 420, 20, 436, 451, 397, 110],⟨areaIndex (1,8,9),false,(95877/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[59, 421, 21, 437, 25, 37],⟨areaIndex (2,4,8),false,(8937/20000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(8937/20000)⟩, ⟨areaIndex (1,8,9),false,(95877/125000)⟩, ⟨areaIndex (1,7,8),false,(8364/15625)⟩,
   ⟨areaIndex (1,4,8),false,(286207/500000)⟩, ⟨areaIndex (1,2,8),false,(317147/500000)⟩, ⟨areaIndex (0,8,9),false,(10981/15625)⟩,
   ⟨areaIndex (0,7,8),false,(90043/200000)⟩, ⟨areaIndex (0,4,8),false,(59371/125000)⟩, ⟨areaIndex (0,2,8),false,(649181/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(307229/1000000)⟩, ⟨areaIndex (4,5,8),false,(407287/1000000)⟩, ⟨areaIndex (3,5,8),false,(89937/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[60, 422, 22, 438, 60],⟨areaIndex (2,5,8),false,(353833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[61, 423, 23, 439, 31, 112],⟨areaIndex (2,8,9),false,(635129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[29, 428, 432, 435, 38, 37],⟨areaIndex (0,3,7),true,(6433/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[30, 429, 433, 436, 417, 465],⟨areaIndex (0,4,7),false,(511999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[31, 430, 434, 437, 49, 41, 32],⟨areaIndex (0,7,9),true,(20501/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[32, 431, 435, 438, 57, 456],⟨areaIndex (1,3,7),true,(127353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[33, 432, 436, 439, 410, 455],⟨areaIndex (1,4,7),false,(33873/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[34, 433, 437, 440, 125, 130],⟨areaIndex (2,4,7),false,(46441/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[35, 434, 438, 441, 391, 34],⟨areaIndex (2,5,7),false,(59033/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[36, 435, 439, 442, 36],⟨areaIndex (4,5,7),false,(359749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,4,9, true⟩,[37, 436, 440, 443, 39, 66],⟨areaIndex (4,7,9),false,(208777/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[23, 435, 439, 444, 23],⟨areaIndex (3,4,7),false,(85749/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(85749/250000)⟩, ⟨areaIndex (4,7,9),false,(208777/500000)⟩, ⟨areaIndex (4,5,7),false,(359749/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(59033/100000)⟩, ⟨areaIndex (2,4,7),false,(46441/125000)⟩, ⟨areaIndex (1,4,7),false,(33873/62500)⟩,
   ⟨areaIndex (1,3,7),true,(127353/1000000)⟩, ⟨areaIndex (0,7,9),true,(20501/125000)⟩, ⟨areaIndex (0,4,7),false,(511999/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(6433/50000)⟩, ⟨areaIndex (2,8,9),false,(635129/1000000)⟩, ⟨areaIndex (2,5,8),false,(353833/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[24, 436, 440, 445, 23, 22],⟨areaIndex (5,7,8),false,(327327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[42, 436, 440, 446, 42],⟨areaIndex (3,7,9),false,(99623/200000)⟩⟩,
   .support 14 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [386, 22] ⟨areaIndex (0,2,3),false,(412163/500000)⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(412163/500000)⟩, ⟨areaIndex (3,7,9),false,(99623/200000)⟩, ⟨areaIndex (5,7,8),false,(327327/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(164049/250000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(33667/50000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(1379/12500)⟩,
   ⟨areaIndex (0,1,7),false,(298551/500000)⟩, ⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (0,1,8),false,(253077/500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(412163/500000)⟩, ⟨areaIndex (0,2,4),true,(47261/200000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(29929/125000)⟩,
   ⟨areaIndex (0,2,7),false,(11678/15625)⟩, ⟨areaIndex (0,2,8),true,(4171/31250)⟩, ⟨areaIndex (0,2,8),false,(649181/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(85951/250000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(51401/125000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(6433/50000)⟩, ⟨areaIndex (0,3,7),false,(113309/200000)⟩, ⟨areaIndex (0,3,8),true,(28151/125000)⟩,
   ⟨areaIndex (0,3,8),false,(124683/200000)⟩, ⟨areaIndex (0,3,9),true,(147181/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(61073/500000)⟩,
   ⟨areaIndex (0,4,7),false,(511999/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(59371/125000)⟩,
   ⟨areaIndex (0,4,9),true,(223537/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(152403/500000)⟩,
   ⟨areaIndex (0,5,7),false,(356197/500000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(125147/250000)⟩,
   ⟨areaIndex (0,5,9),true,(169573/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(118807/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(90043/200000)⟩, ⟨areaIndex (0,7,9),true,(20501/125000)⟩, ⟨areaIndex (0,7,9),false,(727497/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(115113/1000000)⟩, ⟨areaIndex (0,8,9),false,(10981/15625)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(65301/100000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,8),false,(317147/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(16333/50000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(127353/1000000)⟩, ⟨areaIndex (1,3,7),false,(618149/1000000)⟩, ⟨areaIndex (1,3,8),true,(204499/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(45171/62500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(26577/250000)⟩,
   ⟨areaIndex (1,4,7),false,(33873/62500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(286207/500000)⟩,
   ⟨areaIndex (1,4,9),true,(9929/62500)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(39773/125000)⟩,
   ⟨areaIndex (1,5,7),false,(802933/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(138017/250000)⟩,
   ⟨areaIndex (1,5,9),true,(4337/25000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,7,8),true,(16523/125000)⟩,
   ⟨areaIndex (1,7,8),false,(8364/15625)⟩, ⟨areaIndex (1,7,9),true,(58969/500000)⟩, ⟨areaIndex (1,7,9),false,(144977/200000)⟩,
   ⟨areaIndex (1,8,9),true,(113593/1000000)⟩, ⟨areaIndex (1,8,9),false,(95877/125000)⟩, ⟨areaIndex (2,3,4),true,(40601/125000)⟩,
   ⟨areaIndex (2,3,4),false,(81657/125000)⟩, ⟨areaIndex (2,3,5),true,(454251/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(132757/1000000)⟩, ⟨areaIndex (2,3,7),false,(92241/200000)⟩, ⟨areaIndex (2,3,8),true,(67063/250000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,4,5),true,(43343/125000)⟩, ⟨areaIndex (2,4,5),false,(84399/125000)⟩, ⟨areaIndex (2,4,7),true,(99051/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(46441/125000)⟩, ⟨areaIndex (2,4,8),true,(20093/125000)⟩, ⟨areaIndex (2,4,8),false,(8937/20000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(81657/125000)⟩, ⟨areaIndex (2,5,7),true,(329497/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(59033/100000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(353833/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(401989/500000)⟩, ⟨areaIndex (2,7,8),true,(71749/500000)⟩,
   ⟨areaIndex (2,7,8),false,(404331/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(268079/500000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(635129/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(545749/1000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(85749/250000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(132249/250000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(136823/200000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(80159/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(89937/250000)⟩, ⟨areaIndex (3,5,9),true,(116863/500000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(41911/125000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(99623/200000)⟩, ⟨areaIndex (3,8,9),true,(173353/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(509821/1000000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(359749/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(407287/1000000)⟩, ⟨areaIndex (4,5,9),true,(98011/500000)⟩,
   ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(307229/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(208777/500000)⟩, ⟨areaIndex (4,8,9),true,(108371/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(32101/62500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(327327/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(41801/250000)⟩, ⟨areaIndex (5,7,9),false,(498699/1000000)⟩, ⟨areaIndex (7,8,9),true,(22133/200000)⟩,
   ⟨areaIndex (7,8,9),false,(422653/1000000)⟩]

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
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmmStage0
