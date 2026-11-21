module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmpStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) false, Bracket.fact (4,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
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
  exact ⟨box_seed hbox hs (3,4,5) true false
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .six 0 8 1 3 4 5

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 3 5 0 4 7 9

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 3 5 1 4 7 9

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 3 5 2 4 7 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 4 8 0 2 3 5

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (0,3,5,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (0,4,7,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (1,4,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (2,3,4,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[(0,3,5),(3,5,9)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,9)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms20 : SignedPoly := [((1),[(3,4,8),(2,3,4)]), ((-1181569/1000000),[(3,4,8)]), ((1181569/1000000),[(2,4,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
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
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation21 : Relation := .fan (1,4,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,5,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,7) 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 5 0 3 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 7 0 2 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 7 0 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 0 2 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 9 2 3 5 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,5,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 4 3 5 7 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 9 0 3 5 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 0 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 9 1 3 5 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .six 2 5 0 4 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (4,5,7,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[(0,2,3),(0,2,8)]), ((-1156/625),[(0,2,3)]), ((1156/625),[(2,3,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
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
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hbox hs,
   clause50_holds S hbox hs,
   clause51_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 35, 46, 38, 0],⟨areaIndex (2,3,7),true,(5557/50000)⟩⟩, .regular ⟨.polynomial 1,[57, 64, 40, 79, 56, 66, 5],⟨areaIndex (0,3,8),true,(25811/250000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 35, 29, 72, 66, 37, 2],⟨areaIndex (0,7,9),true,(20781/200000)⟩⟩, .regular ⟨.polynomial 3,[55, 36, 30, 58, 53, 38, 3],⟨areaIndex (1,7,9),true,(126519/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 37, 31, 50, 47, 39, 4],⟨areaIndex (2,7,9),true,(3937/31250)⟩⟩, .regular ⟨.polynomial 5,[81, 34, 51, 70, 79, 42, 21],⟨areaIndex (2,4,8),true,(48941/500000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 69, 40],⟨areaIndex (0,3,5),true,(72311/250000)⟩⟩, .regular ⟨.polynomial 7,[73, 4, 34],⟨areaIndex (0,4,9),true,(57981/200000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 4, 35],⟨areaIndex (1,4,9),true,(312519/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 53, 47],⟨areaIndex (2,3,4),true,(14857/50000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 51, 39],⟨areaIndex (2,4,5),true,(141941/500000)⟩⟩, .regular ⟨.polynomial 11,[55, 6, 38],⟨areaIndex (2,4,9),true,(19499/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(19499/62500)⟩, ⟨areaIndex (2,4,5),true,(141941/500000)⟩, ⟨areaIndex (2,3,4),true,(14857/50000)⟩,
   ⟨areaIndex (1,4,9),true,(312519/1000000)⟩, ⟨areaIndex (0,4,9),true,(57981/200000)⟩, ⟨areaIndex (0,3,5),true,(72311/250000)⟩,
   ⟨areaIndex (2,4,8),true,(48941/500000)⟩, ⟨areaIndex (2,7,9),true,(3937/31250)⟩, ⟨areaIndex (1,7,9),true,(126519/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(20781/200000)⟩, ⟨areaIndex (0,3,8),true,(25811/250000)⟩, ⟨areaIndex (2,3,7),true,(5557/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(358059/500000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(43001/62500)⟩⟩,
   .regular ⟨.polynomial 13,[50],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 14,[54],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩,
   .support 15 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [9, 0] ⟨areaIndex (0,5,9),true,(119277/1000000)⟩, .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [72, 1] ⟨areaIndex (1,5,9),true,(4337/25000)⟩,
   .regular ⟨.polynomial 17,[85],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 18,[58],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 19,[9],⟨areaIndex (2,3,4),false,(358059/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[38, 59, 87, 90, 2, 1, 7],⟨areaIndex (2,5,7),false,(303913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[36, 51, 85, 87, 101, 74, 71],⟨areaIndex (1,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[37, 52, 86, 88, 99, 13, 69],⟨areaIndex (2,3,8),true,(26051/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(26051/100000)⟩, ⟨areaIndex (1,7,8),true,(115293/1000000)⟩, ⟨areaIndex (2,5,7),false,(303913/500000)⟩,
   ⟨areaIndex (2,3,4),false,(358059/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(4337/25000)⟩, ⟨areaIndex (0,5,9),true,(119277/1000000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,4,5),false,(43001/62500)⟩, ⟨areaIndex (2,4,9),false,(358059/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[38, 53, 87, 89, 97, 68, 66],⟨areaIndex (2,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[39, 54, 88, 90, 97, 13, 65],⟨areaIndex (2,8,9),true,(119247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 60, 67, 2, 109, 108, 106],⟨areaIndex (0,1,8),true,(100501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[7, 61, 68, 3, 103, 8],⟨areaIndex (0,2,8),true,(32619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[8, 62, 69, 4, 104, 44],⟨areaIndex (0,3,8),false,(124683/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[9, 63, 70, 5, 91, 35],⟨areaIndex (1,3,8),false,(45171/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 64, 71, 6, 10],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 65, 72, 7, 10, 31],⟨areaIndex (3,4,8),false,(143883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[12, 66, 73, 8, 33, 16],⟨areaIndex (3,8,9),false,(509821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[20, 60, 28, 77, 12, 78],⟨areaIndex (2,3,7),false,(518041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[12, 59, 9, 75, 20, 78],⟨areaIndex (2,4,8),false,(28953/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[35, 65, 70, 73, 111, 110, 16],⟨areaIndex (0,2,7),true,(104483/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(104483/500000)⟩, ⟨areaIndex (2,4,8),false,(28953/62500)⟩, ⟨areaIndex (2,3,7),false,(518041/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(509821/1000000)⟩, ⟨areaIndex (3,4,8),false,(143883/250000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩,
   ⟨areaIndex (1,3,8),false,(45171/62500)⟩, ⟨areaIndex (0,3,8),false,(124683/200000)⟩, ⟨areaIndex (0,2,8),true,(32619/250000)⟩,
   ⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (2,8,9),true,(119247/1000000)⟩, ⟨areaIndex (2,7,8),true,(115293/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[36, 66, 71, 74, 104, 28, 19],⟨areaIndex (0,7,9),true,(128621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[37, 67, 72, 75, 91, 28, 19],⟨areaIndex (1,7,9),true,(70441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[38, 68, 73, 76, 28, 84],⟨areaIndex (2,3,7),true,(22807/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[39, 69, 74, 77, 19, 25],⟨areaIndex (2,5,7),false,(300329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[8, 68, 72, 78, 122, 121, 13],⟨areaIndex (0,1,7),true,(54763/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[9, 69, 73, 79, 86, 29, 15],⟨areaIndex (2,7,9),true,(66313/500000)⟩⟩,
   .support 20 ⟨areaIndex (3,4,8), areaIndex (2,3,4), areaIndex (2,4,8), (1181569/1000000)⟩ [79, 21] ⟨areaIndex (2,4,8),true,(21981/200000)⟩, .regular ⟨.polynomial 21,[95, 5, 70],⟨areaIndex (1,4,9),true,(163441/500000)⟩⟩,
   .regular ⟨.polynomial 22,[92, 21, 69],⟨areaIndex (1,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 89, 83],⟨areaIndex (2,3,4),true,(60007/200000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 87, 80],⟨areaIndex (2,3,5),true,(44651/100000)⟩⟩, .regular ⟨.polynomial 25,[4, 88, 76],⟨areaIndex (2,4,5),true,(59181/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(59181/200000)⟩, ⟨areaIndex (2,3,5),true,(44651/100000)⟩, ⟨areaIndex (2,3,4),true,(60007/200000)⟩,
   ⟨areaIndex (1,5,7),true,(301293/1000000)⟩, ⟨areaIndex (1,4,9),true,(163441/500000)⟩, ⟨areaIndex (2,4,8),true,(21981/200000)⟩,
   ⟨areaIndex (2,7,9),true,(66313/500000)⟩, ⟨areaIndex (0,1,7),true,(54763/500000)⟩, ⟨areaIndex (2,5,7),false,(300329/500000)⟩,
   ⟨areaIndex (2,3,7),true,(22807/200000)⟩, ⟨areaIndex (1,7,9),true,(70441/500000)⟩, ⟨areaIndex (0,7,9),true,(128621/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[92, 6, 75],⟨areaIndex (2,4,9),true,(159313/500000)⟩⟩, .regular ⟨.polynomial 27,[90, 24, 74],⟨areaIndex (2,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[126, 2, 31, 4, 30],⟨areaIndex (0,2,4),true,(210501/1000000)⟩⟩, .regular ⟨.polynomial 29,[32, 2, 123, 3, 71],⟨areaIndex (2,5,9),true,(66027/500000)⟩⟩,
   .regular ⟨.polynomial 0,[6, 87, 5, 90, 52],⟨areaIndex (2,3,7),true,(23831/200000)⟩⟩, .regular ⟨.polynomial 30,[6, 84, 98, 88, 19],⟨areaIndex (3,5,9),true,(48427/500000)⟩⟩,
   .regular ⟨.polynomial 31,[35, 93, 121, 7, 40],⟨areaIndex (0,3,5),true,(73551/250000)⟩⟩, .regular ⟨.polynomial 32,[126, 96, 92, 36, 120, 8, 41],⟨areaIndex (0,3,8),true,(105603/500000)⟩⟩,
   .regular ⟨.polynomial 4,[100, 2, 83, 9, 7, 91, 56],⟨areaIndex (2,7,9),true,(137581/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 92, 124, 4, 38, 95, 43],⟨areaIndex (0,3,7),true,(22897/200000)⟩⟩,
   .regular ⟨.polynomial 34,[134, 88, 3, 102, 39, 96, 38],⟨areaIndex (0,4,7),true,(25901/250000)⟩⟩, .regular ⟨.polynomial 5,[135, 88, 12, 124, 40, 96, 75],⟨areaIndex (2,4,8),true,(79963/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(79963/500000)⟩, ⟨areaIndex (0,4,7),true,(25901/250000)⟩, ⟨areaIndex (0,3,7),true,(22897/200000)⟩,
   ⟨areaIndex (2,7,9),true,(137581/1000000)⟩, ⟨areaIndex (0,3,8),true,(105603/500000)⟩, ⟨areaIndex (0,3,5),true,(73551/250000)⟩,
   ⟨areaIndex (3,5,9),true,(48427/500000)⟩, ⟨areaIndex (2,3,7),true,(23831/200000)⟩, ⟨areaIndex (2,5,9),true,(66027/500000)⟩,
   ⟨areaIndex (0,2,4),true,(210501/1000000)⟩, ⟨areaIndex (2,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,4,9),true,(159313/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[41, 86, 8, 125, 132, 89, 25],⟨areaIndex (0,5,9),true,(106607/500000)⟩⟩, .regular ⟨.polynomial 36,[14, 88, 96, 12, 11, 97, 46],⟨areaIndex (2,3,7),true,(62999/500000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 3, 100],⟨areaIndex (0,3,4),true,(311089/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 126, 97],⟨areaIndex (0,3,5),true,(198603/500000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 27, 91],⟨areaIndex (0,4,9),true,(13009/40000)⟩⟩, .regular ⟨.polynomial 9,[3, 109, 103],⟨areaIndex (2,3,4),true,(155999/500000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 107, 95],⟨areaIndex (2,4,5),true,(172963/500000)⟩⟩, .regular ⟨.polynomial 11,[111, 10, 94],⟨areaIndex (2,4,9),true,(323581/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(327037/500000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(676419/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23],⟨areaIndex (3,4,5),false,(55349/100000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(327037/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(327037/500000)⟩, ⟨areaIndex (3,4,5),false,(55349/100000)⟩, ⟨areaIndex (2,4,5),false,(676419/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(327037/500000)⟩, ⟨areaIndex (2,4,9),true,(323581/1000000)⟩, ⟨areaIndex (2,4,5),true,(172963/500000)⟩,
   ⟨areaIndex (2,3,4),true,(155999/500000)⟩, ⟨areaIndex (0,4,9),true,(13009/40000)⟩, ⟨areaIndex (0,3,5),true,(198603/500000)⟩,
   ⟨areaIndex (0,3,4),true,(311089/1000000)⟩, ⟨areaIndex (2,3,7),true,(62999/500000)⟩, ⟨areaIndex (0,5,9),true,(106607/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[86, 101, 135, 137, 31, 124, 27],⟨areaIndex (1,7,8),true,(59973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[87, 102, 136, 138, 149, 7, 26],⟨areaIndex (2,3,8),true,(66447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[88, 103, 137, 139, 38, 118, 24],⟨areaIndex (2,7,8),true,(26373/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[89, 104, 138, 140, 147, 7, 23],⟨areaIndex (2,8,9),true,(62659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 114, 120, 14, 48, 20, 141],⟨areaIndex (0,7,8),true,(23027/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[57, 111, 118, 3, 153, 58],⟨areaIndex (0,2,8),true,(66259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[58, 112, 119, 4, 6, 7],⟨areaIndex (3,4,8),false,(133157/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[10, 106, 22, 123, 7, 124],⟨areaIndex (2,3,7),false,(454851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[40, 105, 5, 121, 10, 124],⟨areaIndex (2,4,8),false,(5657/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[10, 111, 116, 119, 157, 30, 62],⟨areaIndex (0,2,7),true,(225289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[11, 112, 117, 120, 19, 18],⟨areaIndex (0,3,7),true,(119011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[12, 113, 118, 121, 151, 18, 22],⟨areaIndex (0,7,9),true,(76109/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(76109/500000)⟩, ⟨areaIndex (0,3,7),true,(119011/1000000)⟩, ⟨areaIndex (0,2,7),true,(225289/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(5657/12500)⟩, ⟨areaIndex (2,3,7),false,(454851/1000000)⟩, ⟨areaIndex (3,4,8),false,(133157/250000)⟩,
   ⟨areaIndex (0,2,8),true,(66259/500000)⟩, ⟨areaIndex (0,7,8),true,(23027/200000)⟩, ⟨areaIndex (2,8,9),true,(62659/500000)⟩,
   ⟨areaIndex (2,7,8),true,(26373/200000)⟩, ⟨areaIndex (2,3,8),true,(66447/250000)⟩, ⟨areaIndex (1,7,8),true,(59973/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[13, 114, 119, 122, 138, 40, 66],⟨areaIndex (1,7,9),true,(7291/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[14, 115, 120, 123, 19, 38],⟨areaIndex (2,3,7),true,(15931/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[15, 116, 121, 124, 66, 16],⟨areaIndex (2,5,7),false,(148091/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[8, 115, 119, 125, 169, 168, 60],⟨areaIndex (0,1,7),true,(110253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[9, 116, 120, 126, 133, 20, 12],⟨areaIndex (2,7,9),true,(138903/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 30, 127],⟨areaIndex (0,3,4),true,(63123/200000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 6, 117],⟨areaIndex (0,4,9),true,(174411/500000)⟩⟩, .regular ⟨.polynomial 40,[154, 14, 116],⟨areaIndex (0,5,7),true,(60227/200000)⟩⟩,
   .regular ⟨.polynomial 21,[144, 7, 119],⟨areaIndex (1,4,9),true,(16591/50000)⟩⟩, .regular ⟨.polynomial 22,[141, 20, 118],⟨areaIndex (1,5,7),true,(152973/500000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 138, 132],⟨areaIndex (2,3,4),true,(39181/125000)⟩⟩, .regular ⟨.polynomial 24,[21, 136, 129],⟨areaIndex (2,3,5),true,(112947/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(112947/250000)⟩, ⟨areaIndex (2,3,4),true,(39181/125000)⟩, ⟨areaIndex (1,5,7),true,(152973/500000)⟩,
   ⟨areaIndex (1,4,9),true,(16591/50000)⟩, ⟨areaIndex (0,5,7),true,(60227/200000)⟩, ⟨areaIndex (0,4,9),true,(174411/500000)⟩,
   ⟨areaIndex (0,3,4),true,(63123/200000)⟩, ⟨areaIndex (2,7,9),true,(138903/1000000)⟩, ⟨areaIndex (0,1,7),true,(110253/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(148091/250000)⟩, ⟨areaIndex (2,3,7),true,(15931/125000)⟩, ⟨areaIndex (1,7,9),true,(7291/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[140, 7, 123],⟨areaIndex (2,4,9),true,(324903/1000000)⟩⟩, .regular ⟨.polynomial 27,[138, 22, 122],⟨areaIndex (2,5,7),true,(63573/200000)⟩⟩,
   .regular ⟨.polynomial 28,[174, 31, 79, 3, 78],⟨areaIndex (0,2,4),true,(231649/1000000)⟩⟩, .regular ⟨.polynomial 29,[80, 2, 171, 32, 119],⟨areaIndex (2,5,9),true,(139317/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 131, 145, 135, 20],⟨areaIndex (3,5,9),true,(27847/250000)⟩⟩, .regular ⟨.polynomial 41,[136, 4, 132, 34, 0, 145, 29],⟨areaIndex (5,7,9),true,(5561/50000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 143, 139, 83, 167, 6, 32],⟨areaIndex (0,3,8),true,(220587/1000000)⟩⟩, .regular ⟨.polynomial 4,[147, 2, 130, 7, 6, 138, 32],⟨areaIndex (2,7,9),true,(149219/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[180, 134, 40, 148, 85, 142, 84],⟨areaIndex (0,4,7),true,(11689/100000)⟩⟩, .regular ⟨.polynomial 5,[181, 134, 9, 170, 86, 142, 121],⟨areaIndex (2,4,8),true,(40121/250000)⟩⟩,
   .regular ⟨.polynomial 35,[87, 132, 6, 171, 178, 135, 25],⟨areaIndex (0,5,9),true,(109871/500000)⟩⟩, .regular ⟨.polynomial 42,[43, 134, 142, 16, 15, 143, 92],⟨areaIndex (0,3,7),true,(123721/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(123721/1000000)⟩, ⟨areaIndex (0,5,9),true,(109871/500000)⟩, ⟨areaIndex (2,4,8),true,(40121/250000)⟩,
   ⟨areaIndex (0,4,7),true,(11689/100000)⟩, ⟨areaIndex (2,7,9),true,(149219/1000000)⟩, ⟨areaIndex (0,3,8),true,(220587/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(5561/50000)⟩, ⟨areaIndex (3,5,9),true,(27847/250000)⟩, ⟨areaIndex (2,5,9),true,(139317/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(231649/1000000)⟩, ⟨areaIndex (2,5,7),true,(63573/200000)⟩, ⟨areaIndex (2,4,9),true,(324903/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[12, 135, 143, 11, 10, 144, 93],⟨areaIndex (2,3,7),true,(129321/1000000)⟩⟩, .regular ⟨.polynomial 43,[185, 7, 45, 5, 90, 140, 89],⟨areaIndex (0,7,9),true,(6147/40000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 5, 148],⟨areaIndex (0,3,4),true,(333611/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 174, 145],⟨areaIndex (0,3,5),true,(406587/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 2, 139],⟨areaIndex (0,4,9),true,(72713/200000)⟩⟩, .regular ⟨.polynomial 9,[4, 157, 151],⟨areaIndex (2,3,4),true,(315321/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 155, 143],⟨areaIndex (2,4,5),true,(86621/250000)⟩⟩, .regular ⟨.polynomial 11,[159, 11, 142],⟨areaIndex (2,4,9),true,(335219/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(163379/250000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(664781/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[22],⟨areaIndex (3,4,5),false,(137053/250000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(163379/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(163379/250000)⟩, ⟨areaIndex (3,4,5),false,(137053/250000)⟩, ⟨areaIndex (2,4,5),false,(664781/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(163379/250000)⟩, ⟨areaIndex (2,4,9),true,(335219/1000000)⟩, ⟨areaIndex (2,4,5),true,(86621/250000)⟩,
   ⟨areaIndex (2,3,4),true,(315321/1000000)⟩, ⟨areaIndex (0,4,9),true,(72713/200000)⟩, ⟨areaIndex (0,3,5),true,(406587/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(333611/1000000)⟩, ⟨areaIndex (0,7,9),true,(6147/40000)⟩, ⟨areaIndex (2,3,7),true,(129321/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[134, 149, 183, 185, 32, 172, 26],⟨areaIndex (1,7,8),true,(120591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[135, 150, 184, 186, 197, 7, 25],⟨areaIndex (2,3,8),true,(266819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[136, 151, 185, 187, 40, 166, 24],⟨areaIndex (2,7,8),true,(2122/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 161, 167, 14, 45, 20, 188],⟨areaIndex (0,7,8),true,(5839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[104, 158, 165, 2, 200, 105],⟨areaIndex (0,2,8),true,(132917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[105, 159, 166, 3, 5, 6],⟨areaIndex (3,4,8),false,(530251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[9, 153, 22, 170, 6, 171],⟨areaIndex (2,3,7),false,(227141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[40, 152, 4, 168, 9, 171],⟨areaIndex (2,4,8),false,(220721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 158, 163, 166, 204, 29, 109],⟨areaIndex (0,2,7),true,(1193/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[10, 159, 164, 167, 18, 17],⟨areaIndex (0,3,7),true,(1962/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[11, 160, 165, 168, 198, 17, 23],⟨areaIndex (0,7,9),true,(401/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[12, 161, 166, 169, 185, 38, 113],⟨areaIndex (1,7,9),true,(73583/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(73583/500000)⟩, ⟨areaIndex (0,7,9),true,(401/2500)⟩, ⟨areaIndex (0,3,7),true,(1962/15625)⟩,
   ⟨areaIndex (0,2,7),true,(1193/5000)⟩, ⟨areaIndex (2,4,8),false,(220721/500000)⟩, ⟨areaIndex (2,3,7),false,(227141/500000)⟩,
   ⟨areaIndex (3,4,8),false,(530251/1000000)⟩, ⟨areaIndex (0,2,8),true,(132917/1000000)⟩, ⟨areaIndex (0,7,8),true,(5839/50000)⟩,
   ⟨areaIndex (2,7,8),true,(2122/15625)⟩, ⟨areaIndex (2,3,8),true,(266819/1000000)⟩, ⟨areaIndex (1,7,8),true,(120591/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[13, 162, 167, 170, 18, 36],⟨areaIndex (2,3,7),true,(65067/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[14, 163, 168, 171, 113, 15],⟨areaIndex (2,5,7),false,(589151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[8, 162, 166, 172, 216, 215, 107],⟨areaIndex (0,1,7),true,(13787/125000)⟩⟩, .regular ⟨.polynomial 38,[5, 30, 173],⟨areaIndex (0,3,4),true,(167729/500000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 5, 163],⟨areaIndex (0,4,9),true,(37029/100000)⟩⟩, .regular ⟨.polynomial 40,[200, 13, 162],⟨areaIndex (0,5,7),true,(15139/50000)⟩⟩,
   .regular ⟨.polynomial 21,[190, 6, 165],⟨areaIndex (1,4,9),true,(166583/500000)⟩⟩, .regular ⟨.polynomial 22,[187, 18, 164],⟨areaIndex (1,5,7),true,(306591/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 184, 178],⟨areaIndex (2,3,4),true,(158067/500000)⟩⟩, .regular ⟨.polynomial 24,[19, 182, 175],⟨areaIndex (2,3,5),true,(452819/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[183, 19, 167],⟨areaIndex (2,5,7),true,(20113/62500)⟩⟩, .regular ⟨.polynomial 28,[219, 28, 124, 2, 123],⟨areaIndex (0,2,4),true,(232867/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(232867/1000000)⟩, ⟨areaIndex (2,5,7),true,(20113/62500)⟩, ⟨areaIndex (2,3,5),true,(452819/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(158067/500000)⟩, ⟨areaIndex (1,5,7),true,(306591/1000000)⟩, ⟨areaIndex (1,4,9),true,(166583/500000)⟩,
   ⟨areaIndex (0,5,7),true,(15139/50000)⟩, ⟨areaIndex (0,4,9),true,(37029/100000)⟩, ⟨areaIndex (0,3,4),true,(167729/500000)⟩,
   ⟨areaIndex (0,1,7),true,(13787/125000)⟩, ⟨areaIndex (2,5,7),false,(589151/1000000)⟩, ⟨areaIndex (2,3,7),true,(65067/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[125, 28, 216, 29, 164],⟨areaIndex (2,5,9),true,(142641/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 176, 190, 180, 18],⟨areaIndex (3,5,9),true,(111739/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 187, 183, 127, 211, 4, 28],⟨areaIndex (0,3,8),true,(227369/1000000)⟩⟩, .regular ⟨.polynomial 4,[191, 1, 174, 5, 31, 182, 28],⟨areaIndex (2,7,9),true,(477/3125)⟩⟩,
   .regular ⟨.polynomial 34,[224, 178, 36, 192, 129, 186, 128],⟨areaIndex (0,4,7),true,(1181/10000)⟩⟩, .regular ⟨.polynomial 5,[225, 178, 7, 214, 130, 186, 165],⟨areaIndex (2,4,8),true,(160593/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[131, 176, 5, 215, 222, 179, 22],⟨areaIndex (0,5,9),true,(28247/125000)⟩⟩, .regular ⟨.polynomial 42,[39, 178, 186, 14, 13, 187, 136],⟨areaIndex (0,3,7),true,(127561/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 179, 187, 36, 9, 188, 137],⟨areaIndex (2,3,7),true,(131127/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 4, 191],⟨areaIndex (0,3,4),true,(338661/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 217, 188],⟨areaIndex (0,3,5),true,(413369/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 24, 182],⟨areaIndex (0,4,9),true,(743/2000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(743/2000)⟩, ⟨areaIndex (0,3,5),true,(413369/1000000)⟩, ⟨areaIndex (0,3,4),true,(338661/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(131127/1000000)⟩, ⟨areaIndex (0,3,7),true,(127561/1000000)⟩, ⟨areaIndex (0,5,9),true,(28247/125000)⟩,
   ⟨areaIndex (2,4,8),true,(160593/1000000)⟩, ⟨areaIndex (0,4,7),true,(1181/10000)⟩, ⟨areaIndex (2,7,9),true,(477/3125)⟩,
   ⟨areaIndex (0,3,8),true,(227369/1000000)⟩, ⟨areaIndex (3,5,9),true,(111739/1000000)⟩, ⟨areaIndex (2,5,9),true,(142641/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[3, 200, 194],⟨areaIndex (2,3,4),true,(317127/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 198, 186],⟨areaIndex (2,4,5),true,(346593/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[202, 10, 185],⟨areaIndex (2,4,9),true,(4233/12500)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(653407/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(8267/12500)⟩⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (3,4,5),false,(547181/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(653407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[177, 192, 226, 228, 28, 215, 23],⟨areaIndex (1,7,8),true,(120673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[178, 193, 227, 229, 240, 7, 22],⟨areaIndex (2,3,8),true,(267159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[179, 194, 228, 230, 36, 209, 22],⟨areaIndex (2,7,8),true,(34469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 204, 210, 13, 41, 19, 231],⟨areaIndex (0,7,8),true,(58903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[147, 201, 208, 2, 243, 148],⟨areaIndex (0,2,8),true,(133049/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(133049/1000000)⟩, ⟨areaIndex (0,7,8),true,(58903/500000)⟩, ⟨areaIndex (2,7,8),true,(34469/250000)⟩,
   ⟨areaIndex (2,3,8),true,(267159/1000000)⟩, ⟨areaIndex (1,7,8),true,(120673/1000000)⟩, ⟨areaIndex (2,3,4),false,(653407/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(547181/1000000)⟩, ⟨areaIndex (2,4,5),false,(8267/12500)⟩, ⟨areaIndex (2,4,9),false,(653407/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(4233/12500)⟩, ⟨areaIndex (2,4,5),true,(346593/1000000)⟩, ⟨areaIndex (2,3,4),true,(317127/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[148, 202, 209, 3, 5, 6],⟨areaIndex (3,4,8),false,(105953/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[9, 196, 21, 213, 6, 214],⟨areaIndex (2,3,7),false,(454171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[36, 195, 4, 211, 9, 214],⟨areaIndex (2,4,8),false,(437883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 201, 206, 209, 247, 27, 152],⟨areaIndex (0,2,7),true,(238823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[10, 202, 207, 210, 18, 17],⟨areaIndex (0,3,7),true,(15977/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[11, 203, 208, 211, 241, 17, 22],⟨areaIndex (0,7,9),true,(32587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[12, 204, 209, 212, 228, 35, 156],⟨areaIndex (1,7,9),true,(147497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[13, 205, 210, 213, 155, 14],⟨areaIndex (2,5,7),false,(588321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[7, 204, 208, 214, 258, 257, 149],⟨areaIndex (0,1,7),true,(22061/200000)⟩⟩, .regular ⟨.polynomial 38,[4, 28, 215],⟨areaIndex (0,3,4),true,(84729/250000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 4, 205],⟨areaIndex (0,4,9),true,(74807/200000)⟩⟩, .regular ⟨.polynomial 40,[242, 12, 204],⟨areaIndex (0,5,7),true,(151903/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(151903/500000)⟩, ⟨areaIndex (0,4,9),true,(74807/200000)⟩, ⟨areaIndex (0,3,4),true,(84729/250000)⟩,
   ⟨areaIndex (0,1,7),true,(22061/200000)⟩, ⟨areaIndex (2,5,7),false,(588321/1000000)⟩, ⟨areaIndex (1,7,9),true,(147497/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(32587/200000)⟩, ⟨areaIndex (0,3,7),true,(15977/125000)⟩, ⟨areaIndex (0,2,7),true,(238823/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(437883/1000000)⟩, ⟨areaIndex (2,3,7),false,(454171/1000000)⟩, ⟨areaIndex (3,4,8),false,(105953/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[232, 5, 207],⟨areaIndex (1,4,9),true,(333497/1000000)⟩⟩, .regular ⟨.polynomial 22,[229, 17, 206],⟨areaIndex (1,5,7),true,(306673/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 223, 216],⟨areaIndex (2,3,5),true,(453159/1000000)⟩⟩, .regular ⟨.polynomial 27,[224, 17, 208],⟨areaIndex (2,5,7),true,(80969/250000)⟩⟩,
   .regular ⟨.polynomial 28,[260, 26, 165, 27, 164],⟨areaIndex (0,2,4),true,(116643/500000)⟩⟩, .regular ⟨.polynomial 29,[166, 26, 257, 27, 205],⟨areaIndex (2,5,9),true,(28747/200000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 217, 231, 221, 16],⟨areaIndex (3,5,9),true,(27959/250000)⟩⟩, .regular ⟨.polynomial 32,[9, 228, 224, 168, 252, 4, 26],⟨areaIndex (0,3,8),true,(229079/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[232, 1, 215, 5, 29, 223, 26],⟨areaIndex (2,7,9),true,(153583/1000000)⟩⟩, .regular ⟨.polynomial 34,[265, 219, 34, 233, 170, 227, 169],⟨areaIndex (0,4,7),true,(4759/40000)⟩⟩,
   .regular ⟨.polynomial 5,[266, 219, 7, 255, 171, 227, 206],⟨areaIndex (2,4,8),true,(160629/1000000)⟩⟩, .regular ⟨.polynomial 35,[172, 217, 5, 256, 263, 220, 20],⟨areaIndex (0,5,9),true,(45609/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(45609/200000)⟩, ⟨areaIndex (2,4,8),true,(160629/1000000)⟩, ⟨areaIndex (0,4,7),true,(4759/40000)⟩,
   ⟨areaIndex (2,7,9),true,(153583/1000000)⟩, ⟨areaIndex (0,3,8),true,(229079/1000000)⟩, ⟨areaIndex (3,5,9),true,(27959/250000)⟩,
   ⟨areaIndex (2,5,9),true,(28747/200000)⟩, ⟨areaIndex (0,2,4),true,(116643/500000)⟩, ⟨areaIndex (2,5,7),true,(80969/250000)⟩,
   ⟨areaIndex (2,3,5),true,(453159/1000000)⟩, ⟨areaIndex (1,5,7),true,(306673/1000000)⟩, ⟨areaIndex (1,4,9),true,(333497/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[37, 219, 227, 13, 12, 228, 177],⟨areaIndex (0,3,7),true,(64463/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 220, 228, 34, 9, 229, 178],⟨areaIndex (2,3,7),true,(16477/125000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 4, 232],⟨areaIndex (0,3,4),true,(340901/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 258, 229],⟨areaIndex (0,3,5),true,(415079/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 22, 223],⟨areaIndex (0,4,9),true,(37491/100000)⟩⟩, .regular ⟨.polynomial 9,[3, 241, 235],⟨areaIndex (2,3,4),true,(39727/125000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 239, 227],⟨areaIndex (2,4,5),true,(346629/1000000)⟩⟩, .regular ⟨.polynomial 11,[243, 10, 226],⟨areaIndex (2,4,9),true,(339583/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(653371/1000000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(660417/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[19],⟨areaIndex (3,4,5),false,(546841/1000000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(653371/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(653371/1000000)⟩, ⟨areaIndex (3,4,5),false,(546841/1000000)⟩, ⟨areaIndex (2,4,5),false,(660417/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(653371/1000000)⟩, ⟨areaIndex (2,4,9),true,(339583/1000000)⟩, ⟨areaIndex (2,4,5),true,(346629/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(39727/125000)⟩, ⟨areaIndex (0,4,9),true,(37491/100000)⟩, ⟨areaIndex (0,3,5),true,(415079/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(340901/1000000)⟩, ⟨areaIndex (2,3,7),true,(16477/125000)⟩, ⟨areaIndex (0,3,7),true,(64463/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[218, 233, 267, 269, 27, 256, 22],⟨areaIndex (1,7,8),true,(30171/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[219, 234, 268, 270, 281, 7, 22],⟨areaIndex (2,3,8),true,(267283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[220, 235, 269, 271, 34, 250, 22],⟨areaIndex (2,7,8),true,(2763/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[3, 245, 251, 13, 39, 19, 272],⟨areaIndex (0,7,8),true,(118069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[188, 242, 249, 2, 284, 189],⟨areaIndex (0,2,8),true,(133097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[189, 243, 250, 3, 5, 6],⟨areaIndex (3,4,8),false,(529603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[9, 237, 21, 254, 6, 255],⟨areaIndex (2,3,7),false,(227067/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[35, 236, 4, 252, 9, 255],⟨areaIndex (2,4,8),false,(436923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 242, 247, 250, 288, 27, 193],⟨areaIndex (0,2,7),true,(2389/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[10, 243, 248, 251, 281, 16, 21],⟨areaIndex (0,7,9),true,(16391/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[11, 244, 249, 252, 268, 33, 196],⟨areaIndex (1,7,9),true,(147587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 245, 250, 253, 195, 13],⟨areaIndex (2,5,7),false,(294039/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(294039/500000)⟩, ⟨areaIndex (1,7,9),true,(147587/1000000)⟩, ⟨areaIndex (0,7,9),true,(16391/100000)⟩,
   ⟨areaIndex (0,2,7),true,(2389/10000)⟩, ⟨areaIndex (2,4,8),false,(436923/1000000)⟩, ⟨areaIndex (2,3,7),false,(227067/500000)⟩,
   ⟨areaIndex (3,4,8),false,(529603/1000000)⟩, ⟨areaIndex (0,2,8),true,(133097/1000000)⟩, ⟨areaIndex (0,7,8),true,(118069/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(2763/20000)⟩, ⟨areaIndex (2,3,8),true,(267283/1000000)⟩, ⟨areaIndex (1,7,8),true,(30171/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 244, 248, 254, 298, 297, 189],⟨areaIndex (0,1,7),true,(27577/250000)⟩⟩, .regular ⟨.polynomial 39,[27, 3, 244],⟨areaIndex (0,4,9),true,(75177/200000)⟩⟩,
   .regular ⟨.polynomial 40,[281, 10, 243],⟨areaIndex (0,5,7),true,(304069/1000000)⟩⟩, .regular ⟨.polynomial 21,[271, 4, 246],⟨areaIndex (1,4,9),true,(333587/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[268, 15, 245],⟨areaIndex (1,5,7),true,(76671/250000)⟩⟩, .regular ⟨.polynomial 24,[15, 262, 255],⟨areaIndex (2,3,5),true,(453283/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[263, 15, 247],⟨areaIndex (2,5,7),true,(6483/20000)⟩⟩, .regular ⟨.polynomial 28,[299, 24, 204, 25, 203],⟨areaIndex (0,2,4),true,(58391/250000)⟩⟩,
   .regular ⟨.polynomial 29,[205, 24, 296, 25, 244],⟨areaIndex (2,5,9),true,(144037/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 256, 270, 260, 14],⟨areaIndex (3,5,9),true,(11187/100000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 267, 263, 207, 291, 4, 24],⟨areaIndex (0,3,8),true,(229703/1000000)⟩⟩, .regular ⟨.polynomial 4,[271, 1, 254, 5, 27, 262, 24],⟨areaIndex (2,7,9),true,(76933/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(76933/500000)⟩, ⟨areaIndex (0,3,8),true,(229703/1000000)⟩, ⟨areaIndex (3,5,9),true,(11187/100000)⟩,
   ⟨areaIndex (2,5,9),true,(144037/1000000)⟩, ⟨areaIndex (0,2,4),true,(58391/250000)⟩, ⟨areaIndex (2,5,7),true,(6483/20000)⟩,
   ⟨areaIndex (2,3,5),true,(453283/1000000)⟩, ⟨areaIndex (1,5,7),true,(76671/250000)⟩, ⟨areaIndex (1,4,9),true,(333587/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(304069/1000000)⟩, ⟨areaIndex (0,4,9),true,(75177/200000)⟩, ⟨areaIndex (0,1,7),true,(27577/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[304, 258, 32, 272, 209, 266, 208],⟨areaIndex (0,4,7),true,(29799/250000)⟩⟩, .regular ⟨.polynomial 5,[305, 258, 7, 294, 210, 266, 245],⟨areaIndex (2,4,8),true,(80321/500000)⟩⟩,
   .regular ⟨.polynomial 35,[211, 256, 5, 295, 302, 259, 18],⟨areaIndex (0,5,9),true,(228611/1000000)⟩⟩, .regular ⟨.polynomial 42,[35, 258, 266, 13, 12, 267, 216],⟨areaIndex (0,3,7),true,(129377/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[287, 259, 267, 12, 11, 268, 217],⟨areaIndex (1,3,7),true,(125351/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 260, 268, 33, 10, 269, 218],⟨areaIndex (2,3,7),true,(5279/40000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 5, 272],⟨areaIndex (0,3,4),true,(341573/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 298, 269],⟨areaIndex (0,3,5),true,(415703/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 22, 263],⟨areaIndex (0,4,9),true,(188053/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 289, 275],⟨areaIndex (1,3,4),true,(311351/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 282, 276],⟨areaIndex (2,3,4),true,(12719/40000)⟩⟩, .regular ⟨.polynomial 10,[9, 280, 268],⟨areaIndex (2,4,5),true,(173321/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(173321/500000)⟩, ⟨areaIndex (2,3,4),true,(12719/40000)⟩, ⟨areaIndex (1,3,4),true,(311351/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(188053/500000)⟩, ⟨areaIndex (0,3,5),true,(415703/1000000)⟩, ⟨areaIndex (0,3,4),true,(341573/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(5279/40000)⟩, ⟨areaIndex (1,3,7),true,(125351/1000000)⟩, ⟨areaIndex (0,3,7),true,(129377/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(228611/1000000)⟩, ⟨areaIndex (2,4,8),true,(80321/500000)⟩, ⟨areaIndex (0,4,7),true,(29799/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 11,[284, 12, 267],⟨areaIndex (2,4,9),true,(169933/500000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(326679/500000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(330067/500000)⟩⟩, .regular ⟨.polynomial 18,[21],⟨areaIndex (3,4,5),false,(546717/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(326679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[259, 274, 308, 310, 327, 7, 300],⟨areaIndex (1,3,8),true,(40533/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[260, 275, 309, 311, 29, 298, 25],⟨areaIndex (1,7,8),true,(60343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[261, 276, 310, 312, 323, 8, 25],⟨areaIndex (2,3,8),true,(267317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[262, 277, 311, 313, 35, 292, 25],⟨areaIndex (2,7,8),true,(138193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 287, 293, 15, 40, 22, 314],⟨areaIndex (0,7,8),true,(23633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[230, 284, 291, 2, 326, 231],⟨areaIndex (0,2,8),true,(13311/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[9, 278, 23, 295, 6, 296],⟨areaIndex (2,3,7),false,(454121/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(454121/1000000)⟩, ⟨areaIndex (0,2,8),true,(13311/100000)⟩, ⟨areaIndex (0,7,8),true,(23633/200000)⟩,
   ⟨areaIndex (2,7,8),true,(138193/1000000)⟩, ⟨areaIndex (2,3,8),true,(267317/1000000)⟩, ⟨areaIndex (1,7,8),true,(60343/500000)⟩,
   ⟨areaIndex (1,3,8),true,(40533/200000)⟩, ⟨areaIndex (2,3,4),false,(326679/500000)⟩, ⟨areaIndex (3,4,5),false,(546717/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(330067/500000)⟩, ⟨areaIndex (2,4,9),false,(326679/500000)⟩, ⟨areaIndex (2,4,9),true,(169933/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[36, 277, 3, 293, 9, 296],⟨areaIndex (2,4,8),false,(436637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[9, 283, 288, 291, 329, 29, 234],⟨areaIndex (0,2,7),true,(4779/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[10, 284, 289, 292, 322, 17, 23],⟨areaIndex (0,7,9),true,(82113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[11, 285, 290, 293, 309, 35, 237],⟨areaIndex (1,7,9),true,(29523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[12, 286, 291, 294, 236, 13],⟨areaIndex (2,5,7),false,(147/250)⟩⟩, .regular ⟨.polynomial 39,[28, 2, 284],⟨areaIndex (0,4,9),true,(188211/500000)⟩⟩,
   .regular ⟨.polynomial 40,[321, 8, 283],⟨areaIndex (0,5,7),true,(60833/200000)⟩⟩, .regular ⟨.polynomial 21,[311, 3, 286],⟨areaIndex (1,4,9),true,(66723/200000)⟩⟩,
   .regular ⟨.polynomial 22,[308, 13, 285],⟨areaIndex (1,5,7),true,(153343/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 302, 295],⟨areaIndex (2,3,5),true,(453317/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[303, 13, 287],⟨areaIndex (2,5,7),true,(324193/1000000)⟩⟩, .regular ⟨.polynomial 28,[339, 23, 244, 24, 243],⟨areaIndex (0,2,4),true,(233629/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(233629/1000000)⟩, ⟨areaIndex (2,5,7),true,(324193/1000000)⟩, ⟨areaIndex (2,3,5),true,(453317/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(153343/500000)⟩, ⟨areaIndex (1,4,9),true,(66723/200000)⟩, ⟨areaIndex (0,5,7),true,(60833/200000)⟩,
   ⟨areaIndex (0,4,9),true,(188211/500000)⟩, ⟨areaIndex (2,5,7),false,(147/250)⟩, ⟨areaIndex (1,7,9),true,(29523/200000)⟩,
   ⟨areaIndex (0,7,9),true,(82113/500000)⟩, ⟨areaIndex (0,2,7),true,(4779/20000)⟩, ⟨areaIndex (2,4,8),false,(436637/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[245, 23, 336, 24, 284],⟨areaIndex (2,5,9),true,(2252/15625)⟩⟩, .regular ⟨.polynomial 30,[3, 296, 310, 300, 13],⟨areaIndex (3,5,9),true,(2797/25000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 307, 303, 247, 331, 4, 23],⟨areaIndex (0,3,8),true,(229901/1000000)⟩⟩, .regular ⟨.polynomial 4,[311, 1, 294, 5, 26, 302, 23],⟨areaIndex (2,7,9),true,(38489/250000)⟩⟩,
   .regular ⟨.polynomial 34,[344, 298, 32, 312, 249, 306, 248],⟨areaIndex (0,4,7),true,(29819/250000)⟩⟩, .regular ⟨.polynomial 5,[345, 298, 7, 334, 250, 306, 285],⟨areaIndex (2,4,8),true,(80323/500000)⟩⟩,
   .regular ⟨.polynomial 35,[251, 296, 5, 335, 342, 299, 17],⟨areaIndex (0,5,9),true,(11439/50000)⟩⟩, .regular ⟨.polynomial 42,[35, 298, 306, 13, 12, 307, 256],⟨areaIndex (0,3,7),true,(64763/500000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 299, 307, 31, 9, 308, 257],⟨areaIndex (2,3,7),true,(132017/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 4, 311],⟨areaIndex (0,3,4),true,(170901/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 337, 308],⟨areaIndex (0,3,5),true,(415901/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 20, 302],⟨areaIndex (0,4,9),true,(188251/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(188251/500000)⟩, ⟨areaIndex (0,3,5),true,(415901/1000000)⟩, ⟨areaIndex (0,3,4),true,(170901/500000)⟩,
   ⟨areaIndex (2,3,7),true,(132017/1000000)⟩, ⟨areaIndex (0,3,7),true,(64763/500000)⟩, ⟨areaIndex (0,5,9),true,(11439/50000)⟩,
   ⟨areaIndex (2,4,8),true,(80323/500000)⟩, ⟨areaIndex (0,4,7),true,(29819/250000)⟩, ⟨areaIndex (2,7,9),true,(38489/250000)⟩,
   ⟨areaIndex (0,3,8),true,(229901/1000000)⟩, ⟨areaIndex (3,5,9),true,(2797/25000)⟩, ⟨areaIndex (2,5,9),true,(2252/15625)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 9,[3, 320, 314],⟨areaIndex (2,3,4),true,(318017/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 318, 306],⟨areaIndex (2,4,5),true,(173323/500000)⟩⟩,
   .regular ⟨.polynomial 11,[322, 10, 305],⟨areaIndex (2,4,9),true,(84989/250000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(326677/500000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(165011/250000)⟩⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (3,4,5),false,(546683/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(326677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[297, 312, 346, 348, 359, 6, 21],⟨areaIndex (2,3,8),true,(133663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[298, 313, 347, 349, 30, 328, 21],⟨areaIndex (2,7,8),true,(34551/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[2, 323, 329, 12, 34, 18, 350],⟨areaIndex (0,7,8),true,(29549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[266, 320, 327, 2, 362, 267],⟨areaIndex (0,2,8),true,(133113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[267, 321, 328, 3, 4, 5],⟨areaIndex (3,4,8),false,(529529/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(529529/1000000)⟩, ⟨areaIndex (0,2,8),true,(133113/1000000)⟩, ⟨areaIndex (0,7,8),true,(29549/250000)⟩,
   ⟨areaIndex (2,7,8),true,(34551/250000)⟩, ⟨areaIndex (2,3,8),true,(133663/500000)⟩, ⟨areaIndex (2,3,4),false,(326677/500000)⟩,
   ⟨areaIndex (3,4,5),false,(546683/1000000)⟩, ⟨areaIndex (2,4,5),false,(165011/250000)⟩, ⟨areaIndex (2,4,9),false,(326677/500000)⟩,
   ⟨areaIndex (2,4,9),true,(84989/250000)⟩, ⟨areaIndex (2,4,5),true,(173323/500000)⟩, ⟨areaIndex (2,3,4),true,(318017/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[268, 322, 329, 4, 8, 324, 273],⟨areaIndex (4,8,9),false,(328177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,9, true⟩,[9, 316, 21, 333, 361, 302],⟨areaIndex (0,7,9),false,(308169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[10, 317, 22, 334, 300, 298],⟨areaIndex (1,2,7),false,(127763/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[11, 318, 23, 335, 8, 336],⟨areaIndex (2,3,7),false,(454117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[35, 317, 7, 333, 11, 336],⟨areaIndex (2,4,8),false,(218273/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 323, 328, 331, 369, 29, 274],⟨areaIndex (0,2,7),true,(238961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[12, 324, 329, 332, 362, 18, 23],⟨areaIndex (0,7,9),true,(82163/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[13, 325, 330, 333, 349, 35, 277],⟨areaIndex (1,7,9),true,(147623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[14, 326, 331, 334, 276, 15],⟨areaIndex (2,5,7),false,(587977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[9, 325, 329, 335, 379, 378, 270],⟨areaIndex (0,1,7),true,(11031/100000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 3, 325],⟨areaIndex (0,4,9),true,(188301/500000)⟩⟩, .regular ⟨.polynomial 40,[362, 13, 324],⟨areaIndex (0,5,7),true,(76049/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(76049/250000)⟩, ⟨areaIndex (0,4,9),true,(188301/500000)⟩, ⟨areaIndex (0,1,7),true,(11031/100000)⟩,
   ⟨areaIndex (2,5,7),false,(587977/1000000)⟩, ⟨areaIndex (1,7,9),true,(147623/1000000)⟩, ⟨areaIndex (0,7,9),true,(82163/500000)⟩,
   ⟨areaIndex (0,2,7),true,(238961/1000000)⟩, ⟨areaIndex (2,4,8),false,(218273/500000)⟩, ⟨areaIndex (2,3,7),false,(454117/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(127763/200000)⟩, ⟨areaIndex (0,7,9),false,(308169/500000)⟩, ⟨areaIndex (4,8,9),false,(328177/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[352, 4, 327],⟨areaIndex (1,4,9),true,(333623/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 342, 335],⟨areaIndex (2,3,5),true,(226663/500000)⟩⟩,
   .regular ⟨.polynomial 27,[343, 17, 327],⟨areaIndex (2,5,7),true,(81051/250000)⟩⟩, .regular ⟨.polynomial 28,[379, 25, 284, 26, 283],⟨areaIndex (0,2,4),true,(233647/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[285, 25, 376, 26, 324],⟨areaIndex (2,5,9),true,(144157/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 336, 350, 340, 13],⟨areaIndex (3,5,9),true,(111883/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 347, 343, 287, 371, 4, 25],⟨areaIndex (0,3,8),true,(114983/500000)⟩⟩, .regular ⟨.polynomial 4,[351, 1, 334, 5, 28, 342, 25],⟨areaIndex (2,7,9),true,(153983/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[384, 338, 33, 352, 289, 346, 288],⟨areaIndex (0,4,7),true,(59651/500000)⟩⟩, .regular ⟨.polynomial 5,[385, 338, 7, 374, 290, 346, 325],⟨areaIndex (2,4,8),true,(160647/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[291, 336, 5, 375, 382, 339, 17],⟨areaIndex (0,5,9),true,(114417/500000)⟩⟩, .regular ⟨.polynomial 42,[36, 338, 346, 12, 11, 347, 296],⟨areaIndex (0,3,7),true,(64787/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(64787/500000)⟩, ⟨areaIndex (0,5,9),true,(114417/500000)⟩, ⟨areaIndex (2,4,8),true,(160647/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(59651/500000)⟩, ⟨areaIndex (2,7,9),true,(153983/1000000)⟩, ⟨areaIndex (0,3,8),true,(114983/500000)⟩,
   ⟨areaIndex (3,5,9),true,(111883/1000000)⟩, ⟨areaIndex (2,5,9),true,(144157/1000000)⟩, ⟨areaIndex (0,2,4),true,(233647/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(81051/250000)⟩, ⟨areaIndex (2,3,5),true,(226663/500000)⟩, ⟨areaIndex (1,4,9),true,(333623/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[10, 339, 347, 33, 9, 348, 297],⟨areaIndex (2,3,7),true,(13203/100000)⟩⟩, .regular ⟨.polynomial 37,[1, 4, 351],⟨areaIndex (0,3,4),true,(85469/250000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 377, 348],⟨areaIndex (0,3,5),true,(207983/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 20, 342],⟨areaIndex (0,4,9),true,(94157/250000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 360, 354],⟨areaIndex (2,3,4),true,(31803/100000)⟩⟩, .regular ⟨.polynomial 10,[7, 358, 346],⟨areaIndex (2,4,5),true,(346647/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[362, 10, 345],⟨areaIndex (2,4,9),true,(339983/1000000)⟩⟩, .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,9),false,(653353/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(660017/1000000)⟩⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (3,4,5),false,(273337/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,3,4),false,(653353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[337, 352, 386, 388, 25, 375, 62],⟨areaIndex (1,7,8),true,(120687/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(120687/1000000)⟩, ⟨areaIndex (2,3,4),false,(653353/1000000)⟩, ⟨areaIndex (3,4,5),false,(273337/500000)⟩,
   ⟨areaIndex (2,4,5),false,(660017/1000000)⟩, ⟨areaIndex (2,4,9),false,(653353/1000000)⟩, ⟨areaIndex (2,4,9),true,(339983/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(346647/1000000)⟩, ⟨areaIndex (2,3,4),true,(31803/100000)⟩, ⟨areaIndex (0,4,9),true,(94157/250000)⟩,
   ⟨areaIndex (0,3,5),true,(207983/500000)⟩, ⟨areaIndex (0,3,4),true,(85469/250000)⟩, ⟨areaIndex (2,3,7),true,(13203/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[338, 353, 387, 389, 401, 23, 306],⟨areaIndex (1,8,9),true,(131487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[339, 354, 388, 390, 401, 8, 23],⟨areaIndex (2,3,8),true,(4177/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[340, 355, 389, 391, 32, 370, 23],⟨areaIndex (2,7,8),true,(69103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[4, 365, 371, 14, 40, 20, 392],⟨areaIndex (0,7,8),true,(23641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[308, 362, 369, 2, 404, 309],⟨areaIndex (0,2,8),true,(66557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 358, 370, 19, 374, 365, 23],⟨areaIndex (3,8,9),true,(24399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,2, true⟩,[10, 357, 22, 374, 350, 348],⟨areaIndex (0,2,7),false,(729391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,3, true⟩,[11, 358, 23, 375, 407, 348, 399],⟨areaIndex (0,3,7),false,(56121/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,3, true⟩,[12, 359, 24, 376, 394, 339, 386],⟨areaIndex (1,3,7),false,(306617/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,9, true⟩,[13, 360, 25, 377, 390, 336],⟨areaIndex (1,7,9),false,(78309/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,3, true⟩,[14, 361, 26, 378, 11, 379],⟨areaIndex (2,3,7),false,(113529/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,9, true⟩,[15, 362, 27, 379, 15],⟨areaIndex (2,7,9),false,(467353/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(467353/1000000)⟩, ⟨areaIndex (2,3,7),false,(113529/250000)⟩, ⟨areaIndex (1,7,9),false,(78309/125000)⟩,
   ⟨areaIndex (1,3,7),false,(306617/500000)⟩, ⟨areaIndex (0,3,7),false,(56121/100000)⟩, ⟨areaIndex (0,2,7),false,(729391/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24399/250000)⟩, ⟨areaIndex (0,2,8),true,(66557/500000)⟩, ⟨areaIndex (0,7,8),true,(23641/200000)⟩,
   ⟨areaIndex (2,7,8),true,(69103/500000)⟩, ⟨areaIndex (2,3,8),true,(4177/15625)⟩, ⟨areaIndex (1,8,9),true,(131487/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[39, 361, 9, 377, 15, 380],⟨areaIndex (2,4,8),false,(436519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[15, 367, 372, 375, 413, 33, 318],⟨areaIndex (0,2,7),true,(59741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[16, 368, 373, 376, 406, 22, 27],⟨areaIndex (0,7,9),true,(82179/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[17, 369, 374, 377, 393, 38, 321],⟨areaIndex (1,7,9),true,(1181/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[18, 370, 375, 378, 320, 19],⟨areaIndex (2,5,7),false,(58797/100000)⟩⟩, .regular ⟨.polynomial 39,[32, 2, 368],⟨areaIndex (0,4,9),true,(18833/50000)⟩⟩,
   .regular ⟨.polynomial 40,[405, 14, 367],⟨areaIndex (0,5,7),true,(60841/200000)⟩⟩, .regular ⟨.polynomial 21,[395, 3, 370],⟨areaIndex (1,4,9),true,(2669/8000)⟩⟩,
   .regular ⟨.polynomial 22,[392, 20, 369],⟨areaIndex (1,5,7),true,(306687/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 386, 379],⟨areaIndex (2,3,5),true,(28333/62500)⟩⟩,
   .regular ⟨.polynomial 27,[387, 19, 371],⟨areaIndex (2,5,7),true,(162103/500000)⟩⟩, .regular ⟨.polynomial 28,[423, 29, 328, 30, 327],⟨areaIndex (0,2,4),true,(58413/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(58413/250000)⟩, ⟨areaIndex (2,5,7),true,(162103/500000)⟩, ⟨areaIndex (2,3,5),true,(28333/62500)⟩,
   ⟨areaIndex (1,5,7),true,(306687/1000000)⟩, ⟨areaIndex (1,4,9),true,(2669/8000)⟩, ⟨areaIndex (0,5,7),true,(60841/200000)⟩,
   ⟨areaIndex (0,4,9),true,(18833/50000)⟩, ⟨areaIndex (2,5,7),false,(58797/100000)⟩, ⟨areaIndex (1,7,9),true,(1181/8000)⟩,
   ⟨areaIndex (0,7,9),true,(82179/500000)⟩, ⟨areaIndex (0,2,7),true,(59741/250000)⟩, ⟨areaIndex (2,4,8),false,(436519/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 29,[329, 29, 420, 30, 368],⟨areaIndex (2,5,9),true,(28833/200000)⟩⟩, .regular ⟨.polynomial 30,[3, 380, 394, 384, 14],⟨areaIndex (3,5,9),true,(27971/250000)⟩⟩,
   .regular ⟨.polynomial 32,[36, 391, 387, 331, 415, 4, 29],⟨areaIndex (0,3,8),true,(114993/500000)⟩⟩, .regular ⟨.polynomial 4,[395, 1, 378, 5, 32, 386, 29],⟨areaIndex (2,7,9),true,(153991/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[428, 382, 37, 396, 333, 390, 332],⟨areaIndex (0,4,7),true,(11931/100000)⟩⟩, .regular ⟨.polynomial 35,[334, 379, 4, 418, 425, 382, 16],⟨areaIndex (0,5,9),true,(228849/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 381, 389, 12, 11, 390, 339],⟨areaIndex (0,3,7),true,(12959/100000)⟩⟩, .regular ⟨.polynomial 44,[410, 382, 390, 11, 10, 391, 340],⟨areaIndex (1,3,7),true,(31339/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 383, 391, 37, 9, 392, 341],⟨areaIndex (2,3,7),true,(66017/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 4, 395],⟨areaIndex (0,3,4),true,(3419/10000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 421, 392],⟨areaIndex (0,3,5),true,(207993/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 20, 386],⟨areaIndex (0,4,9),true,(94167/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(94167/250000)⟩, ⟨areaIndex (0,3,5),true,(207993/500000)⟩, ⟨areaIndex (0,3,4),true,(3419/10000)⟩,
   ⟨areaIndex (2,3,7),true,(66017/500000)⟩, ⟨areaIndex (1,3,7),true,(31339/250000)⟩, ⟨areaIndex (0,3,7),true,(12959/100000)⟩,
   ⟨areaIndex (0,5,9),true,(228849/1000000)⟩, ⟨areaIndex (0,4,7),true,(11931/100000)⟩, ⟨areaIndex (2,7,9),true,(153991/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(114993/500000)⟩, ⟨areaIndex (3,5,9),true,(27971/250000)⟩, ⟨areaIndex (2,5,9),true,(28833/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[4, 412, 398],⟨areaIndex (1,3,4),true,(77839/250000)⟩⟩, .regular ⟨.polynomial 9,[4, 405, 399],⟨areaIndex (2,3,4),true,(159017/500000)⟩⟩,
   .regular ⟨.polynomial 11,[406, 10, 389],⟨areaIndex (2,4,9),true,(339991/1000000)⟩⟩, .regular ⟨.polynomial 46,[2],⟨areaIndex (0,1,4),false,(172161/250000)⟩⟩,
   .regular ⟨.polynomial 12,[1],⟨areaIndex (2,4,5),false,(660009/1000000)⟩⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (3,4,5),false,(34167/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[380, 395, 429, 431, 442, 4, 20],⟨areaIndex (2,3,8),true,(267329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[381, 396, 430, 432, 29, 411, 20],⟨areaIndex (2,7,8),true,(138207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[45, 406, 412, 11, 39, 17, 433],⟨areaIndex (0,7,8),true,(1847/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[349, 403, 410, 2, 445, 350],⟨areaIndex (0,2,8),true,(26623/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[350, 404, 411, 3, 47, 4],⟨areaIndex (3,4,8),false,(132381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[351, 405, 412, 4, 351],⟨areaIndex (3,5,8),false,(360671/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(360671/1000000)⟩, ⟨areaIndex (3,4,8),false,(132381/250000)⟩, ⟨areaIndex (0,2,8),true,(26623/200000)⟩,
   ⟨areaIndex (0,7,8),true,(1847/15625)⟩, ⟨areaIndex (2,7,8),true,(138207/1000000)⟩, ⟨areaIndex (2,3,8),true,(267329/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(34167/62500)⟩, ⟨areaIndex (2,4,5),false,(660009/1000000)⟩, ⟨areaIndex (0,1,4),false,(172161/250000)⟩,
   ⟨areaIndex (2,4,9),true,(339991/1000000)⟩, ⟨areaIndex (2,3,4),true,(159017/500000)⟩, ⟨areaIndex (1,3,4),true,(77839/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[352, 406, 413, 5, 7, 6],⟨areaIndex (4,5,8),false,(16027/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,3,8, false⟩,[53, 400, 21, 417, 6, 2, 43],⟨areaIndex (3,7,8),false,(20427/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, true⟩,[54, 401, 22, 418, 25, 359],⟨areaIndex (5,7,9),false,(54253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[34, 400, 7, 416, 384, 84],⟨areaIndex (1,2,8),false,(15787/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[35, 401, 8, 417, 11, 420],⟨areaIndex (2,4,8),false,(436511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 407, 412, 415, 453, 29, 358],⟨areaIndex (0,2,7),true,(47793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[12, 408, 413, 416, 395, 445],⟨areaIndex (0,4,7),false,(512567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[13, 409, 414, 417, 395, 393],⟨areaIndex (0,5,7),false,(712677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[14, 410, 415, 418, 448, 20, 26],⟨areaIndex (0,7,9),true,(10273/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[15, 411, 416, 419, 387, 385],⟨areaIndex (1,5,7),false,(803249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[16, 412, 417, 420, 436, 38, 364],⟨areaIndex (1,7,9),true,(73813/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[17, 413, 418, 421, 60, 65],⟨areaIndex (2,4,7),false,(74417/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(74417/200000)⟩, ⟨areaIndex (1,7,9),true,(73813/500000)⟩, ⟨areaIndex (1,5,7),false,(803249/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(10273/62500)⟩, ⟨areaIndex (0,5,7),false,(712677/1000000)⟩, ⟨areaIndex (0,4,7),false,(512567/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47793/200000)⟩, ⟨areaIndex (2,4,8),false,(436511/1000000)⟩, ⟨areaIndex (1,2,8),false,(15787/25000)⟩,
   ⟨areaIndex (5,7,9),false,(54253/100000)⟩, ⟨areaIndex (3,7,8),false,(20427/62500)⟩, ⟨areaIndex (4,5,8),false,(16027/40000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[18, 414, 419, 422, 364, 19],⟨areaIndex (2,5,7),false,(9187/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[19, 415, 420, 423, 19],⟨areaIndex (4,5,7),false,(11271/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[15, 414, 418, 424, 15],⟨areaIndex (3,4,7),false,(85881/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[16, 415, 419, 425, 15, 14],⟨areaIndex (5,7,8),false,(323279/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[35, 7, 415],⟨areaIndex (0,4,9),true,(188339/500000)⟩⟩, .regular ⟨.polynomial 40,[452, 20, 414],⟨areaIndex (0,5,7),true,(19013/62500)⟩⟩,
   .regular ⟨.polynomial 40,[10, 21, 415],⟨areaIndex (0,5,8),false,(501469/1000000)⟩⟩, .regular ⟨.polynomial 21,[443, 8, 418],⟨areaIndex (1,4,9),true,(166813/500000)⟩⟩,
   .regular ⟨.polynomial 24,[25, 433, 426],⟨areaIndex (2,3,5),true,(453329/1000000)⟩⟩, .regular ⟨.polynomial 27,[434, 25, 418],⟨areaIndex (2,5,7),true,(324207/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 26, 419],⟨areaIndex (2,5,8),false,(356761/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 436, 420],⟨areaIndex (2,7,8),false,(25123/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(25123/62500)⟩, ⟨areaIndex (2,5,8),false,(356761/1000000)⟩, ⟨areaIndex (2,5,7),true,(324207/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(453329/1000000)⟩, ⟨areaIndex (1,4,9),true,(166813/500000)⟩, ⟨areaIndex (0,5,8),false,(501469/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(19013/62500)⟩, ⟨areaIndex (0,4,9),true,(188339/500000)⟩, ⟨areaIndex (5,7,8),false,(323279/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(85881/250000)⟩, ⟨areaIndex (4,5,7),false,(11271/31250)⟩, ⟨areaIndex (2,5,7),false,(9187/15625)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 28,[472, 78, 377, 34, 376],⟨areaIndex (0,2,4),true,(116827/500000)⟩⟩, .regular ⟨.polynomial 29,[378, 34, 469, 79, 417],⟨areaIndex (2,5,9),true,(18021/125000)⟩⟩,
   .regular ⟨.polynomial 41,[433, 35, 429, 80, 48, 442, 75],⟨areaIndex (5,7,9),true,(113663/1000000)⟩⟩, .regular ⟨.polynomial 32,[41, 440, 436, 380, 464, 6, 34],⟨areaIndex (0,3,8),true,(28749/125000)⟩⟩,
   .regular ⟨.polynomial 47,[465, 2, 426, 381, 11, 441, 35],⟨areaIndex (0,8,9),true,(19133/100000)⟩⟩, .regular ⟨.polynomial 4,[445, 51, 428, 8, 38, 436, 35],⟨areaIndex (2,7,9),true,(153993/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[478, 432, 43, 446, 383, 440, 382],⟨areaIndex (0,4,7),true,(119313/1000000)⟩⟩, .regular ⟨.polynomial 35,[384, 429, 5, 468, 475, 432, 26],⟨areaIndex (0,5,9),true,(114427/500000)⟩⟩,
   .regular ⟨.polynomial 42,[45, 431, 439, 15, 14, 440, 389],⟨areaIndex (0,3,7),true,(25919/200000)⟩⟩, .regular ⟨.polynomial 36,[12, 432, 440, 42, 11, 441, 390],⟨areaIndex (2,3,7),true,(26407/200000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 3, 444],⟨areaIndex (0,3,4),true,(85477/250000)⟩⟩, .regular ⟨.polynomial 6,[7, 470, 441],⟨areaIndex (0,3,5),true,(51999/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(51999/125000)⟩, ⟨areaIndex (0,3,4),true,(85477/250000)⟩, ⟨areaIndex (2,3,7),true,(26407/200000)⟩,
   ⟨areaIndex (0,3,7),true,(25919/200000)⟩, ⟨areaIndex (0,5,9),true,(114427/500000)⟩, ⟨areaIndex (0,4,7),true,(119313/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(153993/1000000)⟩, ⟨areaIndex (0,8,9),true,(19133/100000)⟩, ⟨areaIndex (0,3,8),true,(28749/125000)⟩,
   ⟨areaIndex (5,7,9),true,(113663/1000000)⟩, ⟨areaIndex (2,5,9),true,(18021/125000)⟩, ⟨areaIndex (0,2,4),true,(116827/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 7,[5, 27, 435],⟨areaIndex (0,4,9),true,(376681/1000000)⟩⟩, .regular ⟨.polynomial 9,[3, 453, 447],⟨areaIndex (2,3,4),true,(63607/200000)⟩⟩,
   .regular ⟨.polynomial 11,[454, 8, 437],⟨areaIndex (2,4,9),true,(339993/1000000)⟩⟩, .regular ⟨.polynomial 11,[455, 91, 9],⟨areaIndex (4,7,9),false,(10159/25000)⟩⟩,
   .regular ⟨.polynomial 48,[442, 439, 13],⟨areaIndex (4,5,9),true,(299663/1000000)⟩⟩, .regular ⟨.polynomial 49,[6],⟨areaIndex (0,1,3),false,(164523/250000)⟩⟩,
   .regular ⟨.polynomial 12,[3],⟨areaIndex (2,4,5),false,(660007/1000000)⟩⟩, .regular ⟨.polynomial 50,[2],⟨areaIndex (2,5,9),false,(700337/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[3],⟨areaIndex (3,4,9),false,(290237/500000)⟩⟩, .regular ⟨.polynomial 18,[24],⟨areaIndex (3,4,5),false,(546671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[435, 456, 15, 13, 4, 54],⟨areaIndex (0,1,7),false,(608901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[433, 448, 482, 484, 491, 8, 21],⟨areaIndex (2,8,9),true,(128737/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(128737/1000000)⟩, ⟨areaIndex (0,1,7),false,(608901/1000000)⟩, ⟨areaIndex (3,4,5),false,(546671/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(290237/500000)⟩, ⟨areaIndex (2,5,9),false,(700337/1000000)⟩, ⟨areaIndex (2,4,5),false,(660007/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(164523/250000)⟩, ⟨areaIndex (4,5,9),true,(299663/1000000)⟩, ⟨areaIndex (4,7,9),false,(10159/25000)⟩,
   ⟨areaIndex (2,4,9),true,(339993/1000000)⟩, ⟨areaIndex (2,3,4),true,(63607/200000)⟩, ⟨areaIndex (0,4,9),true,(376681/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[40, 445, 51, 483, 442, 1],⟨areaIndex (0,1,8),false,(257279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[41, 446, 52, 484, 501, 39],⟨areaIndex (1,5,8),false,(69133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[99, 460, 466, 16, 52, 22, 487],⟨areaIndex (0,7,8),true,(118209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[403, 457, 464, 56, 8, 5],⟨areaIndex (4,5,8),false,(200337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[404, 458, 465, 57, 40, 462, 38],⟨areaIndex (4,7,8),false,(38483/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, false⟩,[10, 454, 466, 115, 89, 452, 50],⟨areaIndex (7,8,9),false,(221193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,3,5, false⟩,[106, 453, 24, 470, 33, 8, 76],⟨areaIndex (3,5,7),false,(77647/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[42, 452, 59, 468, 446, 96],⟨areaIndex (0,2,8),false,(10091/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[43, 453, 60, 469, 31, 442, 25],⟨areaIndex (0,4,8),false,(237313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[44, 454, 61, 470, 51, 49],⟨areaIndex (0,7,8),false,(449429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[45, 455, 62, 471, 502, 442, 140],⟨areaIndex (0,8,9),false,(684489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,4, true⟩,[46, 456, 63, 472, 492, 435, 483],⟨areaIndex (1,4,8),false,(143319/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(143319/250000)⟩, ⟨areaIndex (0,8,9),false,(684489/1000000)⟩, ⟨areaIndex (0,7,8),false,(449429/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(237313/500000)⟩, ⟨areaIndex (0,2,8),false,(10091/15625)⟩, ⟨areaIndex (3,5,7),false,(77647/250000)⟩,
   ⟨areaIndex (7,8,9),false,(221193/500000)⟩, ⟨areaIndex (4,7,8),false,(38483/125000)⟩, ⟨areaIndex (4,5,8),false,(200337/500000)⟩,
   ⟨areaIndex (0,7,8),true,(118209/1000000)⟩, ⟨areaIndex (1,5,8),false,(69133/125000)⟩, ⟨areaIndex (0,1,8),false,(257279/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[47, 457, 64, 473, 491, 50],⟨areaIndex (1,7,8),false,(534437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[48, 458, 65, 474, 490, 435, 99],⟨areaIndex (1,8,9),false,(93827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[49, 459, 66, 475, 19, 478],⟨areaIndex (2,4,8),false,(109127/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[50, 460, 67, 476, 19, 99],⟨areaIndex (2,8,9),false,(69089/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[18, 466, 471, 474, 512, 39, 417],⟨areaIndex (0,2,7),true,(119483/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[19, 467, 472, 475, 505, 28, 33],⟨areaIndex (0,7,9),true,(164371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[20, 468, 473, 476, 445, 491],⟨areaIndex (1,4,7),false,(271281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[21, 469, 474, 477, 116, 121],⟨areaIndex (2,4,7),false,(93021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[22, 470, 475, 478, 420, 25],⟨areaIndex (2,5,7),false,(587967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[23, 471, 476, 479, 23],⟨areaIndex (4,5,7),false,(360671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,9, false⟩,[71, 470, 474, 480, 25, 409],⟨areaIndex (3,7,9),false,(466117/1000000)⟩⟩, .support 51 ⟨areaIndex (0,2,3), areaIndex (0,2,8), areaIndex (2,3,8), (1156/625)⟩ [412, 15] ⟨areaIndex (0,2,3),false,(822027/1000000)⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(822027/1000000)⟩, ⟨areaIndex (3,7,9),false,(466117/1000000)⟩, ⟨areaIndex (4,5,7),false,(360671/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(587967/1000000)⟩, ⟨areaIndex (2,4,7),false,(93021/250000)⟩, ⟨areaIndex (1,4,7),false,(271281/500000)⟩,
   ⟨areaIndex (0,7,9),true,(164371/1000000)⟩, ⟨areaIndex (0,2,7),true,(119483/500000)⟩, ⟨areaIndex (2,8,9),false,(69089/125000)⟩,
   ⟨areaIndex (2,4,8),false,(109127/250000)⟩, ⟨areaIndex (1,8,9),false,(93827/125000)⟩, ⟨areaIndex (1,7,8),false,(534437/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(164523/250000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(172161/250000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(11031/100000)⟩,
   ⟨areaIndex (0,1,7),false,(608901/1000000)⟩, ⟨areaIndex (0,1,8),true,(100501/1000000)⟩, ⟨areaIndex (0,1,8),false,(257279/500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(822027/1000000)⟩, ⟨areaIndex (0,2,4),true,(116827/500000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(119483/500000)⟩,
   ⟨areaIndex (0,2,7),false,(729391/1000000)⟩, ⟨areaIndex (0,2,8),true,(26623/200000)⟩, ⟨areaIndex (0,2,8),false,(10091/15625)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(85477/250000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(51999/125000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(25919/200000)⟩, ⟨areaIndex (0,3,7),false,(56121/100000)⟩, ⟨areaIndex (0,3,8),true,(28749/125000)⟩,
   ⟨areaIndex (0,3,8),false,(124683/200000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(119313/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(512567/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(237313/500000)⟩,
   ⟨areaIndex (0,4,9),true,(376681/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(19013/62500)⟩,
   ⟨areaIndex (0,5,7),false,(712677/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(501469/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(114427/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(118209/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(449429/1000000)⟩, ⟨areaIndex (0,7,9),true,(164371/1000000)⟩, ⟨areaIndex (0,7,9),false,(308169/500000)⟩,
   ⟨areaIndex (0,8,9),true,(19133/100000)⟩, ⟨areaIndex (0,8,9),false,(684489/1000000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(127763/200000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,8),false,(15787/25000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(77839/250000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(31339/250000)⟩, ⟨areaIndex (1,3,7),false,(306617/500000)⟩, ⟨areaIndex (1,3,8),true,(40533/200000)⟩,
   ⟨areaIndex (1,3,8),false,(45171/62500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(271281/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(143319/250000)⟩,
   ⟨areaIndex (1,4,9),true,(166813/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(306687/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(803249/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(69133/125000)⟩,
   ⟨areaIndex (1,5,9),true,(4337/25000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,7,8),true,(120687/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(534437/1000000)⟩, ⟨areaIndex (1,7,9),true,(73813/500000)⟩, ⟨areaIndex (1,7,9),false,(78309/125000)⟩,
   ⟨areaIndex (1,8,9),true,(131487/1000000)⟩, ⟨areaIndex (1,8,9),false,(93827/125000)⟩, ⟨areaIndex (2,3,4),true,(63607/200000)⟩,
   ⟨areaIndex (2,3,4),false,(653353/1000000)⟩, ⟨areaIndex (2,3,5),true,(453329/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(26407/200000)⟩, ⟨areaIndex (2,3,7),false,(113529/250000)⟩, ⟨areaIndex (2,3,8),true,(267329/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (2,4,5),true,(346647/1000000)⟩, ⟨areaIndex (2,4,5),false,(660007/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(93021/250000)⟩, ⟨areaIndex (2,4,8),true,(160647/1000000)⟩, ⟨areaIndex (2,4,8),false,(109127/250000)⟩,
   ⟨areaIndex (2,4,9),true,(339993/1000000)⟩, ⟨areaIndex (2,4,9),false,(653353/1000000)⟩, ⟨areaIndex (2,5,7),true,(324207/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(587967/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(356761/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(18021/125000)⟩, ⟨areaIndex (2,5,9),false,(700337/1000000)⟩, ⟨areaIndex (2,7,8),true,(138207/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(25123/62500)⟩, ⟨areaIndex (2,7,9),true,(153993/1000000)⟩, ⟨areaIndex (2,7,9),false,(467353/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(128737/1000000)⟩, ⟨areaIndex (2,8,9),false,(69089/125000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),false,(546671/1000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(85881/250000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(132381/250000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(290237/500000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(77647/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(360671/1000000)⟩, ⟨areaIndex (3,5,9),true,(27971/250000)⟩,
   ⟨areaIndex (3,5,9),false,(601137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(20427/62500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(466117/1000000)⟩, ⟨areaIndex (3,8,9),true,(24399/250000)⟩,
   ⟨areaIndex (3,8,9),false,(509821/1000000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(360671/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(200337/500000)⟩, ⟨areaIndex (4,5,9),true,(299663/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(38483/125000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(10159/25000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),false,(328177/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(323279/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(113663/1000000)⟩, ⟨areaIndex (5,7,9),false,(54253/100000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(221193/500000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmmpStage0
