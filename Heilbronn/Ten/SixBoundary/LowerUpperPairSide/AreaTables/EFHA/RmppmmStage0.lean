module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmStage0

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
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83465491323/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 8 1 2 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 2 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 1 2 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 2 4 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (3,4,5,7)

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

def terms27 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,3,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,4,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 9 0 2 4 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 1 3 5 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 8 0 2 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 5 7 2 3 4 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 7 8 2 3 4 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 7 9 0 2 4 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (4,7,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,4,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 0 4 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 9 1 3 5 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 0 1 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,4,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 7 2 4 5 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (4,5,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def terms63 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 5 0 3 4 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms69 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms70 : SignedPoly := [((1),[(1,2,4),(2,4,8)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,8)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms71 : SignedPoly := [((-1),[(1,4,9),(4,8,9)]), ((1023/1000),[(1,4,9)]), ((-1023/1000),[(1,8,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 1) (c := 0) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   clause63_holds S hbox hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hbox hs,
   clause69_holds S hbox hs,
   clause70_holds S hs,
   clause71_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 46, 38],⟨areaIndex (1,2,7),false,(294941/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 39, 28],⟨areaIndex (2,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 36, 33],⟨areaIndex (4,5,7),false,(396673/1000000)⟩⟩, .regular ⟨.polynomial 3,[73, 42, 64, 55, 22],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 40, 55, 43, 14],⟨areaIndex (2,5,9),true,(1492/15625)⟩⟩, .regular ⟨.polynomial 5,[55, 36, 54, 39, 5],⟨areaIndex (1,3,7),true,(27919/250000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 44, 52, 45, 16],⟨areaIndex (4,5,7),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 7,[74, 46, 64, 3, 11],⟨areaIndex (0,2,5),true,(3303/31250)⟩⟩,
   .regular ⟨.polynomial 8,[47, 31, 43, 1, 6],⟨areaIndex (4,5,8),true,(54191/500000)⟩⟩, .regular ⟨.polynomial 9,[61, 62, 48, 74, 5, 64, 13],⟨areaIndex (0,2,8),true,(1773/15625)⟩⟩,
   .regular ⟨.polynomial 10,[68, 48, 41, 72, 64, 52, 11],⟨areaIndex (0,3,7),true,(96343/1000000)⟩⟩, .regular ⟨.polynomial 11,[70, 46, 44, 3, 66, 52, 12],⟨areaIndex (0,3,8),true,(26727/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(26727/250000)⟩, ⟨areaIndex (0,3,7),true,(96343/1000000)⟩, ⟨areaIndex (0,2,8),true,(1773/15625)⟩,
   ⟨areaIndex (4,5,8),true,(54191/500000)⟩, ⟨areaIndex (0,2,5),true,(3303/31250)⟩, ⟨areaIndex (4,5,7),true,(116627/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(27919/250000)⟩, ⟨areaIndex (2,5,9),true,(1492/15625)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (4,5,7),false,(396673/1000000)⟩, ⟨areaIndex (2,5,7),false,(695577/1000000)⟩, ⟨areaIndex (1,2,7),false,(294941/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[74, 43, 50, 70, 68, 53, 12],⟨areaIndex (0,2,7),true,(155671/1000000)⟩⟩, .regular ⟨.polynomial 13,[65, 44, 51, 62, 59, 54, 13],⟨areaIndex (1,2,7),true,(35657/200000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 43, 39, 63, 59, 45, 14],⟨areaIndex (1,7,9),true,(126519/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 45, 41, 56, 52, 46, 15],⟨areaIndex (2,7,8),true,(3937/31250)⟩⟩,
   .regular ⟨.polynomial 16,[3, 72, 54],⟨areaIndex (0,2,4),true,(341671/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 73, 51],⟨areaIndex (0,3,4),true,(282343/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 71, 48],⟨areaIndex (0,3,5),true,(73227/250000)⟩⟩, .regular ⟨.polynomial 19,[74, 72, 10],⟨areaIndex (0,4,5),true,(147191/500000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 66, 58],⟨areaIndex (1,2,4),true,(72857/200000)⟩⟩, .regular ⟨.polynomial 21,[15, 67, 55],⟨areaIndex (1,3,4),true,(74419/250000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 7, 47],⟨areaIndex (1,4,9),true,(312519/1000000)⟩⟩, .regular ⟨.polynomial 23,[61, 7, 49],⟨areaIndex (2,4,8),true,(19499/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(19499/62500)⟩, ⟨areaIndex (1,4,9),true,(312519/1000000)⟩, ⟨areaIndex (1,3,4),true,(74419/250000)⟩,
   ⟨areaIndex (1,2,4),true,(72857/200000)⟩, ⟨areaIndex (0,4,5),true,(147191/500000)⟩, ⟨areaIndex (0,3,5),true,(73227/250000)⟩,
   ⟨areaIndex (0,3,4),true,(282343/1000000)⟩, ⟨areaIndex (0,2,4),true,(341671/1000000)⟩, ⟨areaIndex (2,7,8),true,(3937/31250)⟩,
   ⟨areaIndex (1,7,9),true,(126519/1000000)⟩, ⟨areaIndex (1,2,7),true,(35657/200000)⟩, ⟨areaIndex (0,2,7),true,(155671/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[59, 8, 47],⟨areaIndex (2,5,7),true,(19499/62500)⟩⟩, .regular ⟨.polynomial 25,[59, 56, 18],⟨areaIndex (3,4,5),true,(302627/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[65],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 27,[59],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (3,5,9),false,(57751/100000)⟩⟩, .support 29 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [78, 0] ⟨areaIndex (1,5,9),true,(45799/250000)⟩,
   .regular ⟨.polynomial 30,[10],⟨areaIndex (0,2,5),true,(147191/500000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,5),false,(697373/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[71],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[47, 24, 86, 88, 99, 79, 77],⟨areaIndex (1,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[48, 25, 87, 89, 98, 11, 4],⟨areaIndex (1,8,9),true,(65061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[49, 26, 88, 90, 98, 77, 76],⟨areaIndex (2,3,8),true,(42459/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(42459/250000)⟩, ⟨areaIndex (1,8,9),true,(65061/500000)⟩, ⟨areaIndex (1,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(697373/1000000)⟩, ⟨areaIndex (0,2,5),true,(147191/500000)⟩,
   ⟨areaIndex (1,5,9),true,(45799/250000)⟩, ⟨areaIndex (3,5,9),false,(57751/100000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(302627/1000000)⟩, ⟨areaIndex (2,5,7),true,(19499/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,2, true⟩,[46, 74, 82, 22, 106, 55],⟨areaIndex (0,2,7),false,(164773/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,3, true⟩,[47, 75, 83, 23, 106, 100, 53],⟨areaIndex (0,3,7),false,(299831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[48, 76, 84, 24, 103, 28, 93],⟨areaIndex (0,7,8),true,(95453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,9, true⟩,[49, 77, 85, 25, 103, 99, 52],⟨areaIndex (0,7,9),false,(12937/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,1,5, false⟩,[50, 78, 86, 26, 49, 44],⟨areaIndex (1,5,7),false,(19081/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,9, true⟩,[51, 79, 87, 27, 92, 44],⟨areaIndex (1,7,9),false,(668769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 72, 77, 6, 112, 111, 109],⟨areaIndex (0,1,8),true,(25189/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 73, 78, 7, 85, 44],⟨areaIndex (2,4,8),false,(126131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[12, 74, 79, 8, 11, 44],⟨areaIndex (3,4,8),false,(468073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[13, 75, 80, 9, 84, 19],⟨areaIndex (4,5,8),true,(132907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 72, 30, 84, 85, 0],⟨areaIndex (4,5,7),true,(6097/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[47, 0, 78, 81, 110, 30, 16],⟨areaIndex (0,2,7),true,(64527/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(64527/250000)⟩, ⟨areaIndex (4,5,7),true,(6097/50000)⟩, ⟨areaIndex (4,5,8),true,(132907/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(468073/1000000)⟩, ⟨areaIndex (2,4,8),false,(126131/200000)⟩, ⟨areaIndex (0,1,8),true,(25189/250000)⟩,
   ⟨areaIndex (1,7,9),false,(668769/1000000)⟩, ⟨areaIndex (1,5,7),false,(19081/25000)⟩, ⟨areaIndex (0,7,9),false,(12937/20000)⟩,
   ⟨areaIndex (0,7,8),true,(95453/1000000)⟩, ⟨areaIndex (0,3,7),false,(299831/500000)⟩, ⟨areaIndex (0,2,7),false,(164773/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[48, 1, 79, 82, 26, 97],⟨areaIndex (1,3,7),true,(3583/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[49, 2, 80, 83, 89, 85, 44],⟨areaIndex (2,7,9),true,(93397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 76, 78, 84, 119, 118, 7],⟨areaIndex (0,1,7),true,(111751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[6, 77, 79, 85, 99, 28, 16],⟨areaIndex (1,7,9),true,(143991/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 108, 90],⟨areaIndex (0,2,4),true,(111027/250000)⟩⟩, .regular ⟨.polynomial 34,[108, 106, 7],⟨areaIndex (0,4,5),true,(318907/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[107, 15, 77],⟨areaIndex (0,5,7),true,(281453/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 101, 89],⟨areaIndex (1,3,4),true,(18791/62500)⟩⟩,
   .regular ⟨.polynomial 37,[102, 4, 81],⟨areaIndex (1,4,9),true,(329991/1000000)⟩⟩, .regular ⟨.polynomial 38,[100, 23, 80],⟨areaIndex (1,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[92, 89, 11],⟨areaIndex (3,4,5),true,(15397/50000)⟩⟩, .regular ⟨.polynomial 3,[129, 98, 28, 38, 78],⟨areaIndex (1,2,5),true,(24357/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(24357/125000)⟩, ⟨areaIndex (3,4,5),true,(15397/50000)⟩, ⟨areaIndex (1,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(329991/1000000)⟩, ⟨areaIndex (1,3,4),true,(18791/62500)⟩, ⟨areaIndex (0,5,7),true,(281453/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(318907/1000000)⟩, ⟨areaIndex (0,2,4),true,(111027/250000)⟩, ⟨areaIndex (1,7,9),true,(143991/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(111751/1000000)⟩, ⟨areaIndex (2,7,9),true,(93397/1000000)⟩, ⟨areaIndex (1,3,7),true,(3583/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[39, 100, 111, 102, 33],⟨areaIndex (1,2,3),true,(29341/200000)⟩⟩, .regular ⟨.polynomial 4,[1, 97, 112, 100, 71],⟨areaIndex (2,5,9),true,(106541/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[104, 0, 102, 101, 30],⟨areaIndex (2,4,9),true,(55321/500000)⟩⟩, .regular ⟨.polynomial 41,[126, 95, 45, 103, 30],⟨areaIndex (0,3,9),true,(38929/250000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 96, 8, 104, 31],⟨areaIndex (1,3,9),true,(67981/500000)⟩⟩, .regular ⟨.polynomial 43,[106, 97, 105, 6, 32],⟨areaIndex (3,5,9),true,(27553/125000)⟩⟩,
   .regular ⟨.polynomial 44,[105, 98, 3, 7, 38],⟨areaIndex (2,3,4),true,(783/6250)⟩⟩, .regular ⟨.polynomial 45,[106, 97, 102, 8, 35],⟨areaIndex (4,5,8),true,(8351/62500)⟩⟩,
   .regular ⟨.polynomial 46,[107, 132, 14, 119, 37, 11, 87],⟨areaIndex (1,5,9),true,(217047/1000000)⟩⟩, .regular ⟨.polynomial 10,[50, 107, 100, 16, 14, 2, 70],⟨areaIndex (0,3,7),true,(58873/500000)⟩⟩,
   .regular ⟨.polynomial 47,[119, 108, 101, 49, 12, 3, 71],⟨areaIndex (1,3,7),true,(15703/125000)⟩⟩, .regular ⟨.polynomial 11,[53, 106, 104, 40, 126, 112, 72],⟨areaIndex (0,3,8),true,(6679/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(6679/40000)⟩, ⟨areaIndex (1,3,7),true,(15703/125000)⟩, ⟨areaIndex (0,3,7),true,(58873/500000)⟩,
   ⟨areaIndex (1,5,9),true,(217047/1000000)⟩, ⟨areaIndex (4,5,8),true,(8351/62500)⟩, ⟨areaIndex (2,3,4),true,(783/6250)⟩,
   ⟨areaIndex (3,5,9),true,(27553/125000)⟩, ⟨areaIndex (1,3,9),true,(67981/500000)⟩, ⟨areaIndex (0,3,9),true,(38929/250000)⟩,
   ⟨areaIndex (2,4,9),true,(55321/500000)⟩, ⟨areaIndex (2,5,9),true,(106541/1000000)⟩, ⟨areaIndex (1,2,3),true,(29341/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[51, 103, 110, 121, 118, 113, 72],⟨areaIndex (1,2,7),true,(191897/1000000)⟩⟩, .regular ⟨.polynomial 14,[119, 7, 98, 122, 16, 104, 73],⟨areaIndex (1,7,9),true,(38749/250000)⟩⟩,
   .regular ⟨.polynomial 15,[112, 104, 100, 115, 50, 105, 74],⟨areaIndex (2,7,8),true,(8203/62500)⟩⟩, .regular ⟨.polynomial 48,[44, 99, 13, 130, 135, 7, 31],⟨areaIndex (0,5,9),true,(10353/62500)⟩⟩,
   .regular ⟨.polynomial 49,[108, 51, 13, 107, 116, 29, 43],⟨areaIndex (5,7,9),true,(33101/200000)⟩⟩, .regular ⟨.polynomial 50,[109, 2, 14, 105, 117, 103, 44],⟨areaIndex (7,8,9),true,(5089/50000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 1, 24, 28, 47, 103, 79],⟨areaIndex (0,7,9),true,(18527/125000)⟩⟩, .regular ⟨.polynomial 17,[9, 135, 113],⟨areaIndex (0,3,4),true,(151873/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 133, 110],⟨areaIndex (0,3,5),true,(14119/40000)⟩⟩, .regular ⟨.polynomial 19,[136, 134, 13],⟨areaIndex (0,4,5),true,(4994/15625)⟩⟩,
   .regular ⟨.polynomial 52,[138, 3, 107],⟨areaIndex (0,4,9),true,(41777/125000)⟩⟩, .regular ⟨.polynomial 20,[10, 129, 121],⟨areaIndex (1,2,4),true,(377897/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(377897/1000000)⟩, ⟨areaIndex (0,4,9),true,(41777/125000)⟩, ⟨areaIndex (0,4,5),true,(4994/15625)⟩,
   ⟨areaIndex (0,3,5),true,(14119/40000)⟩, ⟨areaIndex (0,3,4),true,(151873/500000)⟩, ⟨areaIndex (0,7,9),true,(18527/125000)⟩,
   ⟨areaIndex (7,8,9),true,(5089/50000)⟩, ⟨areaIndex (5,7,9),true,(33101/200000)⟩, ⟨areaIndex (0,5,9),true,(10353/62500)⟩,
   ⟨areaIndex (2,7,8),true,(8203/62500)⟩, ⟨areaIndex (1,7,9),true,(38749/250000)⟩, ⟨areaIndex (1,2,7),true,(191897/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[13, 130, 118],⟨areaIndex (1,3,4),true,(38953/125000)⟩⟩, .regular ⟨.polynomial 22,[131, 11, 110],⟨areaIndex (1,4,9),true,(85249/250000)⟩⟩,
   .regular ⟨.polynomial 23,[124, 11, 112],⟨areaIndex (2,4,8),true,(4957/15625)⟩⟩, .regular ⟨.polynomial 53,[113, 112, 9],⟨areaIndex (4,8,9),true,(14389/50000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (0,2,5),true,(4994/15625)⟩⟩, .regular ⟨.polynomial 31,[30],⟨areaIndex (2,3,5),false,(34603/50000)⟩⟩,
   .regular ⟨.polynomial 32,[23],⟨areaIndex (2,4,5),false,(5467/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[105, 23, 144, 146, 40, 137, 33],⟨areaIndex (1,7,8),true,(60597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[106, 24, 145, 147, 155, 25, 133],⟨areaIndex (2,3,8),true,(2229/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[100, 127, 139, 22, 50, 21, 148],⟨areaIndex (0,7,8),true,(101499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 124, 129, 1, 164, 163, 161],⟨areaIndex (0,1,8),true,(20163/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 125, 130, 2, 28, 4],⟨areaIndex (2,4,8),false,(622793/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(622793/1000000)⟩, ⟨areaIndex (0,1,8),true,(20163/200000)⟩, ⟨areaIndex (0,7,8),true,(101499/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(2229/12500)⟩, ⟨areaIndex (1,7,8),true,(60597/500000)⟩, ⟨areaIndex (2,4,5),false,(5467/6250)⟩,
   ⟨areaIndex (2,3,5),false,(34603/50000)⟩, ⟨areaIndex (0,2,5),true,(4994/15625)⟩, ⟨areaIndex (4,8,9),true,(14389/50000)⟩,
   ⟨areaIndex (2,4,8),true,(4957/15625)⟩, ⟨areaIndex (1,4,9),true,(85249/250000)⟩, ⟨areaIndex (1,3,4),true,(38953/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 126, 131, 3, 63, 96],⟨areaIndex (3,4,8),false,(467193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 127, 132, 4, 136, 38],⟨areaIndex (4,5,8),true,(67321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 124, 23, 136, 137, 0],⟨areaIndex (4,5,7),true,(61869/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[99, 0, 130, 133, 162, 46, 10],⟨areaIndex (0,2,7),true,(139243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[100, 1, 131, 134, 36, 17, 24],⟨areaIndex (0,7,9),true,(185791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[101, 2, 132, 135, 36, 15, 32],⟨areaIndex (1,7,9),true,(181629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 128, 130, 136, 171, 170, 7],⟨areaIndex (0,1,7),true,(1747/15625)⟩⟩, .regular ⟨.polynomial 33,[3, 159, 141],⟨areaIndex (0,2,4),true,(232243/500000)⟩⟩,
   .regular ⟨.polynomial 34,[159, 157, 6],⟨areaIndex (0,4,5),true,(160321/500000)⟩⟩, .regular ⟨.polynomial 54,[161, 4, 130],⟨areaIndex (0,4,9),true,(371791/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[159, 12, 129],⟨areaIndex (0,5,7),true,(287499/1000000)⟩⟩, .regular ⟨.polynomial 37,[153, 5, 132],⟨areaIndex (1,4,9),true,(367629/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(367629/1000000)⟩, ⟨areaIndex (0,5,7),true,(287499/1000000)⟩, ⟨areaIndex (0,4,9),true,(371791/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(160321/500000)⟩, ⟨areaIndex (0,2,4),true,(232243/500000)⟩, ⟨areaIndex (0,1,7),true,(1747/15625)⟩,
   ⟨areaIndex (1,7,9),true,(181629/1000000)⟩, ⟨areaIndex (0,7,9),true,(185791/1000000)⟩, ⟨areaIndex (0,2,7),true,(139243/500000)⟩,
   ⟨areaIndex (4,5,7),true,(61869/500000)⟩, ⟨areaIndex (4,5,8),true,(67321/500000)⟩, ⟨areaIndex (3,4,8),false,(467193/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[151, 16, 131],⟨areaIndex (1,5,7),true,(153597/500000)⟩⟩, .regular ⟨.polynomial 2,[143, 140, 10],⟨areaIndex (3,4,5),true,(154869/500000)⟩⟩,
   .regular ⟨.polynomial 3,[180, 149, 21, 26, 129],⟨areaIndex (1,2,5),true,(105109/500000)⟩⟩, .regular ⟨.polynomial 55,[22, 48, 171, 150, 130],⟨areaIndex (2,5,9),true,(4533/40000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 152, 163, 45, 85],⟨areaIndex (1,2,3),true,(76463/500000)⟩⟩, .regular ⟨.polynomial 40,[46, 1, 153, 152, 23],⟨areaIndex (2,4,9),true,(4551/40000)⟩⟩,
   .regular ⟨.polynomial 41,[177, 146, 34, 154, 81],⟨areaIndex (0,3,9),true,(8111/50000)⟩⟩, .regular ⟨.polynomial 42,[2, 147, 30, 155, 82],⟨areaIndex (1,3,9),true,(70593/500000)⟩⟩,
   .regular ⟨.polynomial 44,[155, 148, 2, 6, 88],⟨areaIndex (2,3,4),true,(63383/500000)⟩⟩, .regular ⟨.polynomial 45,[156, 147, 152, 7, 27],⟨areaIndex (4,5,8),true,(134883/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[157, 182, 13, 169, 29, 10, 137],⟨areaIndex (1,5,9),true,(240321/1000000)⟩⟩, .regular ⟨.polynomial 10,[38, 157, 150, 15, 12, 2, 28],⟨areaIndex (0,3,7),true,(128577/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(128577/1000000)⟩, ⟨areaIndex (1,5,9),true,(240321/1000000)⟩, ⟨areaIndex (4,5,8),true,(134883/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(63383/500000)⟩, ⟨areaIndex (1,3,9),true,(70593/500000)⟩, ⟨areaIndex (0,3,9),true,(8111/50000)⟩,
   ⟨areaIndex (2,4,9),true,(4551/40000)⟩, ⟨areaIndex (1,2,3),true,(76463/500000)⟩, ⟨areaIndex (2,5,9),true,(4533/40000)⟩,
   ⟨areaIndex (1,2,5),true,(105109/500000)⟩, ⟨areaIndex (3,4,5),true,(154869/500000)⟩, ⟨areaIndex (1,5,7),true,(153597/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[40, 155, 153, 31, 175, 161, 29],⟨areaIndex (0,3,8),true,(11163/62500)⟩⟩, .regular ⟨.polynomial 56,[176, 9, 33, 32, 15, 156, 30],⟨areaIndex (0,8,9),true,(15673/100000)⟩⟩,
   .regular ⟨.polynomial 13,[38, 153, 160, 171, 168, 163, 122],⟨areaIndex (1,2,7),true,(19407/100000)⟩⟩, .regular ⟨.polynomial 15,[161, 153, 149, 164, 36, 154, 123],⟨areaIndex (2,7,8),true,(16511/125000)⟩⟩,
   .regular ⟨.polynomial 57,[173, 149, 155, 16, 15, 156, 96],⟨areaIndex (1,3,7),true,(129433/1000000)⟩⟩, .regular ⟨.polynomial 50,[157, 1, 11, 153, 165, 151, 92],⟨areaIndex (7,8,9),true,(102987/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 182, 160],⟨areaIndex (0,3,4),true,(314577/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 180, 157],⟨areaIndex (0,3,5),true,(5697/15625)⟩⟩,
   .regular ⟨.polynomial 19,[183, 181, 10],⟨areaIndex (0,4,5),true,(320883/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 175, 167],⟨areaIndex (1,2,4),true,(38007/100000)⟩⟩,
   .regular ⟨.polynomial 23,[168, 6, 156],⟨areaIndex (2,4,8),true,(39761/125000)⟩⟩, .regular ⟨.polynomial 53,[157, 156, 5],⟨areaIndex (4,8,9),true,(288987/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(288987/1000000)⟩, ⟨areaIndex (2,4,8),true,(39761/125000)⟩, ⟨areaIndex (1,2,4),true,(38007/100000)⟩,
   ⟨areaIndex (0,4,5),true,(320883/1000000)⟩, ⟨areaIndex (0,3,5),true,(5697/15625)⟩, ⟨areaIndex (0,3,4),true,(314577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(102987/1000000)⟩, ⟨areaIndex (1,3,7),true,(129433/1000000)⟩, ⟨areaIndex (2,7,8),true,(16511/125000)⟩,
   ⟨areaIndex (1,2,7),true,(19407/100000)⟩, ⟨areaIndex (0,8,9),true,(15673/100000)⟩, ⟨areaIndex (0,3,8),true,(11163/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[3],⟨areaIndex (0,2,5),true,(320883/1000000)⟩⟩, .regular ⟨.polynomial 31,[23],⟨areaIndex (2,3,5),false,(345131/500000)⟩⟩,
   .regular ⟨.polynomial 32,[17],⟨areaIndex (2,4,5),false,(436617/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[149, 17, 188, 190, 32, 181, 26],⟨areaIndex (1,7,8),true,(60971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[150, 18, 189, 191, 199, 19, 177],⟨areaIndex (2,3,8),true,(8977/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[144, 171, 183, 12, 42, 16, 192],⟨areaIndex (0,7,8),true,(20543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 168, 173, 1, 208, 207, 205],⟨areaIndex (0,1,8),true,(20167/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 169, 174, 2, 22, 4],⟨areaIndex (2,4,8),false,(620851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 170, 175, 3, 107, 140],⟨areaIndex (3,4,8),false,(116723/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 171, 176, 4, 180, 31],⟨areaIndex (4,5,8),true,(27047/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 168, 18, 180, 181, 0],⟨areaIndex (4,5,7),true,(62107/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[143, 0, 174, 177, 206, 39, 10],⟨areaIndex (0,2,7),true,(14097/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(14097/50000)⟩, ⟨areaIndex (4,5,7),true,(62107/500000)⟩, ⟨areaIndex (4,5,8),true,(27047/200000)⟩,
   ⟨areaIndex (3,4,8),false,(116723/250000)⟩, ⟨areaIndex (2,4,8),false,(620851/1000000)⟩, ⟨areaIndex (0,1,8),true,(20167/200000)⟩,
   ⟨areaIndex (0,7,8),true,(20543/200000)⟩, ⟨areaIndex (2,3,8),true,(8977/50000)⟩, ⟨areaIndex (1,7,8),true,(60971/500000)⟩,
   ⟨areaIndex (2,4,5),false,(436617/500000)⟩, ⟨areaIndex (2,3,5),false,(345131/500000)⟩, ⟨areaIndex (0,2,5),true,(320883/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[144, 1, 175, 178, 31, 14, 33],⟨areaIndex (1,2,7),true,(49581/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[145, 2, 176, 179, 29, 37, 26],⟨areaIndex (1,7,9),true,(193151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 172, 174, 180, 215, 214, 7],⟨areaIndex (0,1,7),true,(111827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[6, 173, 175, 181, 32, 41, 25],⟨areaIndex (0,7,9),true,(200661/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 204, 186],⟨areaIndex (0,2,4),true,(23397/50000)⟩⟩, .regular ⟨.polynomial 34,[204, 202, 7],⟨areaIndex (0,4,5),true,(64247/200000)⟩⟩,
   .regular ⟨.polynomial 54,[206, 2, 175],⟨areaIndex (0,4,9),true,(386661/1000000)⟩⟩, .regular ⟨.polynomial 35,[204, 13, 174],⟨areaIndex (0,5,7),true,(57743/200000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 198, 190],⟨areaIndex (1,2,4),true,(96081/250000)⟩⟩, .regular ⟨.polynomial 37,[199, 7, 178],⟨areaIndex (1,4,9),true,(379151/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[197, 18, 177],⟨areaIndex (1,5,7),true,(153971/500000)⟩⟩, .regular ⟨.polynomial 2,[189, 186, 12],⟨areaIndex (3,4,5),true,(155107/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(155107/500000)⟩, ⟨areaIndex (1,5,7),true,(153971/500000)⟩, ⟨areaIndex (1,4,9),true,(379151/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(96081/250000)⟩, ⟨areaIndex (0,5,7),true,(57743/200000)⟩, ⟨areaIndex (0,4,9),true,(386661/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(64247/200000)⟩, ⟨areaIndex (0,2,4),true,(23397/50000)⟩, ⟨areaIndex (0,7,9),true,(200661/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(111827/1000000)⟩, ⟨areaIndex (1,7,9),true,(193151/1000000)⟩, ⟨areaIndex (1,2,7),true,(49581/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 3,[226, 195, 23, 3, 175],⟨areaIndex (1,2,5),true,(213101/1000000)⟩⟩, .regular ⟨.polynomial 55,[24, 43, 217, 196, 176],⟨areaIndex (2,5,9),true,(1791/15625)⟩⟩,
   .regular ⟨.polynomial 39,[5, 198, 209, 41, 131],⟨areaIndex (1,2,3),true,(155331/1000000)⟩⟩, .regular ⟨.polynomial 40,[42, 1, 199, 198, 25],⟨areaIndex (2,4,9),true,(57277/500000)⟩⟩,
   .regular ⟨.polynomial 41,[223, 192, 33, 200, 127],⟨areaIndex (0,3,9),true,(20689/125000)⟩⟩, .regular ⟨.polynomial 44,[200, 193, 1, 5, 133],⟨areaIndex (2,3,4),true,(63571/500000)⟩⟩,
   .regular ⟨.polynomial 45,[201, 192, 197, 6, 28],⟨areaIndex (4,5,8),true,(135299/1000000)⟩⟩, .regular ⟨.polynomial 58,[214, 195, 9, 203, 136],⟨areaIndex (1,3,9),true,(17937/125000)⟩⟩,
   .regular ⟨.polynomial 46,[203, 228, 14, 215, 31, 10, 183],⟨areaIndex (1,5,9),true,(122553/500000)⟩⟩, .regular ⟨.polynomial 10,[37, 203, 196, 16, 13, 3, 30],⟨areaIndex (0,3,7),true,(130703/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[39, 201, 199, 33, 221, 207, 31],⟨areaIndex (0,3,8),true,(180471/1000000)⟩⟩, .regular ⟨.polynomial 56,[222, 9, 35, 34, 16, 202, 32],⟨areaIndex (0,8,9),true,(159579/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(159579/1000000)⟩, ⟨areaIndex (0,3,8),true,(180471/1000000)⟩, ⟨areaIndex (0,3,7),true,(130703/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(122553/500000)⟩, ⟨areaIndex (1,3,9),true,(17937/125000)⟩, ⟨areaIndex (4,5,8),true,(135299/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(63571/500000)⟩, ⟨areaIndex (0,3,9),true,(20689/125000)⟩, ⟨areaIndex (2,4,9),true,(57277/500000)⟩,
   ⟨areaIndex (1,2,3),true,(155331/1000000)⟩, ⟨areaIndex (2,5,9),true,(1791/15625)⟩, ⟨areaIndex (1,2,5),true,(213101/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[206, 198, 194, 209, 37, 199, 168],⟨areaIndex (2,7,8),true,(66111/500000)⟩⟩, .regular ⟨.polynomial 57,[218, 194, 200, 15, 14, 201, 141],⟨areaIndex (1,3,7),true,(130883/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[202, 1, 10, 198, 210, 196, 137],⟨areaIndex (7,8,9),true,(20653/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 227, 205],⟨areaIndex (0,3,4),true,(316703/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 225, 202],⟨areaIndex (0,3,5),true,(366471/1000000)⟩⟩, .regular ⟨.polynomial 19,[228, 226, 10],⟨areaIndex (0,4,5),true,(321299/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[212, 5, 200],⟨areaIndex (2,4,8),true,(159111/500000)⟩⟩, .regular ⟨.polynomial 53,[201, 200, 4],⟨areaIndex (4,8,9),true,(57853/200000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (0,2,5),true,(321299/1000000)⟩⟩, .regular ⟨.polynomial 31,[21],⟨areaIndex (2,3,5),false,(344893/500000)⟩⟩,
   .regular ⟨.polynomial 32,[16],⟨areaIndex (2,4,5),false,(436429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[193, 16, 232, 234, 32, 225, 24],⟨areaIndex (1,7,8),true,(24409/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(24409/200000)⟩, ⟨areaIndex (2,4,5),false,(436429/500000)⟩, ⟨areaIndex (2,3,5),false,(344893/500000)⟩,
   ⟨areaIndex (0,2,5),true,(321299/1000000)⟩, ⟨areaIndex (4,8,9),true,(57853/200000)⟩, ⟨areaIndex (2,4,8),true,(159111/500000)⟩,
   ⟨areaIndex (0,4,5),true,(321299/1000000)⟩, ⟨areaIndex (0,3,5),true,(366471/1000000)⟩, ⟨areaIndex (0,3,4),true,(316703/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(20653/200000)⟩, ⟨areaIndex (1,3,7),true,(130883/1000000)⟩, ⟨areaIndex (2,7,8),true,(66111/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[194, 17, 233, 235, 243, 18, 221],⟨areaIndex (2,3,8),true,(179861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[188, 215, 227, 11, 42, 14, 236],⟨areaIndex (0,7,8),true,(102911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 212, 217, 1, 252, 251, 249],⟨areaIndex (0,1,8),true,(100841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 213, 218, 2, 21, 4],⟨areaIndex (2,4,8),false,(620351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 214, 219, 3, 151, 184],⟨areaIndex (3,4,8),false,(116703/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 215, 220, 4, 224, 29],⟨areaIndex (4,5,8),true,(4231/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 212, 17, 224, 225, 0],⟨areaIndex (4,5,7),true,(62169/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[187, 0, 218, 221, 250, 38, 10],⟨areaIndex (0,2,7),true,(141279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[188, 1, 219, 222, 29, 35, 31],⟨areaIndex (1,2,7),true,(201101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[189, 2, 220, 223, 25, 35, 24],⟨areaIndex (1,7,9),true,(98663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 216, 218, 224, 259, 258, 7],⟨areaIndex (0,1,7),true,(13979/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[6, 217, 219, 225, 30, 40, 23],⟨areaIndex (0,7,9),true,(206001/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(206001/1000000)⟩, ⟨areaIndex (0,1,7),true,(13979/125000)⟩, ⟨areaIndex (1,7,9),true,(98663/500000)⟩,
   ⟨areaIndex (1,2,7),true,(201101/1000000)⟩, ⟨areaIndex (0,2,7),true,(141279/500000)⟩, ⟨areaIndex (4,5,7),true,(62169/500000)⟩,
   ⟨areaIndex (4,5,8),true,(4231/31250)⟩, ⟨areaIndex (3,4,8),false,(116703/250000)⟩, ⟨areaIndex (2,4,8),false,(620351/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(100841/1000000)⟩, ⟨areaIndex (0,7,8),true,(102911/1000000)⟩, ⟨areaIndex (2,3,8),true,(179861/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[4, 248, 230],⟨areaIndex (0,2,4),true,(234279/500000)⟩⟩, .regular ⟨.polynomial 34,[248, 246, 7],⟨areaIndex (0,4,5),true,(20087/62500)⟩⟩,
   .regular ⟨.polynomial 54,[250, 2, 219],⟨areaIndex (0,4,9),true,(392001/1000000)⟩⟩, .regular ⟨.polynomial 35,[248, 13, 218],⟨areaIndex (0,5,7),true,(288911/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 242, 234],⟨areaIndex (1,2,4),true,(387101/1000000)⟩⟩, .regular ⟨.polynomial 37,[243, 7, 222],⟨areaIndex (1,4,9),true,(191663/500000)⟩⟩,
   .regular ⟨.polynomial 38,[241, 18, 221],⟨areaIndex (1,5,7),true,(61609/200000)⟩⟩, .regular ⟨.polynomial 2,[233, 230, 12],⟨areaIndex (3,4,5),true,(155169/500000)⟩⟩,
   .regular ⟨.polynomial 3,[270, 239, 23, 3, 219],⟨areaIndex (1,2,5),true,(107147/500000)⟩⟩, .regular ⟨.polynomial 55,[24, 41, 261, 240, 220],⟨areaIndex (2,5,9),true,(57481/500000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 242, 253, 40, 175],⟨areaIndex (1,2,3),true,(156289/1000000)⟩⟩, .regular ⟨.polynomial 40,[41, 1, 243, 242, 25],⟨areaIndex (2,4,9),true,(57379/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(57379/500000)⟩, ⟨areaIndex (1,2,3),true,(156289/1000000)⟩, ⟨areaIndex (2,5,9),true,(57481/500000)⟩,
   ⟨areaIndex (1,2,5),true,(107147/500000)⟩, ⟨areaIndex (3,4,5),true,(155169/500000)⟩, ⟨areaIndex (1,5,7),true,(61609/200000)⟩,
   ⟨areaIndex (1,4,9),true,(191663/500000)⟩, ⟨areaIndex (1,2,4),true,(387101/1000000)⟩, ⟨areaIndex (0,5,7),true,(288911/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(392001/1000000)⟩, ⟨areaIndex (0,4,5),true,(20087/62500)⟩, ⟨areaIndex (0,2,4),true,(234279/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[267, 236, 32, 244, 171],⟨areaIndex (0,3,9),true,(83079/500000)⟩⟩, .regular ⟨.polynomial 44,[244, 237, 1, 5, 177],⟨areaIndex (2,3,4),true,(3181/25000)⟩⟩,
   .regular ⟨.polynomial 45,[245, 236, 241, 6, 28],⟨areaIndex (4,5,8),true,(135409/1000000)⟩⟩, .regular ⟨.polynomial 58,[258, 239, 9, 247, 180],⟨areaIndex (1,3,9),true,(28953/200000)⟩⟩,
   .regular ⟨.polynomial 46,[247, 272, 14, 259, 31, 10, 227],⟨areaIndex (1,5,9),true,(246823/1000000)⟩⟩, .regular ⟨.polynomial 10,[36, 247, 240, 16, 13, 3, 30],⟨areaIndex (0,3,7),true,(26217/200000)⟩⟩,
   .regular ⟨.polynomial 11,[38, 245, 243, 33, 265, 251, 31],⟨areaIndex (0,3,8),true,(45227/250000)⟩⟩, .regular ⟨.polynomial 56,[266, 9, 35, 34, 16, 246, 32],⟨areaIndex (0,8,9),true,(160493/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[250, 242, 238, 253, 37, 243, 212],⟨areaIndex (2,7,8),true,(33061/250000)⟩⟩, .regular ⟨.polynomial 57,[262, 238, 244, 15, 14, 245, 185],⟨areaIndex (1,3,7),true,(32847/250000)⟩⟩,
   .regular ⟨.polynomial 50,[246, 1, 10, 242, 254, 240, 181],⟨areaIndex (7,8,9),true,(103333/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 271, 249],⟨areaIndex (0,3,4),true,(63417/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(63417/200000)⟩, ⟨areaIndex (7,8,9),true,(103333/1000000)⟩, ⟨areaIndex (1,3,7),true,(32847/250000)⟩,
   ⟨areaIndex (2,7,8),true,(33061/250000)⟩, ⟨areaIndex (0,8,9),true,(160493/1000000)⟩, ⟨areaIndex (0,3,8),true,(45227/250000)⟩,
   ⟨areaIndex (0,3,7),true,(26217/200000)⟩, ⟨areaIndex (1,5,9),true,(246823/1000000)⟩, ⟨areaIndex (1,3,9),true,(28953/200000)⟩,
   ⟨areaIndex (4,5,8),true,(135409/1000000)⟩, ⟨areaIndex (2,3,4),true,(3181/25000)⟩, ⟨areaIndex (0,3,9),true,(83079/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[5, 269, 246],⟨areaIndex (0,3,5),true,(91727/250000)⟩⟩, .regular ⟨.polynomial 19,[272, 270, 10],⟨areaIndex (0,4,5),true,(321409/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[256, 5, 244],⟨areaIndex (2,4,8),true,(79561/250000)⟩⟩, .regular ⟨.polynomial 53,[245, 244, 4],⟨areaIndex (4,8,9),true,(289333/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (0,2,5),true,(321409/1000000)⟩⟩, .regular ⟨.polynomial 31,[21],⟨areaIndex (2,3,5),false,(344831/500000)⟩⟩,
   .regular ⟨.polynomial 32,[16],⟨areaIndex (2,4,5),false,(21819/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[237, 16, 276, 278, 32, 269, 24],⟨areaIndex (1,7,8),true,(122061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[238, 17, 277, 279, 287, 18, 265],⟨areaIndex (2,3,8),true,(35989/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[232, 259, 271, 11, 42, 14, 280],⟨areaIndex (0,7,8),true,(102957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 256, 261, 1, 296, 295, 293],⟨areaIndex (0,1,8),true,(50421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 257, 262, 2, 21, 4],⟨areaIndex (2,4,8),false,(620221/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(620221/1000000)⟩, ⟨areaIndex (0,1,8),true,(50421/500000)⟩, ⟨areaIndex (0,7,8),true,(102957/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(35989/200000)⟩, ⟨areaIndex (1,7,8),true,(122061/1000000)⟩, ⟨areaIndex (2,4,5),false,(21819/25000)⟩,
   ⟨areaIndex (2,3,5),false,(344831/500000)⟩, ⟨areaIndex (0,2,5),true,(321409/1000000)⟩, ⟨areaIndex (4,8,9),true,(289333/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(79561/250000)⟩, ⟨areaIndex (0,4,5),true,(321409/1000000)⟩, ⟨areaIndex (0,3,5),true,(91727/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 258, 263, 3, 195, 228],⟨areaIndex (3,4,8),false,(58349/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 259, 264, 4, 268, 29],⟨areaIndex (4,5,8),true,(135433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[2, 256, 17, 268, 269, 0],⟨areaIndex (4,5,7),true,(12437/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[231, 0, 262, 265, 294, 38, 10],⟨areaIndex (0,2,7),true,(141337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[232, 1, 263, 266, 29, 35, 31],⟨areaIndex (1,2,7),true,(101193/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[233, 2, 264, 267, 25, 35, 24],⟨areaIndex (1,7,9),true,(19913/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 260, 262, 268, 303, 302, 7],⟨areaIndex (0,1,7),true,(111833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[6, 261, 263, 269, 30, 40, 23],⟨areaIndex (0,7,9),true,(41549/200000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 292, 274],⟨areaIndex (0,2,4),true,(234337/500000)⟩⟩, .regular ⟨.polynomial 34,[292, 290, 7],⟨areaIndex (0,4,5),true,(321433/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[294, 2, 263],⟨areaIndex (0,4,9),true,(78749/200000)⟩⟩, .regular ⟨.polynomial 35,[292, 13, 262],⟨areaIndex (0,5,7),true,(288957/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(288957/1000000)⟩, ⟨areaIndex (0,4,9),true,(78749/200000)⟩, ⟨areaIndex (0,4,5),true,(321433/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(234337/500000)⟩, ⟨areaIndex (0,7,9),true,(41549/200000)⟩, ⟨areaIndex (0,1,7),true,(111833/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(19913/100000)⟩, ⟨areaIndex (1,2,7),true,(101193/500000)⟩, ⟨areaIndex (0,2,7),true,(141337/500000)⟩,
   ⟨areaIndex (4,5,7),true,(12437/100000)⟩, ⟨areaIndex (4,5,8),true,(135433/1000000)⟩, ⟨areaIndex (3,4,8),false,(58349/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[7, 286, 278],⟨areaIndex (1,2,4),true,(194193/500000)⟩⟩, .regular ⟨.polynomial 37,[287, 7, 266],⟨areaIndex (1,4,9),true,(38513/100000)⟩⟩,
   .regular ⟨.polynomial 38,[285, 18, 265],⟨areaIndex (1,5,7),true,(308061/1000000)⟩⟩, .regular ⟨.polynomial 2,[277, 274, 12],⟨areaIndex (3,4,5),true,(31037/100000)⟩⟩,
   .regular ⟨.polynomial 3,[314, 283, 23, 3, 263],⟨areaIndex (1,2,5),true,(214811/1000000)⟩⟩, .regular ⟨.polynomial 55,[24, 41, 305, 284, 264],⟨areaIndex (2,5,9),true,(2301/20000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 286, 297, 40, 219],⟨areaIndex (1,2,3),true,(156709/1000000)⟩⟩, .regular ⟨.polynomial 40,[41, 1, 287, 286, 25],⟨areaIndex (2,4,9),true,(114811/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[311, 280, 32, 288, 215],⟨areaIndex (0,3,9),true,(83137/500000)⟩⟩, .regular ⟨.polynomial 43,[290, 281, 289, 5, 216],⟨areaIndex (3,5,9),true,(110581/500000)⟩⟩,
   .regular ⟨.polynomial 44,[289, 282, 2, 6, 222],⟨areaIndex (2,3,4),true,(63633/500000)⟩⟩, .regular ⟨.polynomial 45,[290, 281, 286, 7, 29],⟨areaIndex (4,5,8),true,(135437/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(135437/1000000)⟩, ⟨areaIndex (2,3,4),true,(63633/500000)⟩, ⟨areaIndex (3,5,9),true,(110581/500000)⟩,
   ⟨areaIndex (0,3,9),true,(83137/500000)⟩, ⟨areaIndex (2,4,9),true,(114811/1000000)⟩, ⟨areaIndex (1,2,3),true,(156709/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(2301/20000)⟩, ⟨areaIndex (1,2,5),true,(214811/1000000)⟩, ⟨areaIndex (3,4,5),true,(31037/100000)⟩,
   ⟨areaIndex (1,5,7),true,(308061/1000000)⟩, ⟨areaIndex (1,4,9),true,(38513/100000)⟩, ⟨areaIndex (1,2,4),true,(194193/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 58,[303, 284, 10, 292, 225],⟨areaIndex (1,3,9),true,(72657/500000)⟩⟩, .regular ⟨.polynomial 46,[292, 317, 15, 304, 32, 11, 272],⟨areaIndex (1,5,9),true,(247533/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 292, 285, 17, 14, 3, 31],⟨areaIndex (0,3,7),true,(65587/500000)⟩⟩, .regular ⟨.polynomial 11,[39, 290, 288, 34, 310, 296, 32],⟨areaIndex (0,3,8),true,(45251/250000)⟩⟩,
   .regular ⟨.polynomial 56,[311, 10, 36, 35, 17, 291, 33],⟨areaIndex (0,8,9),true,(2512/15625)⟩⟩, .regular ⟨.polynomial 15,[295, 287, 283, 298, 38, 288, 257],⟨areaIndex (2,7,8),true,(132247/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[307, 283, 289, 16, 15, 290, 230],⟨areaIndex (1,3,7),true,(131603/1000000)⟩⟩, .regular ⟨.polynomial 50,[291, 1, 11, 287, 299, 285, 226],⟨areaIndex (7,8,9),true,(2067/20000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 316, 294],⟨areaIndex (0,3,4),true,(158587/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 314, 291],⟨areaIndex (0,3,5),true,(91751/250000)⟩⟩,
   .regular ⟨.polynomial 19,[317, 315, 10],⟨areaIndex (0,4,5),true,(321437/1000000)⟩⟩, .regular ⟨.polynomial 23,[301, 5, 289],⟨areaIndex (2,4,8),true,(318247/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(318247/1000000)⟩, ⟨areaIndex (0,4,5),true,(321437/1000000)⟩, ⟨areaIndex (0,3,5),true,(91751/250000)⟩,
   ⟨areaIndex (0,3,4),true,(158587/500000)⟩, ⟨areaIndex (7,8,9),true,(2067/20000)⟩, ⟨areaIndex (1,3,7),true,(131603/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(132247/1000000)⟩, ⟨areaIndex (0,8,9),true,(2512/15625)⟩, ⟨areaIndex (0,3,8),true,(45251/250000)⟩,
   ⟨areaIndex (0,3,7),true,(65587/500000)⟩, ⟨areaIndex (1,5,9),true,(247533/1000000)⟩, ⟨areaIndex (1,3,9),true,(72657/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[299, 6, 287],⟨areaIndex (2,5,7),true,(318247/1000000)⟩⟩, .regular ⟨.polynomial 53,[291, 290, 5],⟨areaIndex (4,8,9),true,(5787/20000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (0,2,5),true,(321437/1000000)⟩⟩, .regular ⟨.polynomial 31,[23],⟨areaIndex (2,3,5),false,(68963/100000)⟩⟩,
   .regular ⟨.polynomial 32,[17],⟨areaIndex (2,4,5),false,(436367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[283, 17, 322, 324, 34, 315, 26],⟨areaIndex (1,7,8),true,(7629/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[284, 18, 323, 325, 333, 19, 311],⟨areaIndex (2,3,8),true,(179967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[278, 305, 317, 12, 44, 15, 326],⟨areaIndex (0,7,8),true,(102967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[4, 302, 307, 1, 342, 341, 339],⟨areaIndex (0,1,8),true,(100843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 303, 308, 2, 22, 4],⟨areaIndex (2,4,8),false,(620187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[6, 304, 309, 3, 241, 274],⟨areaIndex (3,4,8),false,(233393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 305, 310, 4, 314, 31],⟨areaIndex (4,5,8),true,(33861/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(33861/250000)⟩, ⟨areaIndex (3,4,8),false,(233393/500000)⟩, ⟨areaIndex (2,4,8),false,(620187/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(100843/1000000)⟩, ⟨areaIndex (0,7,8),true,(102967/1000000)⟩, ⟨areaIndex (2,3,8),true,(179967/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(7629/62500)⟩, ⟨areaIndex (2,4,5),false,(436367/500000)⟩, ⟨areaIndex (2,3,5),false,(68963/100000)⟩,
   ⟨areaIndex (0,2,5),true,(321437/1000000)⟩, ⟨areaIndex (4,8,9),true,(5787/20000)⟩, ⟨areaIndex (2,5,7),true,(318247/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 45, 11, 314, 316, 308, 26],⟨areaIndex (3,7,9),true,(106657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[3, 303, 19, 315, 316, 1],⟨areaIndex (4,5,7),true,(124379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[278, 0, 309, 312, 341, 41, 11],⟨areaIndex (0,2,7),true,(282697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[279, 1, 310, 313, 32, 38, 34],⟨areaIndex (1,2,7),true,(2537/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[280, 2, 311, 314, 27, 38, 26],⟨areaIndex (1,7,9),true,(39981/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[6, 307, 309, 315, 350, 349, 8],⟨areaIndex (0,1,7),true,(55917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[7, 308, 310, 316, 33, 43, 25],⟨areaIndex (0,7,9),true,(104141/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 339, 321],⟨areaIndex (0,2,4),true,(468697/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[339, 337, 8],⟨areaIndex (0,4,5),true,(80361/250000)⟩⟩, .regular ⟨.polynomial 54,[341, 2, 310],⟨areaIndex (0,4,9),true,(197141/500000)⟩⟩,
   .regular ⟨.polynomial 35,[339, 14, 309],⟨areaIndex (0,5,7),true,(288967/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 333, 325],⟨areaIndex (1,2,4),true,(2431/6250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(2431/6250)⟩, ⟨areaIndex (0,5,7),true,(288967/1000000)⟩, ⟨areaIndex (0,4,9),true,(197141/500000)⟩,
   ⟨areaIndex (0,4,5),true,(80361/250000)⟩, ⟨areaIndex (0,2,4),true,(468697/1000000)⟩, ⟨areaIndex (0,7,9),true,(104141/500000)⟩,
   ⟨areaIndex (0,1,7),true,(55917/500000)⟩, ⟨areaIndex (1,7,9),true,(39981/200000)⟩, ⟨areaIndex (1,2,7),true,(2537/12500)⟩,
   ⟨areaIndex (0,2,7),true,(282697/1000000)⟩, ⟨areaIndex (4,5,7),true,(124379/1000000)⟩, ⟨areaIndex (3,7,9),true,(106657/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[334, 7, 313],⟨areaIndex (1,4,9),true,(77181/200000)⟩⟩, .regular ⟨.polynomial 38,[332, 19, 312],⟨areaIndex (1,5,7),true,(9627/31250)⟩⟩,
   .regular ⟨.polynomial 2,[324, 321, 12],⟨areaIndex (3,4,5),true,(310379/1000000)⟩⟩, .regular ⟨.polynomial 3,[361, 330, 24, 3, 310],⟨areaIndex (1,2,5),true,(26879/125000)⟩⟩,
   .regular ⟨.polynomial 55,[25, 44, 352, 331, 311],⟨areaIndex (2,5,9),true,(115073/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 333, 344, 42, 266],⟨areaIndex (1,2,3),true,(39223/250000)⟩⟩,
   .regular ⟨.polynomial 40,[43, 1, 334, 333, 26],⟨areaIndex (2,4,9),true,(4593/40000)⟩⟩, .regular ⟨.polynomial 41,[358, 327, 34, 335, 262],⟨areaIndex (0,3,9),true,(166301/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[337, 328, 336, 5, 263],⟨areaIndex (3,5,9),true,(44233/200000)⟩⟩, .regular ⟨.polynomial 44,[336, 329, 2, 6, 269],⟨areaIndex (2,3,4),true,(15909/125000)⟩⟩,
   .regular ⟨.polynomial 45,[337, 328, 333, 7, 30],⟨areaIndex (4,5,8),true,(27089/200000)⟩⟩, .regular ⟨.polynomial 58,[350, 331, 10, 339, 272],⟨areaIndex (1,3,9),true,(145549/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(145549/1000000)⟩, ⟨areaIndex (4,5,8),true,(27089/200000)⟩, ⟨areaIndex (2,3,4),true,(15909/125000)⟩,
   ⟨areaIndex (3,5,9),true,(44233/200000)⟩, ⟨areaIndex (0,3,9),true,(166301/1000000)⟩, ⟨areaIndex (2,4,9),true,(4593/40000)⟩,
   ⟨areaIndex (1,2,3),true,(39223/250000)⟩, ⟨areaIndex (2,5,9),true,(115073/1000000)⟩, ⟨areaIndex (1,2,5),true,(26879/125000)⟩,
   ⟨areaIndex (3,4,5),true,(310379/1000000)⟩, ⟨areaIndex (1,5,7),true,(9627/31250)⟩, ⟨areaIndex (1,4,9),true,(77181/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[339, 364, 15, 351, 33, 11, 319],⟨areaIndex (1,5,9),true,(247829/1000000)⟩⟩, .regular ⟨.polynomial 10,[39, 339, 332, 17, 14, 3, 32],⟨areaIndex (0,3,7),true,(65597/500000)⟩⟩,
   .regular ⟨.polynomial 11,[41, 337, 335, 35, 357, 343, 33],⟨areaIndex (0,3,8),true,(45257/250000)⟩⟩, .regular ⟨.polynomial 56,[358, 10, 37, 36, 17, 338, 34],⟨areaIndex (0,8,9),true,(10053/62500)⟩⟩,
   .regular ⟨.polynomial 15,[342, 334, 330, 345, 40, 335, 304],⟨areaIndex (2,7,8),true,(16531/125000)⟩⟩, .regular ⟨.polynomial 59,[374, 6, 354, 360, 372, 338, 320],⟨areaIndex (1,4,8),true,(48597/500000)⟩⟩,
   .regular ⟨.polynomial 57,[355, 331, 337, 17, 16, 338, 278],⟨areaIndex (1,3,7),true,(26339/200000)⟩⟩, .regular ⟨.polynomial 50,[339, 2, 12, 335, 347, 333, 274],⟨areaIndex (7,8,9),true,(20671/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 364, 342],⟨areaIndex (0,3,4),true,(158597/500000)⟩⟩, .regular ⟨.polynomial 18,[6, 362, 339],⟨areaIndex (0,3,5),true,(91757/250000)⟩⟩,
   .regular ⟨.polynomial 19,[365, 363, 11],⟨areaIndex (0,4,5),true,(64289/200000)⟩⟩, .regular ⟨.polynomial 23,[349, 6, 337],⟨areaIndex (2,4,8),true,(39781/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(39781/125000)⟩, ⟨areaIndex (0,4,5),true,(64289/200000)⟩, ⟨areaIndex (0,3,5),true,(91757/250000)⟩,
   ⟨areaIndex (0,3,4),true,(158597/500000)⟩, ⟨areaIndex (7,8,9),true,(20671/200000)⟩, ⟨areaIndex (1,3,7),true,(26339/200000)⟩,
   ⟨areaIndex (1,4,8),true,(48597/500000)⟩, ⟨areaIndex (2,7,8),true,(16531/125000)⟩, ⟨areaIndex (0,8,9),true,(10053/62500)⟩,
   ⟨areaIndex (0,3,8),true,(45257/250000)⟩, ⟨areaIndex (0,3,7),true,(65597/500000)⟩, ⟨areaIndex (1,5,9),true,(247829/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 24,[347, 7, 335],⟨areaIndex (2,5,7),true,(39781/125000)⟩⟩, .regular ⟨.polynomial 53,[339, 338, 5],⟨areaIndex (4,8,9),true,(57871/200000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (0,2,5),true,(64289/200000)⟩⟩, .regular ⟨.polynomial 31,[24],⟨areaIndex (2,3,5),false,(689621/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18],⟨areaIndex (2,4,5),false,(109091/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[331, 18, 370, 372, 35, 363, 27],⟨areaIndex (1,7,8),true,(24413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[332, 19, 371, 373, 381, 20, 359],⟨areaIndex (2,3,8),true,(44993/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[326, 353, 365, 12, 46, 16, 374],⟨areaIndex (0,7,8),true,(102969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[4, 350, 355, 1, 22, 3],⟨areaIndex (2,4,8),false,(620179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[5, 351, 356, 2, 288, 321],⟨areaIndex (3,4,8),false,(93357/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[6, 352, 357, 3, 361, 31],⟨areaIndex (4,5,8),true,(135447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[7, 353, 358, 4, 361, 357, 320],⟨areaIndex (4,7,8),false,(132301/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(132301/500000)⟩, ⟨areaIndex (4,5,8),true,(135447/1000000)⟩, ⟨areaIndex (3,4,8),false,(93357/200000)⟩,
   ⟨areaIndex (2,4,8),false,(620179/1000000)⟩, ⟨areaIndex (0,7,8),true,(102969/1000000)⟩, ⟨areaIndex (2,3,8),true,(44993/250000)⟩,
   ⟨areaIndex (1,7,8),true,(24413/200000)⟩, ⟨areaIndex (2,4,5),false,(109091/125000)⟩, ⟨areaIndex (2,3,5),false,(689621/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(64289/200000)⟩, ⟨areaIndex (4,8,9),true,(57871/200000)⟩, ⟨areaIndex (2,5,7),true,(39781/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,5, false⟩,[7, 46, 11, 362, 342, 338],⟨areaIndex (0,5,7),false,(346613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 2, 360, 13, 365, 357, 28],⟨areaIndex (3,8,9),true,(17467/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[5, 352, 21, 364, 365, 3],⟨areaIndex (4,5,7),true,(124381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[327, 0, 358, 361, 390, 43, 12],⟨areaIndex (0,2,7),true,(141351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[328, 1, 359, 362, 34, 40, 36],⟨areaIndex (1,2,7),true,(203211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[329, 2, 360, 363, 29, 40, 28],⟨areaIndex (1,7,9),true,(50059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[8, 356, 358, 364, 34, 44, 26],⟨areaIndex (0,7,9),true,(104221/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 387, 369],⟨areaIndex (0,2,4),true,(234351/500000)⟩⟩,
   .regular ⟨.polynomial 34,[387, 385, 9],⟨areaIndex (0,4,5),true,(321447/1000000)⟩⟩, .regular ⟨.polynomial 54,[389, 2, 358],⟨areaIndex (0,4,9),true,(197221/500000)⟩⟩,
   .regular ⟨.polynomial 35,[387, 14, 357],⟨areaIndex (0,5,7),true,(288969/1000000)⟩⟩, .regular ⟨.polynomial 0,[6, 381, 373],⟨areaIndex (1,2,4),true,(389211/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(389211/1000000)⟩, ⟨areaIndex (0,5,7),true,(288969/1000000)⟩, ⟨areaIndex (0,4,9),true,(197221/500000)⟩,
   ⟨areaIndex (0,4,5),true,(321447/1000000)⟩, ⟨areaIndex (0,2,4),true,(234351/500000)⟩, ⟨areaIndex (0,7,9),true,(104221/500000)⟩,
   ⟨areaIndex (1,7,9),true,(50059/250000)⟩, ⟨areaIndex (1,2,7),true,(203211/1000000)⟩, ⟨areaIndex (0,2,7),true,(141351/500000)⟩,
   ⟨areaIndex (4,5,7),true,(124381/1000000)⟩, ⟨areaIndex (3,8,9),true,(17467/125000)⟩, ⟨areaIndex (0,5,7),false,(346613/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[30, 379, 13],⟨areaIndex (1,4,5),true,(325641/1000000)⟩⟩, .regular ⟨.polynomial 37,[383, 7, 362],⟨areaIndex (1,4,9),true,(96559/250000)⟩⟩,
   .regular ⟨.polynomial 38,[381, 20, 361],⟨areaIndex (1,5,7),true,(61613/200000)⟩⟩, .regular ⟨.polynomial 2,[373, 370, 12],⟨areaIndex (3,4,5),true,(310381/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[410, 379, 25, 4, 359],⟨areaIndex (1,2,5),true,(26891/125000)⟩⟩, .regular ⟨.polynomial 55,[26, 46, 401, 380, 360],⟨areaIndex (2,5,9),true,(2877/25000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 382, 393, 44, 315],⟨areaIndex (1,2,3),true,(15697/100000)⟩⟩, .regular ⟨.polynomial 40,[45, 1, 383, 382, 27],⟨areaIndex (2,4,9),true,(28707/250000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 317, 46, 2, 383],⟨areaIndex (2,3,9),false,(56593/200000)⟩⟩, .regular ⟨.polynomial 41,[408, 377, 36, 385, 312],⟨areaIndex (0,3,9),true,(166307/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[387, 378, 386, 6, 313],⟨areaIndex (3,5,9),true,(110583/500000)⟩⟩, .regular ⟨.polynomial 44,[386, 379, 3, 7, 319],⟨areaIndex (2,3,4),true,(63637/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(63637/500000)⟩, ⟨areaIndex (3,5,9),true,(110583/500000)⟩, ⟨areaIndex (0,3,9),true,(166307/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(56593/200000)⟩, ⟨areaIndex (2,4,9),true,(28707/250000)⟩, ⟨areaIndex (1,2,3),true,(15697/100000)⟩,
   ⟨areaIndex (2,5,9),true,(2877/25000)⟩, ⟨areaIndex (1,2,5),true,(26891/125000)⟩, ⟨areaIndex (3,4,5),true,(310381/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(61613/200000)⟩, ⟨areaIndex (1,4,9),true,(96559/250000)⟩, ⟨areaIndex (1,4,5),true,(325641/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 44,[315, 320, 4, 8, 387],⟨areaIndex (3,4,9),false,(9241/31250)⟩⟩, .regular ⟨.polynomial 58,[400, 381, 11, 389, 322],⟨areaIndex (1,3,9),true,(2913/20000)⟩⟩,
   .regular ⟨.polynomial 46,[389, 414, 17, 401, 35, 12, 369],⟨areaIndex (1,5,9),true,(247953/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 389, 382, 19, 16, 3, 34],⟨areaIndex (0,3,7),true,(131199/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[43, 387, 385, 37, 407, 393, 35],⟨areaIndex (0,3,8),true,(90517/500000)⟩⟩, .regular ⟨.polynomial 56,[408, 11, 39, 38, 19, 388, 36],⟨areaIndex (0,8,9),true,(160871/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[393, 77, 12, 388, 10, 385, 326],⟨areaIndex (2,3,7),true,(303/2500)⟩⟩, .regular ⟨.polynomial 57,[404, 380, 386, 17, 16, 387, 327],⟨areaIndex (1,3,7),true,(26347/200000)⟩⟩,
   .regular ⟨.polynomial 49,[388, 43, 12, 387, 396, 29, 323],⟨areaIndex (5,7,9),true,(169423/1000000)⟩⟩, .regular ⟨.polynomial 50,[389, 52, 13, 385, 397, 383, 324],⟨areaIndex (7,8,9),true,(25839/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 414, 392],⟨areaIndex (0,3,4),true,(317199/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 412, 389],⟨areaIndex (0,3,5),true,(183517/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(183517/500000)⟩, ⟨areaIndex (0,3,4),true,(317199/1000000)⟩, ⟨areaIndex (7,8,9),true,(25839/250000)⟩,
   ⟨areaIndex (5,7,9),true,(169423/1000000)⟩, ⟨areaIndex (1,3,7),true,(26347/200000)⟩, ⟨areaIndex (2,3,7),true,(303/2500)⟩,
   ⟨areaIndex (0,8,9),true,(160871/1000000)⟩, ⟨areaIndex (0,3,8),true,(90517/500000)⟩, ⟨areaIndex (0,3,7),true,(131199/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(247953/1000000)⟩, ⟨areaIndex (1,3,9),true,(2913/20000)⟩, ⟨areaIndex (3,4,9),false,(9241/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 62,[33, 385, 3],⟨areaIndex (4,5,9),true,(96701/250000)⟩⟩, .regular ⟨.polynomial 53,[387, 386, 3],⟨areaIndex (4,8,9),true,(72339/250000)⟩⟩,
   .regular ⟨.polynomial 63,[1],⟨areaIndex (2,5,9),false,(153299/250000)⟩⟩, .regular ⟨.polynomial 28,[23],⟨areaIndex (3,5,9),false,(142439/250000)⟩⟩,
   .regular ⟨.polynomial 30,[31],⟨areaIndex (0,2,5),true,(321447/1000000)⟩⟩, .regular ⟨.polynomial 31,[25],⟨areaIndex (2,3,5),false,(689619/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18],⟨areaIndex (2,4,5),false,(436363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[381, 44, 420, 422, 430, 19, 408],⟨areaIndex (2,3,8),true,(89987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[382, 45, 421, 423, 428, 24, 26],⟨areaIndex (2,8,9),true,(49131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[376, 403, 415, 13, 96, 16, 424],⟨areaIndex (0,7,8),true,(10297/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[4, 400, 405, 2, 433, 385],⟨areaIndex (0,3,8),false,(611733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, true⟩,[5, 401, 406, 3, 39, 12, 385],⟨areaIndex (0,4,8),false,(460651/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(460651/1000000)⟩, ⟨areaIndex (0,3,8),false,(611733/1000000)⟩, ⟨areaIndex (0,7,8),true,(10297/100000)⟩,
   ⟨areaIndex (2,8,9),true,(49131/500000)⟩, ⟨areaIndex (2,3,8),true,(89987/500000)⟩, ⟨areaIndex (2,4,5),false,(436363/500000)⟩,
   ⟨areaIndex (2,3,5),false,(689619/1000000)⟩, ⟨areaIndex (0,2,5),true,(321447/1000000)⟩, ⟨areaIndex (3,5,9),false,(142439/250000)⟩,
   ⟨areaIndex (2,5,9),false,(153299/250000)⟩, ⟨areaIndex (4,8,9),true,(72339/250000)⟩, ⟨areaIndex (4,5,9),true,(96701/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[6, 402, 407, 4, 6],⟨areaIndex (2,3,8),false,(503619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 403, 408, 5, 25, 6],⟨areaIndex (2,4,8),false,(38761/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 404, 409, 6, 341, 374],⟨areaIndex (3,4,8),false,(14587/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[9, 405, 410, 7, 30, 11],⟨areaIndex (3,8,9),false,(90849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[10, 406, 411, 8, 349, 408, 348],⟨areaIndex (4,8,9),false,(15089/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[10, 50, 64, 415, 396, 44],⟨areaIndex (0,4,7),false,(13497/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[11, 51, 65, 416, 388, 41],⟨areaIndex (1,4,7),false,(23473/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, false⟩,[12, 56, 414, 67, 397, 393],⟨areaIndex (0,5,8),false,(246483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 57, 415, 68, 353, 17],⟨areaIndex (2,8,9),false,(485293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[14, 58, 416, 69, 15, 41],⟨areaIndex (3,5,8),false,(331581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[15, 59, 417, 70, 15],⟨areaIndex (4,5,8),false,(230739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,8, false⟩,[9, 409, 78, 421, 9],⟨areaIndex (2,7,8),false,(6784/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(6784/15625)⟩, ⟨areaIndex (4,5,8),false,(230739/500000)⟩, ⟨areaIndex (3,5,8),false,(331581/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(485293/1000000)⟩, ⟨areaIndex (0,5,8),false,(246483/500000)⟩, ⟨areaIndex (1,4,7),false,(23473/62500)⟩,
   ⟨areaIndex (0,4,7),false,(13497/31250)⟩, ⟨areaIndex (4,8,9),false,(15089/25000)⟩, ⟨areaIndex (3,8,9),false,(90849/200000)⟩,
   ⟨areaIndex (3,4,8),false,(14587/31250)⟩, ⟨areaIndex (2,4,8),false,(38761/62500)⟩, ⟨areaIndex (2,3,8),false,(503619/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[10, 410, 79, 422, 357, 3],⟨areaIndex (2,7,9),false,(374287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, false⟩,[11, 411, 80, 423, 426, 385, 415],⟨areaIndex (3,5,7),false,(331393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,8,9, true⟩,[12, 412, 81, 424, 17, 9],⟨areaIndex (7,8,9),false,(407809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[387, 60, 418, 421, 450, 55, 22],⟨areaIndex (0,2,7),true,(282703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[388, 61, 419, 422, 45, 52, 47],⟨areaIndex (1,2,7),true,(5083/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[389, 62, 420, 423, 39, 51, 38],⟨areaIndex (1,7,9),true,(100189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[390, 63, 421, 424, 430, 46, 48],⟨areaIndex (2,7,9),true,(12501/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[16, 417, 419, 425, 45, 57, 37],⟨areaIndex (0,7,9),true,(208489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,3, true⟩,[17, 418, 420, 426, 359, 19],⟨areaIndex (2,3,7),false,(90977/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,4, true⟩,[18, 419, 421, 427, 45, 19],⟨areaIndex (2,4,7),false,(347697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[19, 420, 422, 428, 19],⟨areaIndex (3,4,7),false,(17549/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,8, false⟩,[20, 421, 423, 429, 20],⟨areaIndex (3,7,8),false,(17549/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(17549/62500)⟩, ⟨areaIndex (3,4,7),false,(17549/62500)⟩, ⟨areaIndex (2,4,7),false,(347697/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(90977/250000)⟩, ⟨areaIndex (0,7,9),true,(208489/1000000)⟩, ⟨areaIndex (2,7,9),true,(12501/125000)⟩,
   ⟨areaIndex (1,7,9),true,(100189/500000)⟩, ⟨areaIndex (1,2,7),true,(5083/25000)⟩, ⟨areaIndex (0,2,7),true,(282703/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(407809/1000000)⟩, ⟨areaIndex (3,5,7),false,(331393/1000000)⟩, ⟨areaIndex (2,7,9),false,(374287/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,3,9, false⟩,[21, 422, 424, 430, 47, 20],⟨areaIndex (3,7,9),false,(166079/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,9, false⟩,[22, 423, 425, 431, 429, 20],⟨areaIndex (4,7,9),false,(34453/100000)⟩⟩,
   .regular ⟨.polynomial 64,[31, 424],⟨areaIndex (5,7,8),false,(68219/250000)⟩⟩, .regular ⟨.polynomial 33,[11, 455, 437],⟨areaIndex (0,2,4),true,(468703/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[456, 8, 425],⟨areaIndex (0,4,9),true,(394489/1000000)⟩⟩, .regular ⟨.polynomial 35,[454, 31, 424],⟨areaIndex (0,5,7),true,(28897/100000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 448, 440],⟨areaIndex (1,2,4),true,(9733/25000)⟩⟩, .regular ⟨.polynomial 37,[449, 13, 428],⟨areaIndex (1,4,9),true,(193189/500000)⟩⟩,
   .regular ⟨.polynomial 3,[474, 443, 39, 1, 423],⟨areaIndex (1,2,5),true,(3362/15625)⟩⟩, .regular ⟨.polynomial 65,[424, 39, 40, 57, 444],⟨areaIndex (0,2,3),false,(408531/500000)⟩⟩,
   .regular ⟨.polynomial 66,[6, 441, 41, 94, 39],⟨areaIndex (0,2,8),true,(33433/200000)⟩⟩, .regular ⟨.polynomial 55,[42, 63, 467, 446, 426],⟨areaIndex (2,5,9),true,(115081/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(115081/1000000)⟩, ⟨areaIndex (0,2,8),true,(33433/200000)⟩, ⟨areaIndex (0,2,3),false,(408531/500000)⟩,
   ⟨areaIndex (1,2,5),true,(3362/15625)⟩, ⟨areaIndex (1,4,9),true,(193189/500000)⟩, ⟨areaIndex (1,2,4),true,(9733/25000)⟩,
   ⟨areaIndex (0,5,7),true,(28897/100000)⟩, ⟨areaIndex (0,4,9),true,(394489/1000000)⟩, ⟨areaIndex (0,2,4),true,(468703/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(68219/250000)⟩, ⟨areaIndex (4,7,9),false,(34453/100000)⟩, ⟨areaIndex (3,7,9),false,(166079/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 39,[5, 448, 459, 60, 381],⟨areaIndex (1,2,3),true,(39251/250000)⟩⟩, .regular ⟨.polynomial 40,[61, 1, 449, 448, 43],⟨areaIndex (2,4,9),true,(114829/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[44, 383, 62, 2, 449],⟨areaIndex (2,3,9),false,(70741/250000)⟩⟩, .regular ⟨.polynomial 41,[474, 443, 52, 451, 378],⟨areaIndex (0,3,9),true,(166309/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[379, 384, 2, 72, 451],⟨areaIndex (3,4,9),false,(295711/1000000)⟩⟩, .regular ⟨.polynomial 58,[464, 445, 9, 453, 386],⟨areaIndex (1,3,9),true,(145693/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[453, 478, 81, 465, 49, 10, 433],⟨areaIndex (1,5,9),true,(124003/500000)⟩⟩, .regular ⟨.polynomial 10,[55, 453, 446, 15, 13, 67, 48],⟨areaIndex (0,3,7),true,(82/625)⟩⟩,
   .regular ⟨.polynomial 11,[57, 451, 449, 51, 471, 457, 49],⟨areaIndex (0,3,8),true,(36207/200000)⟩⟩, .regular ⟨.polynomial 67,[430, 51, 58, 9, 449, 52, 456],⟨areaIndex (0,3,9),false,(778907/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[473, 10, 56, 53, 17, 453, 51],⟨areaIndex (0,8,9),true,(80439/500000)⟩⟩, .regular ⟨.polynomial 48,[54, 57, 11, 474, 479, 96, 45],⟨areaIndex (0,5,9),true,(93773/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(93773/500000)⟩, ⟨areaIndex (0,8,9),true,(80439/500000)⟩, ⟨areaIndex (0,3,9),false,(778907/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(36207/200000)⟩, ⟨areaIndex (0,3,7),true,(82/625)⟩, ⟨areaIndex (1,5,9),true,(124003/500000)⟩,
   ⟨areaIndex (1,3,9),true,(145693/1000000)⟩, ⟨areaIndex (3,4,9),false,(295711/1000000)⟩, ⟨areaIndex (0,3,9),true,(166309/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(70741/250000)⟩, ⟨areaIndex (2,4,9),true,(114829/1000000)⟩, ⟨areaIndex (1,2,3),true,(39251/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 57,[469, 445, 451, 16, 81, 452, 392],⟨areaIndex (1,3,7),true,(131751/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 477, 455],⟨areaIndex (0,3,4),true,(793/2500)⟩⟩,
   .regular ⟨.polynomial 18,[5, 475, 452],⟨areaIndex (0,3,5),true,(73407/200000)⟩⟩, .regular ⟨.polynomial 21,[2, 469, 457],⟨areaIndex (1,3,4),true,(317751/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[2],⟨areaIndex (0,1,3),false,(1707/2500)⟩⟩, .regular ⟨.polynomial 69,[1],⟨areaIndex (0,1,4),false,(682249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[440, 103, 479, 481, 495, 2, 475],⟨areaIndex (1,3,8),true,(25429/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[441, 104, 480, 482, 487, 17, 19],⟨areaIndex (2,8,9),true,(98263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[103, 451, 58, 481, 495, 387],⟨areaIndex (1,5,8),false,(267501/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,1, true⟩,[439, 467, 475, 40, 451, 3],⟨areaIndex (0,1,7),false,(36443/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[440, 468, 476, 41, 25, 63],⟨areaIndex (2,5,7),false,(15943/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[0, 454, 126, 466, 449, 394],⟨areaIndex (0,2,8),false,(645721/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(645721/1000000)⟩, ⟨areaIndex (2,5,7),false,(15943/25000)⟩, ⟨areaIndex (0,1,7),false,(36443/62500)⟩,
   ⟨areaIndex (1,5,8),false,(267501/500000)⟩, ⟨areaIndex (2,8,9),true,(98263/1000000)⟩, ⟨areaIndex (1,3,8),true,(25429/125000)⟩,
   ⟨areaIndex (0,1,4),false,(682249/1000000)⟩, ⟨areaIndex (0,1,3),false,(1707/2500)⟩, ⟨areaIndex (1,3,4),true,(317751/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(73407/200000)⟩, ⟨areaIndex (0,3,4),true,(793/2500)⟩, ⟨areaIndex (1,3,7),true,(131751/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[1, 455, 127, 467, 492, 444, 392],⟨areaIndex (0,8,9),false,(352101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[2, 456, 128, 468, 442, 432],⟨areaIndex (1,2,8),false,(635609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[3, 457, 129, 469, 485, 436, 392],⟨areaIndex (1,8,9),false,(193563/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[435, 108, 466, 469, 26, 32, 30],⟨areaIndex (1,2,7),true,(203367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[436, 109, 467, 470, 22, 32, 21],⟨areaIndex (1,7,9),true,(100219/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[62, 463, 465, 471, 25, 36, 18],⟨areaIndex (0,7,9),true,(208503/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[494, 0, 463],⟨areaIndex (0,4,9),true,(394503/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 485, 477],⟨areaIndex (1,2,4),true,(389367/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[486, 3, 465],⟨areaIndex (1,4,9),true,(193219/500000)⟩⟩, .regular ⟨.polynomial 3,[511, 480, 76, 1, 460],⟨areaIndex (1,2,5),true,(43037/200000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 482, 493, 94, 415],⟨areaIndex (1,2,3),true,(78509/500000)⟩⟩, .regular ⟨.polynomial 58,[494, 475, 2, 483, 416],⟨areaIndex (1,3,9),true,(145711/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(145711/1000000)⟩, ⟨areaIndex (1,2,3),true,(78509/500000)⟩, ⟨areaIndex (1,2,5),true,(43037/200000)⟩,
   ⟨areaIndex (1,4,9),true,(193219/500000)⟩, ⟨areaIndex (1,2,4),true,(389367/1000000)⟩, ⟨areaIndex (0,4,9),true,(394503/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(208503/1000000)⟩, ⟨areaIndex (1,7,9),true,(100219/500000)⟩, ⟨areaIndex (1,2,7),true,(203367/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(193563/250000)⟩, ⟨areaIndex (1,2,8),false,(635609/1000000)⟩, ⟨areaIndex (0,8,9),false,(352101/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[483, 508, 111, 495, 79, 3, 463],⟨areaIndex (1,5,9),true,(62007/250000)⟩⟩, .regular ⟨.polynomial 56,[500, 37, 83, 80, 6, 480, 78],⟨areaIndex (0,8,9),true,(160879/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[495, 471, 477, 5, 107, 478, 418],⟨areaIndex (1,3,7),true,(65879/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 493, 481],⟨areaIndex (1,3,4),true,(158879/500000)⟩⟩,
   .regular ⟨.polynomial 69,[0],⟨areaIndex (0,1,4),false,(341121/500000)⟩⟩, .support 70 ⟨areaIndex (1,2,4), areaIndex (2,4,8), areaIndex (1,2,8), (1023/1000)⟩ [9, 75] ⟨areaIndex (1,2,8),true,(3833/25000)⟩,
   .support 71 ⟨areaIndex (1,4,9), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [9, 73] ⟨areaIndex (1,8,9),true,(158443/1000000)⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[126, 474, 81, 504, 472, 21],⟨areaIndex (0,1,8),false,(61921/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,1, true⟩,[462, 490, 498, 16, 474, 3],⟨areaIndex (0,1,7),false,(583083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,1,3, true⟩,[463, 491, 499, 17, 10, 460],⟨areaIndex (1,3,7),false,(82637/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,2,5, false⟩,[464, 492, 500, 18, 12, 87],⟨areaIndex (2,5,7),false,(318859/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,5,9, true⟩,[465, 493, 501, 19, 10, 47, 427],⟨areaIndex (5,7,9),false,(138729/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(138729/250000)⟩, ⟨areaIndex (2,5,7),false,(318859/500000)⟩, ⟨areaIndex (1,3,7),false,(82637/125000)⟩,
   ⟨areaIndex (0,1,7),false,(583083/1000000)⟩, ⟨areaIndex (0,1,8),false,(61921/125000)⟩, ⟨areaIndex (1,8,9),true,(158443/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(3833/25000)⟩, ⟨areaIndex (0,1,4),false,(341121/500000)⟩, ⟨areaIndex (1,3,4),true,(158879/500000)⟩,
   ⟨areaIndex (1,3,7),true,(65879/500000)⟩, ⟨areaIndex (0,8,9),true,(160879/1000000)⟩, ⟨areaIndex (1,5,9),true,(62007/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[90, 486, 491, 88, 13, 462],⟨areaIndex (1,3,8),false,(701933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[91, 487, 492, 89, 17, 9, 461],⟨areaIndex (1,4,8),false,(548443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[3, 481, 153, 493, 70, 133],⟨areaIndex (0,7,8),false,(449809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,7, true⟩,[4, 482, 154, 494, 23, 418],⟨areaIndex (1,7,8),false,(510973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[5, 483, 155, 495, 5],⟨areaIndex (2,5,8),false,(41247/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[461, 134, 492, 495, 18, 21, 19],⟨areaIndex (1,2,7),true,(203387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[462, 135, 493, 496, 18, 21, 17],⟨areaIndex (1,7,9),true,(12529/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[88, 489, 491, 497, 51, 24, 17],⟨areaIndex (0,7,9),true,(208507/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(208507/1000000)⟩, ⟨areaIndex (1,7,9),true,(12529/62500)⟩, ⟨areaIndex (1,2,7),true,(203387/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(41247/100000)⟩, ⟨areaIndex (1,7,8),false,(510973/1000000)⟩, ⟨areaIndex (0,7,8),false,(449809/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(548443/1000000)⟩, ⟨areaIndex (1,3,8),false,(701933/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(1707/2500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(341121/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(55917/500000)⟩,
   ⟨areaIndex (0,1,7),false,(583083/1000000)⟩, ⟨areaIndex (0,1,8),true,(100843/1000000)⟩, ⟨areaIndex (0,1,8),false,(61921/125000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(408531/500000)⟩, ⟨areaIndex (0,2,4),true,(468703/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(321447/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(282703/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(164773/250000)⟩, ⟨areaIndex (0,2,8),true,(33433/200000)⟩, ⟨areaIndex (0,2,8),false,(645721/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(793/2500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(73407/200000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(82/625)⟩, ⟨areaIndex (0,3,7),false,(299831/500000)⟩, ⟨areaIndex (0,3,8),true,(36207/200000)⟩,
   ⟨areaIndex (0,3,8),false,(611733/1000000)⟩, ⟨areaIndex (0,3,9),true,(166309/1000000)⟩, ⟨areaIndex (0,3,9),false,(778907/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(321447/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(13497/31250)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(460651/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(394503/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(28897/100000)⟩,
   ⟨areaIndex (0,5,7),false,(346613/500000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(246483/500000)⟩,
   ⟨areaIndex (0,5,9),true,(93773/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(10297/100000)⟩,
   ⟨areaIndex (0,7,8),false,(449809/1000000)⟩, ⟨areaIndex (0,7,9),true,(208507/1000000)⟩, ⟨areaIndex (0,7,9),false,(12937/20000)⟩,
   ⟨areaIndex (0,8,9),true,(160879/1000000)⟩, ⟨areaIndex (0,8,9),false,(352101/500000)⟩, ⟨areaIndex (1,2,3),true,(78509/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(389367/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(43037/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(203387/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(294941/500000)⟩, ⟨areaIndex (1,2,8),true,(3833/25000)⟩, ⟨areaIndex (1,2,8),false,(635609/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(158879/500000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(65879/500000)⟩, ⟨areaIndex (1,3,7),false,(82637/125000)⟩, ⟨areaIndex (1,3,8),true,(25429/125000)⟩,
   ⟨areaIndex (1,3,8),false,(701933/1000000)⟩, ⟨areaIndex (1,3,9),true,(145711/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(325641/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(23473/62500)⟩, ⟨areaIndex (1,4,8),true,(48597/500000)⟩, ⟨areaIndex (1,4,8),false,(548443/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(193219/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(61613/200000)⟩,
   ⟨areaIndex (1,5,7),false,(19081/25000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(267501/500000)⟩,
   ⟨areaIndex (1,5,9),true,(62007/250000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,7,8),true,(24413/200000)⟩,
   ⟨areaIndex (1,7,8),false,(510973/1000000)⟩, ⟨areaIndex (1,7,9),true,(12529/62500)⟩, ⟨areaIndex (1,7,9),false,(668769/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(158443/1000000)⟩, ⟨areaIndex (1,8,9),false,(193563/250000)⟩, ⟨areaIndex (2,3,4),true,(63637/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩, ⟨areaIndex (2,3,5),false,(689619/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(303/2500)⟩, ⟨areaIndex (2,3,7),false,(90977/250000)⟩, ⟨areaIndex (2,3,8),true,(89987/500000)⟩,
   ⟨areaIndex (2,3,8),false,(503619/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(70741/250000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(436363/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(347697/1000000)⟩, ⟨areaIndex (2,4,8),true,(39781/125000)⟩, ⟨areaIndex (2,4,8),false,(38761/62500)⟩,
   ⟨areaIndex (2,4,9),true,(114829/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(39781/125000)⟩,
   ⟨areaIndex (2,5,7),false,(318859/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(41247/100000)⟩,
   ⟨areaIndex (2,5,9),true,(115081/1000000)⟩, ⟨areaIndex (2,5,9),false,(153299/250000)⟩, ⟨areaIndex (2,7,8),true,(16531/125000)⟩,
   ⟨areaIndex (2,7,8),false,(6784/15625)⟩, ⟨areaIndex (2,7,9),true,(12501/125000)⟩, ⟨areaIndex (2,7,9),false,(374287/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(98263/1000000)⟩, ⟨areaIndex (2,8,9),false,(485293/1000000)⟩, ⟨areaIndex (3,4,5),true,(310381/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(17549/62500)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(14587/31250)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(295711/1000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(331393/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(331581/1000000)⟩, ⟨areaIndex (3,5,9),true,(110583/500000)⟩,
   ⟨areaIndex (3,5,9),false,(142439/250000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(17549/62500)⟩,
   ⟨areaIndex (3,7,9),true,(106657/1000000)⟩, ⟨areaIndex (3,7,9),false,(166079/500000)⟩, ⟨areaIndex (3,8,9),true,(17467/125000)⟩,
   ⟨areaIndex (3,8,9),false,(90849/200000)⟩, ⟨areaIndex (4,5,7),true,(124381/1000000)⟩, ⟨areaIndex (4,5,7),false,(396673/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(135447/1000000)⟩, ⟨areaIndex (4,5,8),false,(230739/500000)⟩, ⟨areaIndex (4,5,9),true,(96701/250000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(132301/500000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(34453/100000)⟩, ⟨areaIndex (4,8,9),true,(72339/250000)⟩,
   ⟨areaIndex (4,8,9),false,(15089/25000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(68219/250000)⟩,
   ⟨areaIndex (5,7,9),true,(169423/1000000)⟩, ⟨areaIndex (5,7,9),false,(138729/250000)⟩, ⟨areaIndex (7,8,9),true,(25839/250000)⟩,
   ⟨areaIndex (7,8,9),false,(407809/1000000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmmStage0
