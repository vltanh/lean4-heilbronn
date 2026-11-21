module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmpStage0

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
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,7) false, Bracket.fact (1,4,7) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(19796047149/25000000000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19796047149/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 4 0 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 3 5 0 1 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 5 0 2 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 1 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,1,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (3,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,4,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 3 1 4 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 3 7 0 2 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 8 0 2 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 8 2 3 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 9 0 2 4 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,7,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (4,7,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (4,5,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 4 8 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 0 3 4 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[(1,4,8),(4,8,9)]), ((-1023/1000),[(1,4,8)]), ((-1023/1000),[(1,8,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms59 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (1,4,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,4,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 4 0 2 5 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 5 0 3 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 5 1 3 4 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 3 7 1 2 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,5,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   clause59_holds S hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   clause68_holds S hbox hs,
   clause69_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 57, 44],⟨areaIndex (0,1,7),false,(302921/500000)⟩⟩, .regular ⟨.polynomial 1,[5, 45, 28],⟨areaIndex (1,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 35, 32],⟨areaIndex (4,5,7),false,(396673/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 38, 52, 41, 12],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 48, 61, 49, 25],⟨areaIndex (4,5,7),true,(28569/250000)⟩⟩, .regular ⟨.polynomial 5,[50, 28, 47, 0, 3],⟨areaIndex (4,5,8),true,(27017/250000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 50, 36, 71, 61, 54, 10],⟨areaIndex (0,3,7),true,(104929/1000000)⟩⟩, .regular ⟨.polynomial 7,[72, 37, 51, 66, 64, 54, 7],⟨areaIndex (0,1,7),true,(156207/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 38, 45, 67, 65, 48, 8],⟨areaIndex (0,2,7),true,(155671/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 38, 35, 56, 52, 39, 9],⟨areaIndex (1,7,8),true,(126519/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 39, 36, 50, 46, 40, 10],⟨areaIndex (2,7,8),true,(3937/31250)⟩⟩, .regular ⟨.polynomial 11,[3, 68, 55],⟨areaIndex (0,1,4),true,(342207/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(342207/1000000)⟩, ⟨areaIndex (2,7,8),true,(3937/31250)⟩, ⟨areaIndex (1,7,8),true,(126519/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(155671/1000000)⟩, ⟨areaIndex (0,1,7),true,(156207/1000000)⟩, ⟨areaIndex (0,3,7),true,(104929/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27017/250000)⟩, ⟨areaIndex (4,5,7),true,(28569/250000)⟩, ⟨areaIndex (2,5,9),true,(23583/250000)⟩,
   ⟨areaIndex (4,5,7),false,(396673/1000000)⟩, ⟨areaIndex (1,5,7),false,(695577/1000000)⟩, ⟨areaIndex (0,1,7),false,(302921/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 69, 49],⟨areaIndex (0,2,4),true,(341671/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 70, 46],⟨areaIndex (0,3,4),true,(290929/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 68, 8],⟨areaIndex (0,4,5),true,(73517/250000)⟩⟩, .regular ⟨.polynomial 15,[59, 5, 41],⟨areaIndex (1,4,8),true,(312519/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[58, 6, 39],⟨areaIndex (1,5,7),true,(312519/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 6, 43],⟨areaIndex (2,4,8),true,(19499/62500)⟩⟩,
   .regular ⟨.polynomial 18,[52, 7, 41],⟨areaIndex (2,5,7),true,(19499/62500)⟩⟩, .regular ⟨.polynomial 19,[52, 49, 14],⟨areaIndex (3,4,5),true,(75069/250000)⟩⟩,
   .regular ⟨.polynomial 20,[58],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[52],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(579861/1000000)⟩⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [70, 0] ⟨areaIndex (1,5,9),true,(18223/100000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(18223/100000)⟩, ⟨areaIndex (3,5,9),false,(579861/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(75069/250000)⟩, ⟨areaIndex (2,5,7),true,(19499/62500)⟩,
   ⟨areaIndex (2,4,8),true,(19499/62500)⟩, ⟨areaIndex (1,5,7),true,(312519/1000000)⟩, ⟨areaIndex (1,4,8),true,(312519/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(73517/250000)⟩, ⟨areaIndex (0,3,4),true,(290929/1000000)⟩, ⟨areaIndex (0,2,4),true,(341671/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[9],⟨areaIndex (0,2,5),true,(73517/250000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,5),false,(174931/250000)⟩⟩,
   .regular ⟨.polynomial 26,[64],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,2, true⟩,[48, 71, 84, 19, 94, 45],⟨areaIndex (0,2,7),false,(663577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,3, true⟩,[49, 72, 85, 20, 94, 43],⟨areaIndex (0,3,7),false,(631699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,0,5, false⟩,[50, 73, 86, 21, 49, 42],⟨areaIndex (0,5,7),false,(5237/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,9, true⟩,[51, 74, 87, 22, 93, 42],⟨areaIndex (0,7,9),false,(26499/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,1,2, true⟩,[52, 75, 88, 23, 53, 40],⟨areaIndex (1,2,7),false,(328363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,1,5, false⟩,[53, 76, 89, 24, 96, 36],⟨areaIndex (1,5,7),false,(663577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[54, 77, 90, 25, 8, 83, 34],⟨areaIndex (2,5,7),false,(629039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,4,5, false⟩,[55, 78, 91, 26, 19, 79],⟨areaIndex (4,5,7),true,(58023/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[39, 0, 18, 79, 87, 76, 75],⟨areaIndex (2,3,7),true,(68113/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(68113/500000)⟩, ⟨areaIndex (4,5,7),true,(58023/500000)⟩, ⟨areaIndex (2,5,7),false,(629039/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(663577/1000000)⟩, ⟨areaIndex (1,2,7),false,(328363/500000)⟩, ⟨areaIndex (0,7,9),false,(26499/40000)⟩,
   ⟨areaIndex (0,5,7),false,(5237/8000)⟩, ⟨areaIndex (0,3,7),false,(631699/1000000)⟩, ⟨areaIndex (0,2,7),false,(663577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(174931/250000)⟩, ⟨areaIndex (0,2,5),true,(73517/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[40, 30, 78, 20, 88, 77, 76],⟨areaIndex (2,3,8),true,(6583/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,2, true⟩,[4, 60, 27, 79, 45, 5],⟨areaIndex (1,2,8),false,(650443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[12, 67, 72, 1, 89, 86, 42],⟨areaIndex (1,4,8),false,(153883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[13, 68, 73, 2, 88, 44, 41],⟨areaIndex (1,8,9),false,(796673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[14, 69, 74, 3, 81, 41],⟨areaIndex (2,4,8),false,(315749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 70, 75, 4, 79, 21],⟨areaIndex (4,5,8),true,(33037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[43, 7, 23, 79, 109, 30, 106],⟨areaIndex (0,1,7),true,(22649/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, true⟩,[2, 69, 32, 80, 52, 5],⟨areaIndex (1,2,7),false,(321573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[3, 70, 33, 81, 93, 47, 4],⟨areaIndex (1,7,9),false,(11477/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, false⟩,[4, 71, 34, 82, 83, 3],⟨areaIndex (4,5,7),true,(24333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[12, 69, 35, 80, 54, 2],⟨areaIndex (1,2,8),false,(160387/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[13, 70, 36, 81, 96, 49, 2],⟨areaIndex (1,8,9),false,(781211/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(781211/1000000)⟩, ⟨areaIndex (1,2,8),false,(160387/250000)⟩, ⟨areaIndex (4,5,7),true,(24333/200000)⟩,
   ⟨areaIndex (1,7,9),false,(11477/15625)⟩, ⟨areaIndex (1,2,7),false,(321573/500000)⟩, ⟨areaIndex (0,1,7),true,(22649/125000)⟩,
   ⟨areaIndex (4,5,8),true,(33037/250000)⟩, ⟨areaIndex (2,4,8),false,(315749/500000)⟩, ⟨areaIndex (1,8,9),false,(796673/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(153883/250000)⟩, ⟨areaIndex (1,2,8),false,(650443/1000000)⟩, ⟨areaIndex (2,3,8),true,(6583/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[48, 2, 78, 81, 110, 35, 23],⟨areaIndex (0,2,7),true,(129029/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[49, 3, 79, 82, 88, 84, 45],⟨areaIndex (2,7,9),true,(23303/250000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 107, 94],⟨areaIndex (0,1,4),true,(45899/125000)⟩⟩, .regular ⟨.polynomial 27,[2, 108, 88],⟨areaIndex (0,2,4),true,(222029/500000)⟩⟩,
   .regular ⟨.polynomial 28,[108, 106, 10],⟨areaIndex (0,4,5),true,(79537/250000)⟩⟩, .regular ⟨.polynomial 2,[86, 83, 7],⟨areaIndex (3,4,5),true,(61533/200000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 92, 29, 105, 72],⟨areaIndex (1,2,5),true,(52117/500000)⟩⟩, .regular ⟨.polynomial 30,[30, 90, 115, 93, 73],⟨areaIndex (2,5,9),true,(52117/500000)⟩⟩,
   .regular ⟨.polynomial 31,[108, 94, 1, 97, 30],⟨areaIndex (1,2,4),true,(2747/25000)⟩⟩, .regular ⟨.polynomial 32,[98, 1, 96, 95, 31],⟨areaIndex (2,4,9),true,(2747/25000)⟩⟩,
   .regular ⟨.polynomial 33,[120, 89, 44, 97, 31],⟨areaIndex (0,3,9),true,(6333/40000)⟩⟩, .regular ⟨.polynomial 34,[104, 85, 103, 17, 20],⟨areaIndex (4,5,7),true,(124821/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(124821/1000000)⟩, ⟨areaIndex (0,3,9),true,(6333/40000)⟩, ⟨areaIndex (2,4,9),true,(2747/25000)⟩,
   ⟨areaIndex (1,2,4),true,(2747/25000)⟩, ⟨areaIndex (2,5,9),true,(52117/500000)⟩, ⟨areaIndex (1,2,5),true,(52117/500000)⟩,
   ⟨areaIndex (3,4,5),true,(61533/200000)⟩, ⟨areaIndex (0,4,5),true,(79537/250000)⟩, ⟨areaIndex (0,2,4),true,(222029/500000)⟩,
   ⟨areaIndex (0,1,4),true,(45899/125000)⟩, ⟨areaIndex (2,7,9),true,(23303/250000)⟩, ⟨areaIndex (0,2,7),true,(129029/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[98, 91, 2, 6, 38],⟨areaIndex (2,3,4),true,(7809/62500)⟩⟩, .regular ⟨.polynomial 35,[99, 92, 3, 7, 34],⟨areaIndex (4,5,9),true,(321399/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[100, 91, 96, 8, 36],⟨areaIndex (4,5,8),true,(13313/100000)⟩⟩, .regular ⟨.polynomial 37,[108, 102, 1, 115, 39, 2, 37],⟨areaIndex (1,4,9),true,(33499/200000)⟩⟩,
   .regular ⟨.polynomial 9,[108, 93, 90, 111, 48, 94, 64],⟨areaIndex (1,7,8),true,(131869/1000000)⟩⟩, .regular ⟨.polynomial 10,[102, 94, 91, 105, 47, 95, 65],⟨areaIndex (2,7,8),true,(8203/62500)⟩⟩,
   .regular ⟨.polynomial 38,[14, 96, 13, 30, 41, 99, 67],⟨areaIndex (0,3,7),true,(31757/250000)⟩⟩, .regular ⟨.polynomial 39,[42, 91, 11, 123, 127, 4, 26],⟨areaIndex (0,5,9),true,(164877/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[99, 49, 10, 98, 107, 8, 41],⟨areaIndex (5,7,9),true,(166149/1000000)⟩⟩, .regular ⟨.polynomial 41,[100, 3, 11, 97, 108, 95, 42],⟨areaIndex (7,8,9),true,(25387/250000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 1, 17, 20, 45, 95, 71],⟨areaIndex (0,7,9),true,(148351/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 128, 104],⟨areaIndex (0,3,4),true,(78257/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(78257/250000)⟩, ⟨areaIndex (0,7,9),true,(148351/1000000)⟩, ⟨areaIndex (7,8,9),true,(25387/250000)⟩,
   ⟨areaIndex (5,7,9),true,(166149/1000000)⟩, ⟨areaIndex (0,5,9),true,(164877/1000000)⟩, ⟨areaIndex (0,3,7),true,(31757/250000)⟩,
   ⟨areaIndex (2,7,8),true,(8203/62500)⟩, ⟨areaIndex (1,7,8),true,(131869/1000000)⟩, ⟨areaIndex (1,4,9),true,(33499/200000)⟩,
   ⟨areaIndex (4,5,8),true,(13313/100000)⟩, ⟨areaIndex (4,5,9),true,(321399/1000000)⟩, ⟨areaIndex (2,3,4),true,(7809/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[128, 126, 9],⟨areaIndex (0,4,5),true,(31913/100000)⟩⟩, .regular ⟨.polynomial 43,[130, 2, 98],⟨areaIndex (0,4,9),true,(334351/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[118, 9, 100],⟨areaIndex (1,4,8),true,(317869/1000000)⟩⟩, .regular ⟨.polynomial 16,[117, 10, 98],⟨areaIndex (1,5,7),true,(317869/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[113, 10, 102],⟨areaIndex (2,4,8),true,(4957/15625)⟩⟩, .regular ⟨.polynomial 18,[111, 11, 100],⟨areaIndex (2,5,7),true,(4957/15625)⟩⟩,
   .regular ⟨.polynomial 19,[111, 108, 18],⟨areaIndex (3,4,5),true,(310821/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 104, 10],⟨areaIndex (4,5,9),true,(38397/100000)⟩⟩,
   .regular ⟨.polynomial 45,[106, 105, 10],⟨areaIndex (4,8,9),true,(71887/250000)⟩⟩, .regular ⟨.polynomial 46,[1],⟨areaIndex (2,5,9),false,(61603/100000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(142329/250000)⟩⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [130, 0] ⟨areaIndex (1,5,9),true,(93283/500000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(93283/500000)⟩, ⟨areaIndex (3,5,9),false,(142329/250000)⟩, ⟨areaIndex (2,5,9),false,(61603/100000)⟩,
   ⟨areaIndex (4,8,9),true,(71887/250000)⟩, ⟨areaIndex (4,5,9),true,(38397/100000)⟩, ⟨areaIndex (3,4,5),true,(310821/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(4957/15625)⟩, ⟨areaIndex (2,4,8),true,(4957/15625)⟩, ⟨areaIndex (1,5,7),true,(317869/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(317869/1000000)⟩, ⟨areaIndex (0,4,9),true,(334351/1000000)⟩, ⟨areaIndex (0,4,5),true,(31913/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[11],⟨areaIndex (0,2,5),true,(31913/100000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,5),false,(689179/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[25],⟨areaIndex (2,4,5),false,(54691/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[108, 131, 144, 44, 2, 32, 0],⟨areaIndex (2,5,7),false,(619787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[92, 28, 12, 132, 140, 27, 128],⟨areaIndex (2,3,7),true,(34683/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[93, 26, 131, 14, 141, 28, 129],⟨areaIndex (2,3,8),true,(3333/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[51, 116, 25, 134, 99, 43],⟨areaIndex (1,2,7),false,(638359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,4,5, false⟩,[52, 117, 26, 135, 136, 28],⟨areaIndex (4,5,7),true,(12497/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 121, 126, 2, 35, 140, 96],⟨areaIndex (1,4,8),false,(609183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 122, 127, 3, 32, 6],⟨areaIndex (2,4,8),false,(62203/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[8, 123, 128, 4, 132, 15],⟨areaIndex (4,5,8),true,(135593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 3, 17, 132, 162, 44, 159],⟨areaIndex (0,1,7),true,(192407/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(192407/1000000)⟩, ⟨areaIndex (4,5,8),true,(135593/1000000)⟩, ⟨areaIndex (2,4,8),false,(62203/100000)⟩,
   ⟨areaIndex (1,4,8),false,(609183/1000000)⟩, ⟨areaIndex (4,5,7),true,(12497/100000)⟩, ⟨areaIndex (1,2,7),false,(638359/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3333/15625)⟩, ⟨areaIndex (2,3,7),true,(34683/250000)⟩, ⟨areaIndex (2,5,7),false,(619787/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(54691/62500)⟩, ⟨areaIndex (2,3,5),false,(689179/1000000)⟩, ⟨areaIndex (0,2,5),true,(31913/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[2, 122, 30, 133, 145, 99, 48],⟨areaIndex (1,7,9),false,(91223/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[9, 120, 31, 131, 105, 6],⟨areaIndex (1,2,8),false,(25553/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[10, 121, 32, 132, 147, 100, 1],⟨areaIndex (1,8,9),false,(777613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[99, 7, 129, 132, 161, 47, 14],⟨areaIndex (0,2,7),true,(174/625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[100, 8, 130, 133, 41, 26, 32],⟨areaIndex (0,7,9),true,(93733/500000)⟩⟩, .regular ⟨.polynomial 0,[5, 158, 145],⟨areaIndex (0,1,4),true,(378407/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 159, 139],⟨areaIndex (0,2,4),true,(1161/2500)⟩⟩, .regular ⟨.polynomial 28,[159, 157, 8],⟨areaIndex (0,4,5),true,(321593/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[161, 3, 129],⟨areaIndex (0,4,9),true,(186733/500000)⟩⟩, .regular ⟨.polynomial 2,[138, 135, 13],⟨areaIndex (3,4,5),true,(31097/100000)⟩⟩,
   .regular ⟨.polynomial 48,[14, 131, 37],⟨areaIndex (4,5,9),true,(384119/1000000)⟩⟩, .regular ⟨.polynomial 29,[174, 145, 22, 50, 125],⟨areaIndex (1,2,5),true,(28247/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(28247/250000)⟩, ⟨areaIndex (4,5,9),true,(384119/1000000)⟩, ⟨areaIndex (3,4,5),true,(31097/100000)⟩,
   ⟨areaIndex (0,4,9),true,(186733/500000)⟩, ⟨areaIndex (0,4,5),true,(321593/1000000)⟩, ⟨areaIndex (0,2,4),true,(1161/2500)⟩,
   ⟨areaIndex (0,1,4),true,(378407/1000000)⟩, ⟨areaIndex (0,7,9),true,(93733/500000)⟩, ⟨areaIndex (0,2,7),true,(174/625)⟩,
   ⟨areaIndex (1,8,9),false,(777613/1000000)⟩, ⟨areaIndex (1,2,8),false,(25553/40000)⟩, ⟨areaIndex (1,7,9),false,(91223/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[23, 50, 168, 146, 126],⟨areaIndex (2,5,9),true,(28247/250000)⟩⟩, .regular ⟨.polynomial 3,[1, 51, 158, 147, 27],⟨areaIndex (1,2,4),true,(31231/250000)⟩⟩,
   .regular ⟨.polynomial 32,[49, 1, 149, 148, 24],⟨areaIndex (2,4,9),true,(57067/500000)⟩⟩, .regular ⟨.polynomial 33,[173, 142, 39, 150, 84],⟨areaIndex (0,3,9),true,(165041/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[157, 143, 48, 6, 90],⟨areaIndex (1,3,4),true,(148167/1000000)⟩⟩, .regular ⟨.polynomial 34,[158, 139, 157, 18, 20],⟨areaIndex (4,5,7),true,(15831/125000)⟩⟩,
   .regular ⟨.polynomial 35,[152, 145, 3, 8, 92],⟨areaIndex (2,3,4),true,(63543/500000)⟩⟩, .regular ⟨.polynomial 36,[153, 144, 149, 9, 29],⟨areaIndex (4,5,8),true,(135613/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[161, 155, 9, 168, 32, 1, 30],⟨areaIndex (1,4,9),true,(179887/1000000)⟩⟩, .regular ⟨.polynomial 50,[173, 8, 36, 32, 12, 151, 30],⟨areaIndex (0,8,9),true,(156567/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[162, 147, 144, 165, 43, 148, 118],⟨areaIndex (1,7,8),true,(132723/1000000)⟩⟩, .regular ⟨.polynomial 10,[156, 148, 145, 159, 42, 149, 119],⟨areaIndex (2,7,8),true,(16511/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(16511/125000)⟩, ⟨areaIndex (1,7,8),true,(132723/1000000)⟩, ⟨areaIndex (0,8,9),true,(156567/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(179887/1000000)⟩, ⟨areaIndex (4,5,8),true,(135613/1000000)⟩, ⟨areaIndex (2,3,4),true,(63543/500000)⟩,
   ⟨areaIndex (4,5,7),true,(15831/125000)⟩, ⟨areaIndex (1,3,4),true,(148167/1000000)⟩, ⟨areaIndex (0,3,9),true,(165041/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(57067/500000)⟩, ⟨areaIndex (1,2,4),true,(31231/250000)⟩, ⟨areaIndex (2,5,9),true,(28247/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[17, 150, 16, 31, 35, 153, 33],⟨areaIndex (0,3,7),true,(67129/500000)⟩⟩, .regular ⟨.polynomial 40,[152, 43, 10, 151, 160, 7, 94],⟨areaIndex (5,7,9),true,(169597/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[153, 2, 11, 150, 161, 148, 95],⟨areaIndex (7,8,9),true,(12887/125000)⟩⟩, .regular ⟨.polynomial 13,[2, 180, 156],⟨areaIndex (0,3,4),true,(160129/500000)⟩⟩,
   .regular ⟨.polynomial 14,[180, 178, 8],⟨areaIndex (0,4,5),true,(321613/1000000)⟩⟩, .regular ⟨.polynomial 15,[169, 6, 151],⟨areaIndex (1,4,8),true,(318723/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[168, 7, 149],⟨areaIndex (1,5,7),true,(318723/1000000)⟩⟩, .regular ⟨.polynomial 17,[164, 7, 153],⟨areaIndex (2,4,8),true,(39761/125000)⟩⟩,
   .regular ⟨.polynomial 18,[162, 8, 151],⟨areaIndex (2,5,7),true,(39761/125000)⟩⟩, .regular ⟨.polynomial 19,[162, 159, 15],⟨areaIndex (3,4,5),true,(39081/125000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 155, 8],⟨areaIndex (4,5,9),true,(77849/200000)⟩⟩, .regular ⟨.polynomial 45,[157, 156, 8],⟨areaIndex (4,8,9),true,(36137/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(36137/125000)⟩, ⟨areaIndex (4,5,9),true,(77849/200000)⟩, ⟨areaIndex (3,4,5),true,(39081/125000)⟩,
   ⟨areaIndex (2,5,7),true,(39761/125000)⟩, ⟨areaIndex (2,4,8),true,(39761/125000)⟩, ⟨areaIndex (1,5,7),true,(318723/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(318723/1000000)⟩, ⟨areaIndex (0,4,5),true,(321613/1000000)⟩, ⟨areaIndex (0,3,4),true,(160129/500000)⟩,
   ⟨areaIndex (7,8,9),true,(12887/125000)⟩, ⟨areaIndex (5,7,9),true,(169597/1000000)⟩, ⟨areaIndex (0,3,7),true,(67129/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[1],⟨areaIndex (2,5,9),false,(122151/200000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(567489/1000000)⟩⟩,
   .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [181, 0] ⟨areaIndex (1,5,9),true,(187317/1000000)⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (0,2,5),true,(321613/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,5),false,(85919/125000)⟩⟩, .regular ⟨.polynomial 26,[22],⟨areaIndex (2,4,5),false,(436457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[159, 182, 195, 42, 2, 30, 0],⟨areaIndex (2,5,7),false,(154207/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[143, 25, 12, 183, 191, 24, 179],⟨areaIndex (2,3,7),true,(139537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[144, 24, 182, 14, 192, 25, 180],⟨areaIndex (2,3,8),true,(53463/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[48, 167, 22, 185, 150, 43],⟨areaIndex (1,2,7),false,(63651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,4,5, false⟩,[49, 168, 23, 186, 187, 26],⟨areaIndex (4,5,7),true,(126651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 172, 177, 2, 33, 30, 147],⟨areaIndex (1,4,8),false,(60607/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(60607/100000)⟩, ⟨areaIndex (4,5,7),true,(126651/1000000)⟩, ⟨areaIndex (1,2,7),false,(63651/100000)⟩,
   ⟨areaIndex (2,3,8),true,(53463/250000)⟩, ⟨areaIndex (2,3,7),true,(139537/1000000)⟩, ⟨areaIndex (2,5,7),false,(154207/250000)⟩,
   ⟨areaIndex (2,4,5),false,(436457/500000)⟩, ⟨areaIndex (2,3,5),false,(85919/125000)⟩, ⟨areaIndex (0,2,5),true,(321613/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(187317/1000000)⟩, ⟨areaIndex (3,5,9),false,(567489/1000000)⟩, ⟨areaIndex (2,5,9),false,(122151/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 173, 178, 3, 29, 6],⟨areaIndex (2,4,8),false,(309753/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 174, 179, 4, 118, 145],⟨areaIndex (3,4,8),false,(233201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 175, 180, 5, 184, 16],⟨areaIndex (4,5,8),true,(136201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 4, 18, 184, 214, 45, 211],⟨areaIndex (0,1,7),true,(197001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[3, 174, 28, 185, 197, 151, 49],⟨areaIndex (1,7,9),false,(364287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[10, 172, 29, 183, 157, 7],⟨areaIndex (1,2,8),false,(9967/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[11, 173, 30, 184, 199, 152, 1],⟨areaIndex (1,8,9),false,(388243/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[151, 8, 181, 184, 213, 48, 15],⟨areaIndex (0,2,7),true,(282043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[6, 178, 180, 185, 40, 47, 34],⟨areaIndex (0,7,9),true,(100753/500000)⟩⟩, .regular ⟨.polynomial 0,[5, 210, 197],⟨areaIndex (0,1,4),true,(383001/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 211, 191],⟨areaIndex (0,2,4),true,(468043/1000000)⟩⟩, .regular ⟨.polynomial 28,[211, 209, 8],⟨areaIndex (0,4,5),true,(322201/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(322201/1000000)⟩, ⟨areaIndex (0,2,4),true,(468043/1000000)⟩, ⟨areaIndex (0,1,4),true,(383001/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(100753/500000)⟩, ⟨areaIndex (0,2,7),true,(282043/1000000)⟩, ⟨areaIndex (1,8,9),false,(388243/500000)⟩,
   ⟨areaIndex (1,2,8),false,(9967/15625)⟩, ⟨areaIndex (1,7,9),false,(364287/500000)⟩, ⟨areaIndex (0,1,7),true,(197001/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(136201/1000000)⟩, ⟨areaIndex (3,4,8),false,(233201/500000)⟩, ⟨areaIndex (2,4,8),false,(309753/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[213, 3, 181],⟨areaIndex (0,4,9),true,(193753/500000)⟩⟩, .regular ⟨.polynomial 2,[190, 187, 14],⟨areaIndex (3,4,5),true,(312651/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 183, 36],⟨areaIndex (4,5,9),true,(6082/15625)⟩⟩, .regular ⟨.polynomial 29,[226, 197, 23, 49, 177],⟨areaIndex (1,2,5),true,(59393/500000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 49, 220, 198, 178],⟨areaIndex (2,5,9),true,(114849/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 50, 210, 199, 28],⟨areaIndex (1,2,4),true,(127873/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[47, 1, 201, 200, 25],⟨areaIndex (2,4,9),true,(57567/500000)⟩⟩, .regular ⟨.polynomial 33,[225, 194, 39, 202, 136],⟨areaIndex (0,3,9),true,(167239/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[209, 195, 47, 6, 142],⟨areaIndex (1,3,4),true,(153447/1000000)⟩⟩, .regular ⟨.polynomial 34,[210, 191, 209, 18, 21],⟨areaIndex (4,5,7),true,(3981/31250)⟩⟩,
   .regular ⟨.polynomial 35,[204, 197, 3, 8, 144],⟨areaIndex (2,3,4),true,(127727/1000000)⟩⟩, .regular ⟨.polynomial 37,[212, 206, 8, 219, 32, 0, 30],⟨areaIndex (1,4,9),true,(181373/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(181373/1000000)⟩, ⟨areaIndex (2,3,4),true,(127727/1000000)⟩, ⟨areaIndex (4,5,7),true,(3981/31250)⟩,
   ⟨areaIndex (1,3,4),true,(153447/1000000)⟩, ⟨areaIndex (0,3,9),true,(167239/1000000)⟩, ⟨areaIndex (2,4,9),true,(57567/500000)⟩,
   ⟨areaIndex (1,2,4),true,(127873/1000000)⟩, ⟨areaIndex (2,5,9),true,(114849/1000000)⟩, ⟨areaIndex (1,2,5),true,(59393/500000)⟩,
   ⟨areaIndex (4,5,9),true,(6082/15625)⟩, ⟨areaIndex (3,4,5),true,(312651/1000000)⟩, ⟨areaIndex (0,4,9),true,(193753/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 51,[44, 202, 200, 32, 224, 208, 30],⟨areaIndex (0,3,8),true,(1451/8000)⟩⟩, .regular ⟨.polynomial 50,[225, 8, 37, 33, 12, 203, 31],⟨areaIndex (0,8,9),true,(80017/500000)⟩⟩,
   .regular ⟨.polynomial 9,[214, 199, 196, 217, 44, 200, 170],⟨areaIndex (1,7,8),true,(132859/1000000)⟩⟩, .regular ⟨.polynomial 10,[208, 200, 197, 211, 43, 201, 171],⟨areaIndex (2,7,8),true,(66111/500000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 202, 16, 32, 36, 205, 34],⟨areaIndex (0,3,7),true,(67817/500000)⟩⟩, .regular ⟨.polynomial 40,[204, 44, 10, 203, 212, 7, 146],⟨areaIndex (5,7,9),true,(85191/500000)⟩⟩,
   .regular ⟨.polynomial 41,[205, 2, 11, 202, 213, 200, 147],⟨areaIndex (7,8,9),true,(103441/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 232, 208],⟨areaIndex (0,3,4),true,(160817/500000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 230, 205],⟨areaIndex (0,3,5),true,(2939/8000)⟩⟩, .regular ⟨.polynomial 15,[221, 6, 203],⟨areaIndex (1,4,8),true,(318859/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[220, 7, 201],⟨areaIndex (1,5,7),true,(318859/1000000)⟩⟩, .regular ⟨.polynomial 17,[216, 7, 205],⟨areaIndex (2,4,8),true,(159111/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(159111/500000)⟩, ⟨areaIndex (1,5,7),true,(318859/1000000)⟩, ⟨areaIndex (1,4,8),true,(318859/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(2939/8000)⟩, ⟨areaIndex (0,3,4),true,(160817/500000)⟩, ⟨areaIndex (7,8,9),true,(103441/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(85191/500000)⟩, ⟨areaIndex (0,3,7),true,(67817/500000)⟩, ⟨areaIndex (2,7,8),true,(66111/500000)⟩,
   ⟨areaIndex (1,7,8),true,(132859/1000000)⟩, ⟨areaIndex (0,8,9),true,(80017/500000)⟩, ⟨areaIndex (0,3,8),true,(1451/8000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 18,[214, 8, 203],⟨areaIndex (2,5,7),true,(159111/500000)⟩⟩, .regular ⟨.polynomial 19,[214, 211, 15],⟨areaIndex (3,4,5),true,(19587/62500)⟩⟩,
   .regular ⟨.polynomial 44,[16, 207, 8],⟨areaIndex (4,5,9),true,(195387/500000)⟩⟩, .regular ⟨.polynomial 45,[209, 208, 8],⟨areaIndex (4,8,9),true,(289441/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1],⟨areaIndex (2,5,9),false,(304613/500000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(113349/200000)⟩⟩,
   .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [233, 0] ⟨areaIndex (1,5,9),true,(187623/1000000)⟩, .regular ⟨.polynomial 24,[31],⟨areaIndex (0,2,5),true,(322201/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,5),false,(42913/62500)⟩⟩, .regular ⟨.polynomial 26,[22],⟨areaIndex (2,4,5),false,(872273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[211, 234, 247, 42, 2, 30, 0],⟨areaIndex (2,5,7),false,(153897/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[195, 25, 12, 235, 243, 24, 231],⟨areaIndex (2,3,7),true,(69887/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(69887/500000)⟩, ⟨areaIndex (2,5,7),false,(153897/250000)⟩, ⟨areaIndex (2,4,5),false,(872273/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(42913/62500)⟩, ⟨areaIndex (0,2,5),true,(322201/1000000)⟩, ⟨areaIndex (1,5,9),true,(187623/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(113349/200000)⟩, ⟨areaIndex (2,5,9),false,(304613/500000)⟩, ⟨areaIndex (4,8,9),true,(289441/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(195387/500000)⟩, ⟨areaIndex (3,4,5),true,(19587/62500)⟩, ⟨areaIndex (2,5,7),true,(159111/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[196, 45, 234, 14, 244, 25, 232],⟨areaIndex (2,3,8),true,(213969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[49, 219, 22, 237, 202, 43],⟨areaIndex (1,2,7),false,(12713/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[5, 223, 228, 1, 6, 17],⟨areaIndex (0,5,8),true,(46701/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 224, 229, 2, 33, 30, 199],⟨areaIndex (1,4,8),false,(604657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 225, 230, 3, 29, 6],⟨areaIndex (2,4,8),false,(618677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 226, 231, 4, 170, 197],⟨areaIndex (3,4,8),false,(116569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 227, 232, 5, 236, 16],⟨areaIndex (4,5,8),true,(136449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 33, 18, 236, 266, 45, 263],⟨areaIndex (0,1,7),true,(198797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[3, 226, 28, 237, 249, 203, 49],⟨areaIndex (1,7,9),false,(364091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[10, 224, 29, 235, 209, 7],⟨areaIndex (1,2,8),false,(637481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[11, 225, 30, 236, 251, 204, 1],⟨areaIndex (1,8,9),false,(194007/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[203, 37, 233, 236, 265, 48, 15],⟨areaIndex (0,2,7),true,(141359/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(141359/500000)⟩, ⟨areaIndex (1,8,9),false,(194007/250000)⟩, ⟨areaIndex (1,2,8),false,(637481/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(364091/500000)⟩, ⟨areaIndex (0,1,7),true,(198797/1000000)⟩, ⟨areaIndex (4,5,8),true,(136449/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(116569/250000)⟩, ⟨areaIndex (2,4,8),false,(618677/1000000)⟩, ⟨areaIndex (1,4,8),false,(604657/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46701/500000)⟩, ⟨areaIndex (1,2,7),false,(12713/20000)⟩, ⟨areaIndex (2,3,8),true,(213969/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[6, 230, 232, 237, 40, 47, 34],⟨areaIndex (0,7,9),true,(5171/25000)⟩⟩, .regular ⟨.polynomial 0,[5, 262, 249],⟨areaIndex (0,1,4),true,(384797/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 263, 243],⟨areaIndex (0,2,4),true,(234359/500000)⟩⟩, .regular ⟨.polynomial 53,[38, 12, 236],⟨areaIndex (0,3,5),true,(367777/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[264, 13, 9],⟨areaIndex (0,4,5),true,(322851/1000000)⟩⟩, .regular ⟨.polynomial 47,[266, 4, 234],⟨areaIndex (0,4,9),true,(9821/25000)⟩⟩,
   .regular ⟨.polynomial 29,[277, 248, 22, 48, 228],⟨areaIndex (1,2,5),true,(119947/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 48, 271, 249, 229],⟨areaIndex (2,5,9),true,(115291/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 49, 261, 250, 27],⟨areaIndex (1,2,4),true,(128609/1000000)⟩⟩, .regular ⟨.polynomial 32,[46, 1, 252, 251, 24],⟨areaIndex (2,4,9),true,(14431/125000)⟩⟩,
   .regular ⟨.polynomial 33,[276, 245, 38, 253, 187],⟨areaIndex (0,3,9),true,(167657/1000000)⟩⟩, .regular ⟨.polynomial 49,[260, 246, 47, 33, 193],⟨areaIndex (1,3,4),true,(4819/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(4819/31250)⟩, ⟨areaIndex (0,3,9),true,(167657/1000000)⟩, ⟨areaIndex (2,4,9),true,(14431/125000)⟩,
   ⟨areaIndex (1,2,4),true,(128609/1000000)⟩, ⟨areaIndex (2,5,9),true,(115291/1000000)⟩, ⟨areaIndex (1,2,5),true,(119947/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(9821/25000)⟩, ⟨areaIndex (0,4,5),true,(322851/1000000)⟩, ⟨areaIndex (0,3,5),true,(367777/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(234359/500000)⟩, ⟨areaIndex (0,1,4),true,(384797/1000000)⟩, ⟨areaIndex (0,7,9),true,(5171/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[261, 242, 260, 17, 20],⟨areaIndex (4,5,7),true,(7983/62500)⟩⟩, .regular ⟨.polynomial 35,[255, 248, 3, 35, 195],⟨areaIndex (2,3,4),true,(3199/25000)⟩⟩,
   .regular ⟨.polynomial 54,[30, 247, 10, 252, 29],⟨areaIndex (0,5,8),true,(5841/62500)⟩⟩, .regular ⟨.polynomial 37,[264, 258, 36, 271, 32, 1, 30],⟨areaIndex (1,4,9),true,(181897/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[44, 254, 252, 32, 276, 260, 30],⟨areaIndex (0,3,8),true,(181843/1000000)⟩⟩, .regular ⟨.polynomial 50,[277, 9, 37, 33, 11, 255, 31],⟨areaIndex (0,8,9),true,(161089/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[266, 251, 248, 269, 44, 252, 222],⟨areaIndex (1,7,8),true,(132881/1000000)⟩⟩, .regular ⟨.polynomial 10,[260, 252, 249, 263, 43, 253, 223],⟨areaIndex (2,7,8),true,(33061/250000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 254, 15, 32, 36, 257, 34],⟨areaIndex (0,3,7),true,(6803/50000)⟩⟩, .regular ⟨.polynomial 40,[256, 44, 11, 255, 264, 8, 198],⟨areaIndex (5,7,9),true,(8531/50000)⟩⟩,
   .regular ⟨.polynomial 41,[257, 2, 12, 254, 265, 252, 199],⟨areaIndex (7,8,9),true,(103543/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 284, 260],⟨areaIndex (0,3,4),true,(16103/50000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(16103/50000)⟩, ⟨areaIndex (7,8,9),true,(103543/1000000)⟩, ⟨areaIndex (5,7,9),true,(8531/50000)⟩,
   ⟨areaIndex (0,3,7),true,(6803/50000)⟩, ⟨areaIndex (2,7,8),true,(33061/250000)⟩, ⟨areaIndex (1,7,8),true,(132881/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(161089/1000000)⟩, ⟨areaIndex (0,3,8),true,(181843/1000000)⟩, ⟨areaIndex (1,4,9),true,(181897/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5841/62500)⟩, ⟨areaIndex (2,3,4),true,(3199/25000)⟩, ⟨areaIndex (4,5,7),true,(7983/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[7, 9, 257],⟨areaIndex (0,3,5),true,(368299/1000000)⟩⟩, .regular ⟨.polynomial 14,[285, 10, 30],⟨areaIndex (0,4,5),true,(64581/200000)⟩⟩,
   .regular ⟨.polynomial 15,[274, 7, 256],⟨areaIndex (1,4,8),true,(318881/1000000)⟩⟩, .regular ⟨.polynomial 16,[273, 8, 254],⟨areaIndex (1,5,7),true,(318881/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[269, 8, 258],⟨areaIndex (2,4,8),true,(79561/250000)⟩⟩, .regular ⟨.polynomial 18,[267, 9, 256],⟨areaIndex (2,5,7),true,(79561/250000)⟩⟩,
   .regular ⟨.polynomial 19,[267, 264, 17],⟨areaIndex (3,4,5),true,(4902/15625)⟩⟩, .regular ⟨.polynomial 44,[18, 260, 9],⟨areaIndex (4,5,9),true,(97837/250000)⟩⟩,
   .regular ⟨.polynomial 45,[262, 261, 9],⟨areaIndex (4,8,9),true,(289543/1000000)⟩⟩, .regular ⟨.polynomial 46,[1],⟨areaIndex (2,5,9),false,(152163/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(566409/1000000)⟩⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [286, 0] ⟨areaIndex (1,5,9),true,(187761/1000000)⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(187761/1000000)⟩, ⟨areaIndex (3,5,9),false,(566409/1000000)⟩, ⟨areaIndex (2,5,9),false,(152163/250000)⟩,
   ⟨areaIndex (4,8,9),true,(289543/1000000)⟩, ⟨areaIndex (4,5,9),true,(97837/250000)⟩, ⟨areaIndex (3,4,5),true,(4902/15625)⟩,
   ⟨areaIndex (2,5,7),true,(79561/250000)⟩, ⟨areaIndex (2,4,8),true,(79561/250000)⟩, ⟨areaIndex (1,5,7),true,(318881/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(318881/1000000)⟩, ⟨areaIndex (0,4,5),true,(64581/200000)⟩, ⟨areaIndex (0,3,5),true,(368299/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[10],⟨areaIndex (0,2,5),true,(64581/200000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,5),false,(10723/15625)⟩⟩,
   .regular ⟨.polynomial 26,[24],⟨areaIndex (2,4,5),false,(21801/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[264, 287, 300, 43, 2, 32, 0],⟨areaIndex (2,5,7),false,(61519/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[248, 27, 12, 288, 296, 26, 284],⟨areaIndex (2,3,7),true,(139859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[249, 46, 287, 14, 297, 27, 285],⟨areaIndex (2,3,8),true,(107001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[50, 272, 23, 290, 255, 44],⟨areaIndex (1,2,7),false,(31763/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[5, 276, 281, 1, 6, 18],⟨areaIndex (0,5,8),true,(23417/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 277, 282, 2, 35, 32, 252],⟨areaIndex (1,4,8),false,(302159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 278, 283, 3, 31, 6],⟨areaIndex (2,4,8),false,(618351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 279, 284, 4, 223, 250],⟨areaIndex (3,4,8),false,(466219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 280, 285, 5, 289, 16],⟨areaIndex (4,5,8),true,(68281/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(68281/500000)⟩, ⟨areaIndex (3,4,8),false,(466219/1000000)⟩, ⟨areaIndex (2,4,8),false,(618351/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(302159/500000)⟩, ⟨areaIndex (0,5,8),true,(23417/250000)⟩, ⟨areaIndex (1,2,7),false,(31763/50000)⟩,
   ⟨areaIndex (2,3,8),true,(107001/500000)⟩, ⟨areaIndex (2,3,7),true,(139859/1000000)⟩, ⟨areaIndex (2,5,7),false,(61519/100000)⟩,
   ⟨areaIndex (2,4,5),false,(21801/25000)⟩, ⟨areaIndex (2,3,5),false,(10723/15625)⟩, ⟨areaIndex (0,2,5),true,(64581/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 35, 18, 289, 319, 46, 316],⟨areaIndex (0,1,7),true,(3117/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[10, 1, 287, 20, 232, 15],⟨areaIndex (2,8,9),false,(24053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[4, 280, 30, 291, 303, 257, 51],⟨areaIndex (1,7,9),false,(364013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[5, 281, 31, 292, 234, 1],⟨areaIndex (2,7,9),false,(37127/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[12, 279, 32, 290, 264, 9],⟨areaIndex (1,2,8),false,(159333/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[13, 280, 33, 291, 306, 259, 2],⟨areaIndex (1,8,9),false,(193969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[14, 281, 34, 292, 20, 2],⟨areaIndex (2,8,9),false,(96151/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[259, 42, 289, 292, 321, 52, 18],⟨areaIndex (0,2,7),true,(141469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[9, 286, 288, 293, 45, 50, 38],⟨areaIndex (0,7,9),true,(52157/250000)⟩⟩, .regular ⟨.polynomial 0,[8, 318, 305],⟨areaIndex (0,1,4),true,(24093/62500)⟩⟩,
   .regular ⟨.polynomial 27,[2, 319, 299],⟨areaIndex (0,2,4),true,(234469/500000)⟩⟩, .regular ⟨.polynomial 53,[42, 15, 292],⟨areaIndex (0,3,5),true,(368511/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(368511/1000000)⟩, ⟨areaIndex (0,2,4),true,(234469/500000)⟩, ⟨areaIndex (0,1,4),true,(24093/62500)⟩,
   ⟨areaIndex (0,7,9),true,(52157/250000)⟩, ⟨areaIndex (0,2,7),true,(141469/500000)⟩, ⟨areaIndex (2,8,9),false,(96151/200000)⟩,
   ⟨areaIndex (1,8,9),false,(193969/250000)⟩, ⟨areaIndex (1,2,8),false,(159333/250000)⟩, ⟨areaIndex (2,7,9),false,(37127/100000)⟩,
   ⟨areaIndex (1,7,9),false,(364013/500000)⟩, ⟨areaIndex (2,8,9),false,(24053/50000)⟩, ⟨areaIndex (0,1,7),true,(3117/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[320, 16, 12],⟨areaIndex (0,4,5),true,(32323/100000)⟩⟩, .regular ⟨.polynomial 47,[322, 4, 290],⟨areaIndex (0,4,9),true,(98657/250000)⟩⟩,
   .regular ⟨.polynomial 29,[333, 304, 25, 53, 284],⟨areaIndex (1,2,5),true,(120319/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 53, 327, 305, 285],⟨areaIndex (2,5,9),true,(57749/500000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 54, 317, 306, 30],⟨areaIndex (1,2,4),true,(64431/500000)⟩⟩, .regular ⟨.polynomial 32,[51, 1, 308, 307, 27],⟨areaIndex (2,4,9),true,(57791/500000)⟩⟩,
   .regular ⟨.polynomial 33,[332, 301, 42, 309, 243],⟨areaIndex (0,3,9),true,(83893/500000)⟩⟩, .regular ⟨.polynomial 49,[316, 302, 51, 36, 249],⟨areaIndex (1,3,4),true,(77247/500000)⟩⟩,
   .regular ⟨.polynomial 34,[317, 298, 316, 20, 23],⟨areaIndex (4,5,7),true,(127817/1000000)⟩⟩, .regular ⟨.polynomial 35,[311, 304, 3, 38, 251],⟨areaIndex (2,3,4),true,(128063/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[33, 303, 10, 308, 32],⟨areaIndex (0,5,8),true,(93697/1000000)⟩⟩, .regular ⟨.polynomial 37,[320, 314, 39, 327, 35, 1, 33],⟨areaIndex (1,4,9),true,(91059/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(91059/500000)⟩, ⟨areaIndex (0,5,8),true,(93697/1000000)⟩, ⟨areaIndex (2,3,4),true,(128063/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(127817/1000000)⟩, ⟨areaIndex (1,3,4),true,(77247/500000)⟩, ⟨areaIndex (0,3,9),true,(83893/500000)⟩,
   ⟨areaIndex (2,4,9),true,(57791/500000)⟩, ⟨areaIndex (1,2,4),true,(64431/500000)⟩, ⟨areaIndex (2,5,9),true,(57749/500000)⟩,
   ⟨areaIndex (1,2,5),true,(120319/1000000)⟩, ⟨areaIndex (0,4,9),true,(98657/250000)⟩, ⟨areaIndex (0,4,5),true,(32323/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[48, 310, 308, 35, 332, 316, 33],⟨areaIndex (0,3,8),true,(182163/1000000)⟩⟩, .regular ⟨.polynomial 50,[333, 9, 40, 36, 11, 311, 34],⟨areaIndex (0,8,9),true,(161617/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[322, 307, 304, 325, 47, 308, 278],⟨areaIndex (1,7,8),true,(26577/200000)⟩⟩, .regular ⟨.polynomial 10,[316, 308, 305, 319, 46, 309, 279],⟨areaIndex (2,7,8),true,(132247/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 310, 15, 35, 39, 313, 37],⟨areaIndex (0,3,7),true,(136287/1000000)⟩⟩, .regular ⟨.polynomial 40,[312, 47, 11, 311, 320, 8, 254],⟨areaIndex (5,7,9),true,(34139/200000)⟩⟩,
   .regular ⟨.polynomial 41,[313, 2, 12, 310, 321, 308, 255],⟨areaIndex (7,8,9),true,(20717/200000)⟩⟩, .regular ⟨.polynomial 13,[2, 340, 316],⟨areaIndex (0,3,4),true,(322287/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 9, 313],⟨areaIndex (0,3,5),true,(18443/50000)⟩⟩, .regular ⟨.polynomial 14,[341, 10, 33],⟨areaIndex (0,4,5),true,(323259/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[330, 7, 312],⟨areaIndex (1,4,8),true,(63777/200000)⟩⟩, .regular ⟨.polynomial 16,[329, 8, 310],⟨areaIndex (1,5,7),true,(63777/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(63777/200000)⟩, ⟨areaIndex (1,4,8),true,(63777/200000)⟩, ⟨areaIndex (0,4,5),true,(323259/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(18443/50000)⟩, ⟨areaIndex (0,3,4),true,(322287/1000000)⟩, ⟨areaIndex (7,8,9),true,(20717/200000)⟩,
   ⟨areaIndex (5,7,9),true,(34139/200000)⟩, ⟨areaIndex (0,3,7),true,(136287/1000000)⟩, ⟨areaIndex (2,7,8),true,(132247/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26577/200000)⟩, ⟨areaIndex (0,8,9),true,(161617/1000000)⟩, ⟨areaIndex (0,3,8),true,(182163/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 17,[325, 8, 314],⟨areaIndex (2,4,8),true,(318247/1000000)⟩⟩, .regular ⟨.polynomial 18,[323, 9, 312],⟨areaIndex (2,5,7),true,(318247/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[323, 320, 17],⟨areaIndex (3,4,5),true,(313817/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 316, 9],⟨areaIndex (4,5,9),true,(48939/125000)⟩⟩,
   .regular ⟨.polynomial 45,[318, 317, 9],⟨areaIndex (4,8,9),true,(57917/200000)⟩⟩, .regular ⟨.polynomial 46,[1],⟨areaIndex (2,5,9),false,(76061/125000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(7079/12500)⟩⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [342, 0] ⟨areaIndex (1,5,9),true,(93899/500000)⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (0,2,5),true,(323259/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,5),false,(686183/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24],⟨areaIndex (2,4,5),false,(871937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[320, 343, 356, 46, 2, 32, 0],⟨areaIndex (2,5,7),false,(307513/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(307513/500000)⟩, ⟨areaIndex (2,4,5),false,(871937/1000000)⟩, ⟨areaIndex (2,3,5),false,(686183/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(323259/1000000)⟩, ⟨areaIndex (1,5,9),true,(93899/500000)⟩, ⟨areaIndex (3,5,9),false,(7079/12500)⟩,
   ⟨areaIndex (2,5,9),false,(76061/125000)⟩, ⟨areaIndex (4,8,9),true,(57917/200000)⟩, ⟨areaIndex (4,5,9),true,(48939/125000)⟩,
   ⟨areaIndex (3,4,5),true,(313817/1000000)⟩, ⟨areaIndex (2,5,7),true,(318247/1000000)⟩, ⟨areaIndex (2,4,8),true,(318247/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[304, 27, 12, 344, 352, 26, 340],⟨areaIndex (2,3,7),true,(139897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[305, 49, 343, 14, 353, 27, 341],⟨areaIndex (2,3,8),true,(107007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[53, 328, 23, 346, 311, 45],⟨areaIndex (1,2,7),false,(317579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[5, 332, 337, 1, 6, 18],⟨areaIndex (0,5,8),true,(23451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 333, 338, 2, 35, 32, 308],⟨areaIndex (1,4,8),false,(604209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 334, 339, 3, 31, 6],⟨areaIndex (2,4,8),false,(618229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 335, 340, 4, 279, 306],⟨areaIndex (3,4,8),false,(116551/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 336, 341, 5, 345, 16],⟨areaIndex (4,5,8),true,(136591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 35, 18, 345, 375, 46, 372],⟨areaIndex (0,1,7),true,(99877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[3, 335, 29, 346, 358, 312, 51],⟨areaIndex (1,7,9),false,(72797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[4, 336, 30, 347, 289, 51],⟨areaIndex (2,7,9),false,(371053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[11, 334, 31, 345, 319, 8],⟨areaIndex (1,2,8),false,(3983/6250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(3983/6250)⟩, ⟨areaIndex (2,7,9),false,(371053/1000000)⟩, ⟨areaIndex (1,7,9),false,(72797/100000)⟩,
   ⟨areaIndex (0,1,7),true,(99877/500000)⟩, ⟨areaIndex (4,5,8),true,(136591/1000000)⟩, ⟨areaIndex (3,4,8),false,(116551/250000)⟩,
   ⟨areaIndex (2,4,8),false,(618229/1000000)⟩, ⟨areaIndex (1,4,8),false,(604209/1000000)⟩, ⟨areaIndex (0,5,8),true,(23451/250000)⟩,
   ⟨areaIndex (1,2,7),false,(317579/500000)⟩, ⟨areaIndex (2,3,8),true,(107007/500000)⟩, ⟨areaIndex (2,3,7),true,(139897/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[12, 335, 32, 346, 361, 314, 2],⟨areaIndex (1,8,9),false,(155163/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[13, 336, 33, 347, 19, 2],⟨areaIndex (2,8,9),false,(240287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[314, 41, 344, 347, 376, 51, 17],⟨areaIndex (0,2,7),true,(28303/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[8, 341, 343, 348, 44, 49, 37],⟨areaIndex (0,7,9),true,(209329/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 373, 360],⟨areaIndex (0,1,4),true,(192877/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 374, 354],⟨areaIndex (0,2,4),true,(46903/100000)⟩⟩,
   .regular ⟨.polynomial 53,[41, 14, 347],⟨areaIndex (0,3,5),true,(368967/1000000)⟩⟩, .regular ⟨.polynomial 28,[375, 15, 11],⟨areaIndex (0,4,5),true,(64679/200000)⟩⟩,
   .regular ⟨.polynomial 47,[377, 4, 345],⟨areaIndex (0,4,9),true,(395329/1000000)⟩⟩, .regular ⟨.polynomial 29,[388, 359, 24, 52, 339],⟨areaIndex (1,2,5),true,(120463/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 52, 382, 360, 340],⟨areaIndex (2,5,9),true,(115593/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 53, 372, 361, 29],⟨areaIndex (1,2,4),true,(128951/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(128951/1000000)⟩, ⟨areaIndex (2,5,9),true,(115593/1000000)⟩, ⟨areaIndex (1,2,5),true,(120463/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(395329/1000000)⟩, ⟨areaIndex (0,4,5),true,(64679/200000)⟩, ⟨areaIndex (0,3,5),true,(368967/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(46903/100000)⟩, ⟨areaIndex (0,1,4),true,(192877/500000)⟩, ⟨areaIndex (0,7,9),true,(209329/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(28303/100000)⟩, ⟨areaIndex (2,8,9),false,(240287/500000)⟩, ⟨areaIndex (1,8,9),false,(155163/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[50, 1, 363, 362, 26],⟨areaIndex (2,4,9),true,(7227/62500)⟩⟩, .regular ⟨.polynomial 33,[387, 356, 41, 364, 298],⟨areaIndex (0,3,9),true,(33571/200000)⟩⟩,
   .regular ⟨.polynomial 49,[371, 357, 50, 35, 304],⟨areaIndex (1,3,4),true,(77301/500000)⟩⟩, .regular ⟨.polynomial 34,[372, 353, 371, 19, 22],⟨areaIndex (4,5,7),true,(31961/250000)⟩⟩,
   .regular ⟨.polynomial 35,[366, 359, 3, 37, 306],⟨areaIndex (2,3,4),true,(4003/31250)⟩⟩, .regular ⟨.polynomial 54,[32, 358, 10, 363, 31],⟨areaIndex (0,5,8),true,(93819/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[375, 369, 38, 382, 34, 1, 32],⟨areaIndex (1,4,9),true,(182179/1000000)⟩⟩, .regular ⟨.polynomial 51,[47, 365, 363, 34, 387, 371, 32],⟨areaIndex (0,3,8),true,(91161/500000)⟩⟩,
   .regular ⟨.polynomial 50,[388, 9, 39, 35, 11, 366, 33],⟨areaIndex (0,8,9),true,(80927/500000)⟩⟩, .regular ⟨.polynomial 10,[370, 362, 359, 373, 44, 363, 333],⟨areaIndex (2,7,8),true,(16531/125000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 364, 14, 33, 37, 367, 35],⟨areaIndex (0,3,7),true,(136391/1000000)⟩⟩, .regular ⟨.polynomial 40,[366, 45, 10, 365, 374, 7, 308],⟨areaIndex (5,7,9),true,(170719/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(170719/1000000)⟩, ⟨areaIndex (0,3,7),true,(136391/1000000)⟩, ⟨areaIndex (2,7,8),true,(16531/125000)⟩,
   ⟨areaIndex (0,8,9),true,(80927/500000)⟩, ⟨areaIndex (0,3,8),true,(91161/500000)⟩, ⟨areaIndex (1,4,9),true,(182179/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93819/1000000)⟩, ⟨areaIndex (2,3,4),true,(4003/31250)⟩, ⟨areaIndex (4,5,7),true,(31961/250000)⟩,
   ⟨areaIndex (1,3,4),true,(77301/500000)⟩, ⟨areaIndex (0,3,9),true,(33571/200000)⟩, ⟨areaIndex (2,4,9),true,(7227/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[367, 2, 11, 364, 375, 362, 309],⟨areaIndex (7,8,9),true,(259/2500)⟩⟩, .regular ⟨.polynomial 13,[2, 394, 370],⟨areaIndex (0,3,4),true,(322391/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 8, 367],⟨areaIndex (0,3,5),true,(369141/1000000)⟩⟩, .regular ⟨.polynomial 14,[395, 9, 31],⟨areaIndex (0,4,5),true,(32341/100000)⟩⟩,
   .regular ⟨.polynomial 17,[377, 6, 366],⟨areaIndex (2,4,8),true,(39781/125000)⟩⟩, .regular ⟨.polynomial 18,[375, 7, 364],⟨areaIndex (2,5,7),true,(39781/125000)⟩⟩,
   .regular ⟨.polynomial 19,[375, 372, 14],⟨areaIndex (3,4,5),true,(78461/250000)⟩⟩, .regular ⟨.polynomial 44,[15, 368, 7],⟨areaIndex (4,5,9),true,(391563/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[370, 369, 7],⟨areaIndex (4,8,9),true,(181/625)⟩⟩, .regular ⟨.polynomial 46,[1],⟨areaIndex (2,5,9),false,(608437/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(566293/1000000)⟩⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [394, 0] ⟨areaIndex (1,5,9),true,(187809/1000000)⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(187809/1000000)⟩, ⟨areaIndex (3,5,9),false,(566293/1000000)⟩, ⟨areaIndex (2,5,9),false,(608437/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(181/625)⟩, ⟨areaIndex (4,5,9),true,(391563/1000000)⟩, ⟨areaIndex (3,4,5),true,(78461/250000)⟩,
   ⟨areaIndex (2,5,7),true,(39781/125000)⟩, ⟨areaIndex (2,4,8),true,(39781/125000)⟩, ⟨areaIndex (0,4,5),true,(32341/100000)⟩,
   ⟨areaIndex (0,3,5),true,(369141/1000000)⟩, ⟨areaIndex (0,3,4),true,(322391/1000000)⟩, ⟨areaIndex (7,8,9),true,(259/2500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(32341/100000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,5),false,(171539/250000)⟩⟩,
   .regular ⟨.polynomial 26,[21],⟨areaIndex (2,4,5),false,(27247/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[372, 395, 408, 42, 2, 29, 0],⟨areaIndex (2,5,7),false,(307483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[356, 24, 64, 396, 404, 23, 392],⟨areaIndex (2,3,7),true,(139909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[357, 45, 395, 66, 405, 24, 393],⟨areaIndex (2,3,8),true,(107009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[49, 380, 75, 398, 363, 42],⟨areaIndex (1,2,7),false,(5081/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[5, 384, 389, 1, 6, 16],⟨areaIndex (0,5,8),true,(46933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 385, 390, 2, 32, 29, 360],⟨areaIndex (1,4,8),false,(151043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 386, 391, 3, 28, 6],⟨areaIndex (2,4,8),false,(618191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 387, 392, 4, 331, 358],⟨areaIndex (3,4,8),false,(466199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 388, 393, 5, 397, 16],⟨areaIndex (4,5,8),true,(683/5000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(683/5000)⟩, ⟨areaIndex (3,4,8),false,(466199/1000000)⟩, ⟨areaIndex (2,4,8),false,(618191/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(151043/250000)⟩, ⟨areaIndex (0,5,8),true,(46933/500000)⟩, ⟨areaIndex (1,2,7),false,(5081/8000)⟩,
   ⟨areaIndex (2,3,8),true,(107009/500000)⟩, ⟨areaIndex (2,3,7),true,(139909/1000000)⟩, ⟨areaIndex (2,5,7),false,(307483/500000)⟩,
   ⟨areaIndex (2,4,5),false,(27247/31250)⟩, ⟨areaIndex (2,3,5),false,(171539/250000)⟩, ⟨areaIndex (0,2,5),true,(32341/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 32, 18, 397, 427, 43, 424],⟨areaIndex (0,1,7),true,(12491/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[3, 387, 27, 398, 410, 364, 48],⟨areaIndex (1,7,9),false,(727951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[4, 388, 28, 399, 341, 48],⟨areaIndex (2,7,9),false,(370931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[11, 386, 29, 397, 371, 8],⟨areaIndex (1,2,8),false,(637261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[12, 387, 30, 398, 413, 366, 2],⟨areaIndex (1,8,9),false,(48487/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[13, 388, 31, 399, 19, 2],⟨areaIndex (2,8,9),false,(480507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[366, 38, 396, 399, 428, 48, 17],⟨areaIndex (0,2,7),true,(283069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[8, 393, 395, 400, 41, 46, 34],⟨areaIndex (0,7,9),true,(104813/500000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 425, 412],⟨areaIndex (0,1,4),true,(6029/15625)⟩⟩, .regular ⟨.polynomial 27,[2, 426, 406],⟨areaIndex (0,2,4),true,(469069/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[38, 14, 399],⟨areaIndex (0,3,5),true,(92297/250000)⟩⟩, .regular ⟨.polynomial 28,[427, 15, 11],⟨areaIndex (0,4,5),true,(161733/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(161733/500000)⟩, ⟨areaIndex (0,3,5),true,(92297/250000)⟩, ⟨areaIndex (0,2,4),true,(469069/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(6029/15625)⟩, ⟨areaIndex (0,7,9),true,(104813/500000)⟩, ⟨areaIndex (0,2,7),true,(283069/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(480507/1000000)⟩, ⟨areaIndex (1,8,9),false,(48487/62500)⟩, ⟨areaIndex (1,2,8),false,(637261/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(370931/1000000)⟩, ⟨areaIndex (1,7,9),false,(727951/1000000)⟩, ⟨areaIndex (0,1,7),true,(12491/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 47,[429, 4, 397],⟨areaIndex (0,4,9),true,(197813/500000)⟩⟩, .regular ⟨.polynomial 29,[440, 411, 24, 49, 391],⟨areaIndex (1,2,5),true,(60259/500000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 49, 434, 412, 392],⟨areaIndex (2,5,9),true,(7227/62500)⟩⟩, .regular ⟨.polynomial 3,[1, 50, 424, 413, 29],⟨areaIndex (1,2,4),true,(64491/500000)⟩⟩,
   .regular ⟨.polynomial 32,[47, 1, 415, 414, 26],⟨areaIndex (2,4,9),true,(2313/20000)⟩⟩, .regular ⟨.polynomial 33,[439, 408, 39, 416, 350],⟨areaIndex (0,3,9),true,(167887/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[423, 409, 47, 35, 356],⟨areaIndex (1,3,4),true,(154633/1000000)⟩⟩, .regular ⟨.polynomial 34,[424, 405, 423, 19, 22],⟨areaIndex (4,5,7),true,(127853/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[418, 411, 3, 37, 358],⟨areaIndex (2,3,4),true,(128107/1000000)⟩⟩, .regular ⟨.polynomial 54,[32, 410, 10, 415, 31],⟨areaIndex (0,5,8),true,(93873/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[427, 421, 38, 434, 34, 1, 32],⟨areaIndex (1,4,9),true,(182199/1000000)⟩⟩, .regular ⟨.polynomial 51,[45, 417, 415, 34, 439, 423, 32],⟨areaIndex (0,3,8),true,(45597/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(45597/250000)⟩, ⟨areaIndex (1,4,9),true,(182199/1000000)⟩, ⟨areaIndex (0,5,8),true,(93873/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(128107/1000000)⟩, ⟨areaIndex (4,5,7),true,(127853/1000000)⟩, ⟨areaIndex (1,3,4),true,(154633/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(167887/1000000)⟩, ⟨areaIndex (2,4,9),true,(2313/20000)⟩, ⟨areaIndex (1,2,4),true,(64491/500000)⟩,
   ⟨areaIndex (2,5,9),true,(7227/62500)⟩, ⟨areaIndex (1,2,5),true,(60259/500000)⟩, ⟨areaIndex (0,4,9),true,(197813/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[440, 9, 39, 35, 11, 418, 33],⟨areaIndex (0,8,9),true,(161951/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 415, 13, 32, 36, 418, 34],⟨areaIndex (0,3,7),true,(8527/62500)⟩⟩,
   .regular ⟨.polynomial 40,[417, 44, 9, 416, 425, 6, 359],⟨areaIndex (5,7,9),true,(21341/125000)⟩⟩, .regular ⟨.polynomial 41,[418, 53, 10, 415, 426, 413, 360],⟨areaIndex (7,8,9),true,(51803/500000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 445, 421],⟨areaIndex (0,3,4),true,(5038/15625)⟩⟩, .regular ⟨.polynomial 52,[5, 7, 418],⟨areaIndex (0,3,5),true,(369261/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[446, 8, 30],⟨areaIndex (0,4,5),true,(323473/1000000)⟩⟩, .regular ⟨.polynomial 19,[424, 421, 11],⟨areaIndex (3,4,5),true,(313853/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 417, 5],⟨areaIndex (4,5,9),true,(391581/1000000)⟩⟩, .regular ⟨.polynomial 45,[419, 418, 5],⟨areaIndex (4,8,9),true,(144803/500000)⟩⟩,
   .regular ⟨.polynomial 46,[1],⟨areaIndex (2,5,9),false,(608419/1000000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(141571/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(141571/250000)⟩, ⟨areaIndex (2,5,9),false,(608419/1000000)⟩, ⟨areaIndex (4,8,9),true,(144803/500000)⟩,
   ⟨areaIndex (4,5,9),true,(391581/1000000)⟩, ⟨areaIndex (3,4,5),true,(313853/1000000)⟩, ⟨areaIndex (0,4,5),true,(323473/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(369261/1000000)⟩, ⟨areaIndex (0,3,4),true,(5038/15625)⟩, ⟨areaIndex (7,8,9),true,(51803/500000)⟩,
   ⟨areaIndex (5,7,9),true,(21341/125000)⟩, ⟨areaIndex (0,3,7),true,(8527/62500)⟩, ⟨areaIndex (0,8,9),true,(161951/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [443, 0] ⟨areaIndex (1,5,9),true,(187813/1000000)⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (0,2,5),true,(323473/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,5),false,(686147/1000000)⟩⟩, .regular ⟨.polynomial 26,[18],⟨areaIndex (2,4,5),false,(871893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[421, 444, 457, 39, 2, 26, 0],⟨areaIndex (2,5,7),false,(19217/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[405, 21, 113, 445, 453, 20, 441],⟨areaIndex (2,3,7),true,(139913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[406, 42, 444, 115, 454, 21, 442],⟨areaIndex (2,3,8),true,(214019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[46, 429, 124, 447, 412, 39],⟨areaIndex (1,2,7),false,(635113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[5, 433, 438, 1, 6, 14],⟨areaIndex (0,5,8),true,(23473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[6, 434, 439, 2, 29, 26, 409],⟨areaIndex (1,4,8),false,(1888/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 435, 440, 3, 25, 6],⟨areaIndex (2,4,8),false,(309089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[8, 436, 441, 4, 380, 407],⟨areaIndex (3,4,8),false,(233099/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(233099/500000)⟩, ⟨areaIndex (2,4,8),false,(309089/500000)⟩, ⟨areaIndex (1,4,8),false,(1888/3125)⟩,
   ⟨areaIndex (0,5,8),true,(23473/250000)⟩, ⟨areaIndex (1,2,7),false,(635113/1000000)⟩, ⟨areaIndex (2,3,8),true,(214019/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(139913/1000000)⟩, ⟨areaIndex (2,5,7),false,(19217/31250)⟩, ⟨areaIndex (2,4,5),false,(871893/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(686147/1000000)⟩, ⟨areaIndex (0,2,5),true,(323473/1000000)⟩, ⟨areaIndex (1,5,9),true,(187813/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[9, 437, 442, 5, 446, 16],⟨areaIndex (4,5,8),true,(136603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[10, 438, 443, 6, 388, 440, 387],⟨areaIndex (4,8,9),false,(602631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 30, 68, 447, 477, 41, 474],⟨areaIndex (0,1,7),true,(99947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[4, 437, 77, 448, 460, 414, 46],⟨areaIndex (1,7,9),false,(90993/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[5, 438, 78, 449, 391, 46],⟨areaIndex (2,7,9),false,(185443/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[12, 436, 79, 447, 421, 9],⟨areaIndex (1,2,8),false,(318627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[13, 437, 80, 448, 463, 416, 2],⟨areaIndex (1,8,9),false,(96973/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[14, 438, 81, 449, 20, 2],⟨areaIndex (2,8,9),false,(480483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[416, 36, 446, 449, 478, 46, 18],⟨areaIndex (0,2,7),true,(56617/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[9, 443, 445, 450, 39, 44, 32],⟨areaIndex (0,7,9),true,(839/4000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 475, 462],⟨areaIndex (0,1,4),true,(192947/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 476, 456],⟨areaIndex (0,2,4),true,(93817/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(93817/200000)⟩, ⟨areaIndex (0,1,4),true,(192947/500000)⟩, ⟨areaIndex (0,7,9),true,(839/4000)⟩,
   ⟨areaIndex (0,2,7),true,(56617/200000)⟩, ⟨areaIndex (2,8,9),false,(480483/1000000)⟩, ⟨areaIndex (1,8,9),false,(96973/125000)⟩,
   ⟨areaIndex (1,2,8),false,(318627/500000)⟩, ⟨areaIndex (2,7,9),false,(185443/500000)⟩, ⟨areaIndex (1,7,9),false,(90993/125000)⟩,
   ⟨areaIndex (0,1,7),true,(99947/500000)⟩, ⟨areaIndex (4,8,9),false,(602631/1000000)⟩, ⟨areaIndex (4,5,8),true,(136603/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 53,[36, 15, 449],⟨areaIndex (0,3,5),true,(1154/3125)⟩⟩, .regular ⟨.polynomial 28,[477, 16, 12],⟨areaIndex (0,4,5),true,(64699/200000)⟩⟩,
   .regular ⟨.polynomial 47,[479, 4, 447],⟨areaIndex (0,4,9),true,(1583/4000)⟩⟩, .regular ⟨.polynomial 29,[490, 461, 25, 47, 441],⟨areaIndex (1,2,5),true,(60269/500000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 47, 484, 462, 442],⟨areaIndex (2,5,9),true,(57823/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 48, 474, 463, 30],⟨areaIndex (1,2,4),true,(128993/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[45, 1, 465, 464, 27],⟨areaIndex (2,4,9),true,(14457/125000)⟩⟩, .regular ⟨.polynomial 33,[489, 458, 38, 466, 400],⟨areaIndex (0,3,9),true,(167899/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[468, 459, 467, 36, 401],⟨areaIndex (3,5,9),true,(222221/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 460, 468, 461, 402],⟨areaIndex (3,8,9),true,(149839/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[475, 461, 47, 38, 408],⟨areaIndex (1,3,4),true,(154643/1000000)⟩⟩, .regular ⟨.polynomial 34,[476, 457, 475, 22, 25],⟨areaIndex (4,5,7),true,(7991/62500)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(7991/62500)⟩, ⟨areaIndex (1,3,4),true,(154643/1000000)⟩, ⟨areaIndex (3,8,9),true,(149839/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(222221/1000000)⟩, ⟨areaIndex (0,3,9),true,(167899/1000000)⟩, ⟨areaIndex (2,4,9),true,(14457/125000)⟩,
   ⟨areaIndex (1,2,4),true,(128993/1000000)⟩, ⟨areaIndex (2,5,9),true,(57823/500000)⟩, ⟨areaIndex (1,2,5),true,(60269/500000)⟩,
   ⟨areaIndex (0,4,9),true,(1583/4000)⟩, ⟨areaIndex (0,4,5),true,(64699/200000)⟩, ⟨areaIndex (0,3,5),true,(1154/3125)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 35,[470, 463, 5, 40, 410],⟨areaIndex (2,3,4),true,(128111/1000000)⟩⟩, .regular ⟨.polynomial 54,[35, 462, 12, 467, 34],⟨areaIndex (0,5,8),true,(18779/200000)⟩⟩,
   .regular ⟨.polynomial 37,[479, 473, 41, 486, 37, 1, 35],⟨areaIndex (1,4,9),true,(36441/200000)⟩⟩, .regular ⟨.polynomial 51,[46, 469, 467, 37, 491, 475, 35],⟨areaIndex (0,3,8),true,(36483/200000)⟩⟩,
   .regular ⟨.polynomial 50,[492, 11, 42, 38, 13, 470, 36],⟨areaIndex (0,8,9),true,(161991/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 467, 15, 35, 39, 470, 37],⟨areaIndex (0,3,7),true,(136449/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[469, 96, 11, 468, 477, 6, 411],⟨areaIndex (5,7,9),true,(17073/100000)⟩⟩, .regular ⟨.polynomial 41,[470, 105, 12, 467, 478, 465, 412],⟨areaIndex (7,8,9),true,(12951/125000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 497, 473],⟨areaIndex (0,3,4),true,(322449/1000000)⟩⟩, .regular ⟨.polynomial 52,[5, 7, 470],⟨areaIndex (0,3,5),true,(36931/100000)⟩⟩,
   .regular ⟨.polynomial 14,[498, 8, 33],⟨areaIndex (0,4,5),true,(161749/500000)⟩⟩, .regular ⟨.polynomial 57,[447, 487, 11],⟨areaIndex (1,5,7),false,(660721/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(660721/1000000)⟩, ⟨areaIndex (0,4,5),true,(161749/500000)⟩, ⟨areaIndex (0,3,5),true,(36931/100000)⟩,
   ⟨areaIndex (0,3,4),true,(322449/1000000)⟩, ⟨areaIndex (7,8,9),true,(12951/125000)⟩, ⟨areaIndex (5,7,9),true,(17073/100000)⟩,
   ⟨areaIndex (0,3,7),true,(136449/1000000)⟩, ⟨areaIndex (0,8,9),true,(161991/1000000)⟩, ⟨areaIndex (0,3,8),true,(36483/200000)⟩,
   ⟨areaIndex (1,4,9),true,(36441/200000)⟩, ⟨areaIndex (0,5,8),true,(18779/200000)⟩, ⟨areaIndex (2,3,4),true,(128111/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 19,[477, 474, 12],⟨areaIndex (3,4,5),true,(4904/15625)⟩⟩, .regular ⟨.polynomial 44,[13, 470, 6],⟨areaIndex (4,5,9),true,(195793/500000)⟩⟩,
   .regular ⟨.polynomial 45,[472, 471, 6],⟨areaIndex (4,8,9),true,(36201/125000)⟩⟩, .regular ⟨.polynomial 46,[1],⟨areaIndex (2,5,9),false,(304207/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(566281/1000000)⟩⟩, .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [496, 0] ⟨areaIndex (1,5,9),true,(93907/500000)⟩,
   .support 58 ⟨areaIndex (1,4,8), areaIndex (4,8,9), areaIndex (1,8,9), (1023/1000)⟩ [163, 40] ⟨areaIndex (1,8,9),true,(26207/200000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (0,2,5),true,(161749/500000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,5),false,(10721/15625)⟩⟩, .regular ⟨.polynomial 26,[20],⟨areaIndex (2,4,5),false,(871889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[475, 498, 511, 43, 2, 30, 0],⟨areaIndex (2,5,7),false,(76867/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[459, 23, 167, 499, 507, 22, 495],⟨areaIndex (2,3,7),true,(69957/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(69957/500000)⟩, ⟨areaIndex (2,5,7),false,(76867/125000)⟩, ⟨areaIndex (2,4,5),false,(871889/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(10721/15625)⟩, ⟨areaIndex (0,2,5),true,(161749/500000)⟩, ⟨areaIndex (1,8,9),true,(26207/200000)⟩,
   ⟨areaIndex (1,5,9),true,(93907/500000)⟩, ⟨areaIndex (3,5,9),false,(566281/1000000)⟩, ⟨areaIndex (2,5,9),false,(304207/500000)⟩,
   ⟨areaIndex (4,8,9),true,(36201/125000)⟩, ⟨areaIndex (4,5,9),true,(195793/500000)⟩, ⟨areaIndex (3,4,5),true,(4904/15625)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,0,5, false⟩,[460, 47, 498, 169, 476, 469],⟨areaIndex (0,5,8),false,(227731/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[461, 48, 499, 170, 509, 24, 497],⟨areaIndex (2,3,8),true,(10701/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[52, 484, 179, 502, 467, 44],⟨areaIndex (1,2,7),false,(635109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[15, 482, 180, 501, 479, 458],⟨areaIndex (0,1,8),false,(125783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,2, true⟩,[16, 483, 181, 502, 527, 477, 432],⟨areaIndex (0,2,8),false,(318897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 490, 495, 3, 9, 19],⟨areaIndex (0,5,8),true,(93903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[9, 491, 496, 4, 36, 31, 466],⟨areaIndex (1,4,8),false,(120831/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 492, 497, 5, 30, 9],⟨areaIndex (2,4,8),false,(309087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[11, 493, 498, 6, 437, 464],⟨areaIndex (3,4,8),false,(466197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[12, 494, 499, 7, 503, 20],⟨areaIndex (4,5,8),true,(34151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[13, 495, 500, 8, 445, 497, 444],⟨areaIndex (4,8,9),false,(60263/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[13, 35, 125, 504, 534, 48, 531],⟨areaIndex (0,1,7),true,(199909/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(199909/1000000)⟩, ⟨areaIndex (4,8,9),false,(60263/100000)⟩, ⟨areaIndex (4,5,8),true,(34151/250000)⟩,
   ⟨areaIndex (3,4,8),false,(466197/1000000)⟩, ⟨areaIndex (2,4,8),false,(309087/500000)⟩, ⟨areaIndex (1,4,8),false,(120831/200000)⟩,
   ⟨areaIndex (0,5,8),true,(93903/1000000)⟩, ⟨areaIndex (0,2,8),false,(318897/500000)⟩, ⟨areaIndex (0,1,8),false,(125783/250000)⟩,
   ⟨areaIndex (1,2,7),false,(635109/1000000)⟩, ⟨areaIndex (2,3,8),true,(10701/50000)⟩, ⟨areaIndex (0,5,8),false,(227731/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 36, 126, 505, 507, 499, 39],⟨areaIndex (3,7,9),true,(106783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[5, 495, 135, 506, 518, 472, 54],⟨areaIndex (1,7,9),false,(363971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[6, 496, 136, 507, 449, 54],⟨areaIndex (2,7,9),false,(37087/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[16, 494, 137, 505, 479, 12],⟨areaIndex (1,2,8),false,(159313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[17, 495, 138, 506, 521, 474, 2],⟨areaIndex (1,8,9),false,(775781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[18, 496, 139, 507, 25, 2],⟨areaIndex (2,8,9),false,(120119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[474, 42, 504, 507, 536, 54, 22],⟨areaIndex (0,2,7),true,(70773/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[475, 43, 505, 508, 521, 40, 25],⟨areaIndex (1,7,9),true,(122371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[11, 502, 504, 509, 48, 53, 39],⟨areaIndex (0,7,9),true,(209801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[12, 503, 505, 510, 12],⟨areaIndex (3,4,7),false,(280197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,8, false⟩,[13, 504, 506, 511, 13],⟨areaIndex (3,7,8),false,(280197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,9, false⟩,[14, 505, 507, 512, 510, 12],⟨areaIndex (4,7,9),false,(68729/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(68729/200000)⟩, ⟨areaIndex (3,7,8),false,(280197/1000000)⟩, ⟨areaIndex (3,4,7),false,(280197/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(209801/1000000)⟩, ⟨areaIndex (1,7,9),true,(122371/1000000)⟩, ⟨areaIndex (0,2,7),true,(70773/250000)⟩,
   ⟨areaIndex (2,8,9),false,(120119/250000)⟩, ⟨areaIndex (1,8,9),false,(775781/1000000)⟩, ⟨areaIndex (1,2,8),false,(159313/250000)⟩,
   ⟨areaIndex (2,7,9),false,(37087/100000)⟩, ⟨areaIndex (1,7,9),false,(363971/500000)⟩, ⟨areaIndex (3,7,9),true,(106783/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 59,[26, 506],⟨areaIndex (5,7,8),false,(272039/1000000)⟩⟩, .regular ⟨.polynomial 0,[13, 538, 525],⟨areaIndex (0,1,4),true,(385909/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 539, 519],⟨areaIndex (0,2,4),true,(117273/250000)⟩⟩, .regular ⟨.polynomial 53,[47, 21, 512],⟨areaIndex (0,3,5),true,(184659/500000)⟩⟩,
   .regular ⟨.polynomial 28,[540, 22, 18],⟨areaIndex (0,4,5),true,(323507/1000000)⟩⟩, .regular ⟨.polynomial 47,[542, 8, 510],⟨areaIndex (0,4,9),true,(395801/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[490, 199, 20],⟨areaIndex (1,5,8),false,(53261/125000)⟩⟩, .regular ⟨.polynomial 61,[24, 531, 513],⟨areaIndex (1,7,8),false,(83631/200000)⟩⟩,
   .regular ⟨.polynomial 29,[555, 526, 36, 62, 506],⟨areaIndex (1,2,5),true,(60273/500000)⟩⟩, .regular ⟨.polynomial 62,[507, 36, 37, 56, 527],⟨areaIndex (0,2,3),false,(811881/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[38, 63, 550, 528, 508],⟨areaIndex (2,5,9),true,(28913/250000)⟩⟩, .regular ⟨.polynomial 3,[2, 64, 540, 529, 43],⟨areaIndex (1,2,4),true,(128997/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(128997/1000000)⟩, ⟨areaIndex (2,5,9),true,(28913/250000)⟩, ⟨areaIndex (0,2,3),false,(811881/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(60273/500000)⟩, ⟨areaIndex (1,7,8),false,(83631/200000)⟩, ⟨areaIndex (1,5,8),false,(53261/125000)⟩,
   ⟨areaIndex (0,4,9),true,(395801/1000000)⟩, ⟨areaIndex (0,4,5),true,(323507/1000000)⟩, ⟨areaIndex (0,3,5),true,(184659/500000)⟩,
   ⟨areaIndex (0,2,4),true,(117273/250000)⟩, ⟨areaIndex (0,1,4),true,(385909/1000000)⟩, ⟨areaIndex (5,7,8),false,(272039/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 32,[59, 1, 531, 530, 39],⟨areaIndex (2,4,9),true,(57829/500000)⟩⟩, .regular ⟨.polynomial 32,[40, 472, 60, 2, 531],⟨areaIndex (2,3,9),false,(281187/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[556, 525, 53, 533, 467],⟨areaIndex (0,3,9),true,(33581/200000)⟩⟩, .regular ⟨.polynomial 55,[535, 526, 534, 50, 468],⟨areaIndex (3,5,9),true,(111111/500000)⟩⟩,
   .regular ⟨.polynomial 49,[541, 527, 61, 51, 474],⟨areaIndex (1,3,4),true,(77323/500000)⟩⟩, .regular ⟨.polynomial 34,[542, 523, 541, 31, 34],⟨areaIndex (4,5,7),true,(63929/500000)⟩⟩,
   .regular ⟨.polynomial 35,[536, 529, 5, 53, 476],⟨areaIndex (2,3,4),true,(8007/62500)⟩⟩, .regular ⟨.polynomial 35,[472, 477, 6, 54, 537],⟨areaIndex (3,4,9),false,(294761/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[48, 529, 16, 534, 47],⟨areaIndex (0,5,8),true,(5869/62500)⟩⟩, .regular ⟨.polynomial 63,[49, 214, 535, 19, 0, 9, 505],⟨areaIndex (0,2,8),true,(171467/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[547, 541, 56, 554, 52, 3, 49],⟨areaIndex (1,4,9),true,(182207/1000000)⟩⟩, .regular ⟨.polynomial 51,[62, 537, 535, 51, 559, 543, 49],⟨areaIndex (0,3,8),true,(7297/40000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(7297/40000)⟩, ⟨areaIndex (1,4,9),true,(182207/1000000)⟩, ⟨areaIndex (0,2,8),true,(171467/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5869/62500)⟩, ⟨areaIndex (3,4,9),false,(294761/1000000)⟩, ⟨areaIndex (2,3,4),true,(8007/62500)⟩,
   ⟨areaIndex (4,5,7),true,(63929/500000)⟩, ⟨areaIndex (1,3,4),true,(77323/500000)⟩, ⟨areaIndex (3,5,9),true,(111111/500000)⟩,
   ⟨areaIndex (0,3,9),true,(33581/200000)⟩, ⟨areaIndex (2,3,9),false,(281187/1000000)⟩, ⟨areaIndex (2,4,9),true,(57829/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 64,[516, 51, 63, 13, 535, 52, 542],⟨areaIndex (0,3,9),false,(773089/1000000)⟩⟩, .regular ⟨.polynomial 50,[561, 14, 58, 53, 19, 539, 51],⟨areaIndex (0,8,9),true,(162007/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 540, 538, 17, 219, 546, 52],⟨areaIndex (1,3,8),true,(103851/500000)⟩⟩, .regular ⟨.polynomial 38,[24, 537, 22, 51, 55, 540, 53],⟨areaIndex (0,3,7),true,(27291/200000)⟩⟩,
   .regular ⟨.polynomial 66,[16, 538, 553, 52, 19, 541, 54],⟨areaIndex (1,3,7),true,(27597/200000)⟩⟩, .regular ⟨.polynomial 39,[57, 62, 18, 565, 569, 43, 45],⟨areaIndex (0,5,9),true,(37901/200000)⟩⟩,
   .regular ⟨.polynomial 40,[541, 168, 17, 540, 549, 12, 483],⟨areaIndex (5,7,9),true,(42683/250000)⟩⟩, .regular ⟨.polynomial 13,[3, 568, 544],⟨areaIndex (0,3,4),true,(64491/200000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 11, 541],⟨areaIndex (0,3,5),true,(369329/1000000)⟩⟩, .regular ⟨.polynomial 14,[569, 12, 47],⟨areaIndex (0,4,5),true,(80877/250000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 567, 537],⟨areaIndex (0,5,7),true,(8747/31250)⟩⟩, .regular ⟨.polynomial 57,[519, 559, 17],⟨areaIndex (1,5,7),false,(660719/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(660719/1000000)⟩, ⟨areaIndex (0,5,7),true,(8747/31250)⟩, ⟨areaIndex (0,4,5),true,(80877/250000)⟩,
   ⟨areaIndex (0,3,5),true,(369329/1000000)⟩, ⟨areaIndex (0,3,4),true,(64491/200000)⟩, ⟨areaIndex (5,7,9),true,(42683/250000)⟩,
   ⟨areaIndex (0,5,9),true,(37901/200000)⟩, ⟨areaIndex (1,3,7),true,(27597/200000)⟩, ⟨areaIndex (0,3,7),true,(27291/200000)⟩,
   ⟨areaIndex (1,3,8),true,(103851/500000)⟩, ⟨areaIndex (0,8,9),true,(162007/1000000)⟩, ⟨areaIndex (0,3,9),false,(773089/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 19,[549, 546, 18],⟨areaIndex (3,4,5),true,(156929/500000)⟩⟩, .regular ⟨.polynomial 44,[19, 542, 6],⟨areaIndex (4,5,9),true,(39159/100000)⟩⟩,
   .regular ⟨.polynomial 68,[6],⟨areaIndex (0,1,3),false,(135509/200000)⟩⟩, .regular ⟨.polynomial 69,[37],⟨areaIndex (1,3,4),false,(614091/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2],⟨areaIndex (2,5,9),false,(60841/100000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(566279/1000000)⟩⟩,
   .support 23 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [569, 0] ⟨areaIndex (1,5,9),true,(37563/200000)⟩, .regular ⟨.polynomial 24,[9],⟨areaIndex (0,2,5),true,(80877/250000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,5),false,(343071/500000)⟩⟩, .regular ⟨.polynomial 26,[26],⟨areaIndex (2,4,5),false,(54493/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,5, false⟩,[547, 570, 583, 58, 2, 37, 0],⟨areaIndex (2,5,7),false,(614933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,5,9, true⟩,[548, 571, 584, 59, 17, 4, 505],⟨areaIndex (5,7,9),false,(557927/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(557927/1000000)⟩, ⟨areaIndex (2,5,7),false,(614933/1000000)⟩, ⟨areaIndex (2,4,5),false,(54493/62500)⟩,
   ⟨areaIndex (2,3,5),false,(343071/500000)⟩, ⟨areaIndex (0,2,5),true,(80877/250000)⟩, ⟨areaIndex (1,5,9),true,(37563/200000)⟩,
   ⟨areaIndex (3,5,9),false,(566279/1000000)⟩, ⟨areaIndex (2,5,9),false,(60841/100000)⟩, ⟨areaIndex (1,3,4),false,(614091/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(135509/200000)⟩, ⟨areaIndex (4,5,9),true,(39159/100000)⟩, ⟨areaIndex (3,4,5),true,(156929/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[541, 62, 27, 584, 595, 36, 39],⟨areaIndex (1,2,8),true,(50329/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,0,4, false⟩,[533, 31, 241, 573, 550, 15],⟨areaIndex (0,4,7),false,(77551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[534, 32, 242, 574, 579, 37, 39],⟨areaIndex (2,7,9),true,(20717/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[535, 65, 573, 244, 580, 38, 40],⟨areaIndex (2,8,9),true,(103583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,2, true⟩,[69, 558, 253, 576, 541, 60],⟨areaIndex (1,2,7),false,(158777/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,8, false⟩,[70, 559, 254, 577, 4, 69],⟨areaIndex (2,7,8),false,(103091/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,3,5, false⟩,[71, 560, 255, 578, 581, 534, 563],⟨areaIndex (3,5,7),false,(324213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,8,9, true⟩,[72, 561, 256, 579, 84, 68],⟨areaIndex (7,8,9),false,(396929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[11, 565, 570, 78, 598, 550],⟨areaIndex (0,3,8),false,(610373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[12, 566, 571, 79, 13, 24],⟨areaIndex (0,5,8),true,(93907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[13, 567, 572, 80, 590, 544],⟨areaIndex (1,3,8),false,(709149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[14, 568, 573, 81, 47, 42, 543],⟨areaIndex (1,4,8),false,(302077/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(302077/500000)⟩, ⟨areaIndex (1,3,8),false,(709149/1000000)⟩, ⟨areaIndex (0,5,8),true,(93907/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(610373/1000000)⟩, ⟨areaIndex (7,8,9),false,(396929/1000000)⟩, ⟨areaIndex (3,5,7),false,(324213/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(103091/250000)⟩, ⟨areaIndex (1,2,7),false,(158777/250000)⟩, ⟨areaIndex (2,8,9),true,(103583/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(20717/200000)⟩, ⟨areaIndex (0,4,7),false,(77551/200000)⟩, ⟨areaIndex (1,2,8),true,(50329/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 569, 574, 82, 15],⟨areaIndex (2,3,8),false,(250071/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[16, 570, 575, 83, 42, 15],⟨areaIndex (2,4,8),false,(154543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[17, 571, 576, 84, 17],⟨areaIndex (2,5,8),false,(189561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[18, 572, 577, 85, 49, 21],⟨areaIndex (3,8,9),false,(112721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[19, 573, 578, 86, 582, 27],⟨areaIndex (4,5,8),true,(27321/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[19, 47, 203, 582, 612, 63, 609],⟨areaIndex (0,1,7),true,(99957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[20, 1, 580, 205, 613, 64, 610],⟨areaIndex (0,1,8),true,(124243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[21, 2, 581, 206, 22, 30],⟨areaIndex (3,5,8),false,(329029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[22, 3, 582, 207, 22],⟨areaIndex (4,5,8),false,(2879/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,9, true⟩,[7, 575, 215, 586, 598, 552, 76],⟨areaIndex (1,7,9),false,(727941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, true⟩,[8, 576, 216, 587, 529, 76],⟨areaIndex (2,7,9),false,(185433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,4, true⟩,[24, 574, 217, 585, 68, 564, 608],⟨areaIndex (0,4,8),false,(45621/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(45621/100000)⟩, ⟨areaIndex (2,7,9),false,(185433/500000)⟩, ⟨areaIndex (1,7,9),false,(727941/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(2879/6250)⟩, ⟨areaIndex (3,5,8),false,(329029/1000000)⟩, ⟨areaIndex (0,1,8),true,(124243/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(99957/500000)⟩, ⟨areaIndex (4,5,8),true,(27321/200000)⟩, ⟨areaIndex (3,8,9),false,(112721/250000)⟩,
   ⟨areaIndex (2,5,8),false,(189561/500000)⟩, ⟨areaIndex (2,4,8),false,(154543/250000)⟩, ⟨areaIndex (2,3,8),false,(250071/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,0,7, true⟩,[25, 575, 218, 586, 77, 522],⟨areaIndex (0,7,8),false,(206903/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,9, true⟩,[26, 576, 219, 587, 613, 564, 522],⟨areaIndex (0,8,9),false,(350023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[27, 577, 220, 588, 562, 21],⟨areaIndex (1,2,8),false,(637251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[28, 578, 221, 589, 604, 557, 5],⟨areaIndex (1,8,9),false,(38789/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[29, 579, 222, 590, 35, 5],⟨areaIndex (2,8,9),false,(60059/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[30, 580, 223, 591, 594, 554],⟨areaIndex (4,7,8),false,(131313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[558, 60, 588, 591, 620, 75, 34],⟨areaIndex (0,2,7),true,(141547/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[94, 585, 587, 592, 64, 73, 53],⟨areaIndex (0,7,9),true,(104911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, true⟩,[95, 586, 588, 593, 40, 21],⟨areaIndex (1,3,7),false,(548721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,4, true⟩,[96, 587, 589, 594, 64, 21],⟨areaIndex (1,4,7),false,(41533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,3, true⟩,[97, 588, 590, 595, 535, 21],⟨areaIndex (2,3,7),false,(180821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,4, true⟩,[98, 589, 591, 596, 64, 21],⟨areaIndex (2,4,7),false,(172991/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(172991/500000)⟩, ⟨areaIndex (2,3,7),false,(180821/500000)⟩, ⟨areaIndex (1,4,7),false,(41533/125000)⟩,
   ⟨areaIndex (1,3,7),false,(548721/1000000)⟩, ⟨areaIndex (0,7,9),true,(104911/500000)⟩, ⟨areaIndex (0,2,7),true,(141547/500000)⟩,
   ⟨areaIndex (4,7,8),false,(131313/500000)⟩, ⟨areaIndex (2,8,9),false,(60059/125000)⟩, ⟨areaIndex (1,8,9),false,(38789/50000)⟩,
   ⟨areaIndex (1,2,8),false,(637251/1000000)⟩, ⟨areaIndex (0,8,9),false,(350023/500000)⟩, ⟨areaIndex (0,7,8),false,(206903/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,3,9, false⟩,[99, 590, 592, 597, 64, 20],⟨areaIndex (3,7,9),false,(65959/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[543, 54, 590, 67, 73, 76, 614],⟨areaIndex (1,2,7),true,(52031/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(52031/500000)⟩, ⟨areaIndex (3,7,9),false,(65959/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(268607632813/500000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(135509/200000)⟩, ⟨areaIndex (0,1,4),true,(385909/1000000)⟩, ⟨areaIndex (0,1,4),false,(19796047149/25000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(99957/500000)⟩,
   ⟨areaIndex (0,1,7),false,(302921/500000)⟩, ⟨areaIndex (0,1,8),true,(124243/1000000)⟩, ⟨areaIndex (0,1,8),false,(125783/250000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(114865754018243/157000000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(811881/1000000)⟩, ⟨areaIndex (0,2,4),true,(117273/250000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(80877/250000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(141547/500000)⟩,
   ⟨areaIndex (0,2,7),false,(663577/1000000)⟩, ⟨areaIndex (0,2,8),true,(171467/1000000)⟩, ⟨areaIndex (0,2,8),false,(318897/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(64491/200000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(369329/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(27291/200000)⟩, ⟨areaIndex (0,3,7),false,(631699/1000000)⟩, ⟨areaIndex (0,3,8),true,(7297/40000)⟩,
   ⟨areaIndex (0,3,8),false,(610373/1000000)⟩, ⟨areaIndex (0,3,9),true,(33581/200000)⟩, ⟨areaIndex (0,3,9),false,(773089/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(80877/250000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),false,(77551/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(45621/100000)⟩,
   ⟨areaIndex (0,4,9),true,(395801/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(8747/31250)⟩,
   ⟨areaIndex (0,5,7),false,(5237/8000)⟩, ⟨areaIndex (0,5,8),true,(93907/1000000)⟩, ⟨areaIndex (0,5,8),false,(227731/500000)⟩,
   ⟨areaIndex (0,5,9),true,(37901/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(206903/500000)⟩, ⟨areaIndex (0,7,9),true,(104911/500000)⟩, ⟨areaIndex (0,7,9),false,(26499/40000)⟩,
   ⟨areaIndex (0,8,9),true,(162007/1000000)⟩, ⟨areaIndex (0,8,9),false,(350023/500000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(128997/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(60273/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(52031/500000)⟩,
   ⟨areaIndex (1,2,7),false,(158777/250000)⟩, ⟨areaIndex (1,2,8),true,(50329/500000)⟩, ⟨areaIndex (1,2,8),false,(637251/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(77323/500000)⟩,
   ⟨areaIndex (1,3,4),false,(614091/1000000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(27597/200000)⟩, ⟨areaIndex (1,3,7),false,(548721/1000000)⟩, ⟨areaIndex (1,3,8),true,(103851/500000)⟩,
   ⟨areaIndex (1,3,8),false,(709149/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(41533/125000)⟩, ⟨areaIndex (1,4,8),true,(63777/200000)⟩, ⟨areaIndex (1,4,8),false,(302077/500000)⟩,
   ⟨areaIndex (1,4,9),true,(182207/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(63777/200000)⟩,
   ⟨areaIndex (1,5,7),false,(660719/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(53261/125000)⟩,
   ⟨areaIndex (1,5,9),true,(37563/200000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,7,8),true,(26577/200000)⟩,
   ⟨areaIndex (1,7,8),false,(83631/200000)⟩, ⟨areaIndex (1,7,9),true,(122371/1000000)⟩, ⟨areaIndex (1,7,9),false,(727941/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(26207/200000)⟩, ⟨areaIndex (1,8,9),false,(38789/50000)⟩, ⟨areaIndex (2,3,4),true,(8007/62500)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩, ⟨areaIndex (2,3,5),false,(343071/500000)⟩,
   ⟨areaIndex (2,3,7),true,(69957/500000)⟩, ⟨areaIndex (2,3,7),false,(180821/500000)⟩, ⟨areaIndex (2,3,8),true,(10701/50000)⟩,
   ⟨areaIndex (2,3,8),false,(250071/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(281187/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,5),false,(54493/62500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(172991/500000)⟩, ⟨areaIndex (2,4,8),true,(39781/125000)⟩, ⟨areaIndex (2,4,8),false,(154543/250000)⟩,
   ⟨areaIndex (2,4,9),true,(57829/500000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,5,7),true,(39781/125000)⟩,
   ⟨areaIndex (2,5,7),false,(614933/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(189561/500000)⟩,
   ⟨areaIndex (2,5,9),true,(28913/250000)⟩, ⟨areaIndex (2,5,9),false,(60841/100000)⟩, ⟨areaIndex (2,7,8),true,(16531/125000)⟩,
   ⟨areaIndex (2,7,8),false,(103091/250000)⟩, ⟨areaIndex (2,7,9),true,(20717/200000)⟩, ⟨areaIndex (2,7,9),false,(185433/500000)⟩,
   ⟨areaIndex (2,8,9),true,(103583/1000000)⟩, ⟨areaIndex (2,8,9),false,(60059/125000)⟩, ⟨areaIndex (3,4,5),true,(156929/500000)⟩,
   ⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(280197/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(466197/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(294761/1000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(324213/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(329029/1000000)⟩, ⟨areaIndex (3,5,9),true,(111111/500000)⟩,
   ⟨areaIndex (3,5,9),false,(566279/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(280197/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(106783/1000000)⟩, ⟨areaIndex (3,7,9),false,(65959/200000)⟩, ⟨areaIndex (3,8,9),true,(149839/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(112721/250000)⟩, ⟨areaIndex (4,5,7),true,(63929/500000)⟩, ⟨areaIndex (4,5,7),false,(396673/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(27321/200000)⟩, ⟨areaIndex (4,5,8),false,(2879/6250)⟩, ⟨areaIndex (4,5,9),true,(39159/100000)⟩,
   ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(131313/500000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(68729/200000)⟩, ⟨areaIndex (4,8,9),true,(36201/125000)⟩,
   ⟨areaIndex (4,8,9),false,(60263/100000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(272039/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(42683/250000)⟩, ⟨areaIndex (5,7,9),false,(557927/1000000)⟩, ⟨areaIndex (7,8,9),true,(12951/125000)⟩,
   ⟨areaIndex (7,8,9),false,(396929/1000000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmppmpStage0
