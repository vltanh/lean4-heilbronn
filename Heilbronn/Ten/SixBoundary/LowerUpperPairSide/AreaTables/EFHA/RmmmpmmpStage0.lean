module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73251/250000)), ((21139/200000),(373087/1000000)), ((27281/62500),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(560169/1000000)), ((248911/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((16401/40000),(907/1000)), ((516577/1000000),(907/1000)), ((39739/200000),(680757/1000000)), ((41933/125000),(786303/1000000)), ((71/100),(1)), ((119863/1000000),(370981/500000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(713898915071/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(548031753833/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(27722178003/62500000000)⟩,
   ⟨areaIndex (2,3,4),false,(863540507/1000000000)⟩, ⟨areaIndex (1,5,9),false,(97272667359/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(560169/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(143918740121/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(493025463153/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(344397523383/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(13172688639/15625000000)⟩,
   ⟨areaIndex (0,1,5),false,(328367672919/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(425658751511/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(467282217441/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(84892495949/250000000000)⟩, ⟨areaIndex (0,2,3),true,(7784698081/31250000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (713898915071/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (548031753833/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (27722178003/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (863540507/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (97272667359/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (560169/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[1, 13])] (143918740121/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (493025463153/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (344397523383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (13172688639/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (328367672919/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (28417066191/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (425658751511/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (467282217441/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (84892495949/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7784698081/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 0 4 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 1 4 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 2 4 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 9 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 7 0 3 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 0 1 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 3 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,4,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 4 0 3 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (4,7,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 8 0 2 3 4

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,5,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (3,4,5,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((-1),[(0,3,9),(3,7,9)]), ((1471369/1000000),[(0,3,9)]), ((-1471369/1000000),[(0,7,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 7)
        (c := 5) (d := 0) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,5,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 7) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (0,5,9) false true
          [((-1),[5, 12]), ((1),[0, 12])] (7271039/50000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,5,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((381/1000) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (381/1000)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation61 : Relation := .fan (2,5,7) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 1 4 0 7 8 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 8 0 3 4 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,2,3,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,3,7,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,5,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hbox hs,
   clause58_holds S hbox hs,
   clause59_holds S hbox hs,
   clause60_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 54, 33],⟨areaIndex (0,3,7),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 46, 34],⟨areaIndex (1,3,7),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 48, 51, 50, 7],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 34, 60, 44, 6],⟨areaIndex (0,3,9),true,(101569/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 34, 60, 37, 5],⟨areaIndex (0,3,7),true,(41279/250000)⟩⟩, .regular ⟨.polynomial 5,[53, 35, 52, 38, 6],⟨areaIndex (1,3,7),true,(197067/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 33, 52, 36, 4],⟨areaIndex (3,5,9),true,(49881/500000)⟩⟩, .regular ⟨.polynomial 7,[68, 41, 62, 55, 24],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 40, 65, 52, 16],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 9,[66, 33, 63, 40, 23],⟨areaIndex (3,4,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 40, 62, 0, 9],⟨areaIndex (4,5,7),true,(114569/1000000)⟩⟩, .regular ⟨.polynomial 11,[65, 4, 35, 67, 64, 41, 12],⟨areaIndex (0,7,9),true,(6747/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(6747/31250)⟩, ⟨areaIndex (4,5,7),true,(114569/1000000)⟩, ⟨areaIndex (3,4,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(49881/500000)⟩,
   ⟨areaIndex (1,3,7),true,(197067/1000000)⟩, ⟨areaIndex (0,3,7),true,(41279/250000)⟩, ⟨areaIndex (0,3,9),true,(101569/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,3,7),false,(104461/200000)⟩, ⟨areaIndex (0,3,7),false,(476841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 5, 36, 59, 55, 42, 13],⟨areaIndex (1,7,9),true,(49571/200000)⟩⟩, .regular ⟨.polynomial 13,[52, 6, 37, 55, 50, 43, 14],⟨areaIndex (2,7,9),true,(34127/250000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 38, 44, 51, 50, 45, 14],⟨areaIndex (2,3,7),true,(128141/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 67, 68, 45, 11, 4, 32],⟨areaIndex (5,7,9),true,(120311/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 41, 64, 67, 77, 44, 33],⟨areaIndex (1,7,8),true,(6511/62500)⟩⟩, .regular ⟨.polynomial 17,[48, 68, 70, 45, 13, 42, 34],⟨areaIndex (7,8,9),true,(12169/125000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 69, 43],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩, .regular ⟨.polynomial 19,[33, 7, 43],⟨areaIndex (0,4,7),false,(571233/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 3, 45],⟨areaIndex (1,4,7),true,(4534/15625)⟩⟩, .regular ⟨.polynomial 21,[26, 8, 45],⟨areaIndex (1,4,7),false,(11069/20000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 61, 12],⟨areaIndex (2,3,4),true,(323953/1000000)⟩⟩, .regular ⟨.polynomial 23,[62, 9, 47],⟨areaIndex (2,4,9),true,(80627/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(80627/250000)⟩, ⟨areaIndex (2,3,4),true,(323953/1000000)⟩, ⟨areaIndex (1,4,7),false,(11069/20000)⟩,
   ⟨areaIndex (1,4,7),true,(4534/15625)⟩, ⟨areaIndex (0,4,7),false,(571233/1000000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (7,8,9),true,(12169/125000)⟩, ⟨areaIndex (1,7,8),true,(6511/62500)⟩, ⟨areaIndex (5,7,9),true,(120311/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(128141/1000000)⟩, ⟨areaIndex (2,7,9),true,(34127/250000)⟩, ⟨areaIndex (1,7,9),true,(49571/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 52, 49],⟨areaIndex (3,4,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 25,[14, 49, 9],⟨areaIndex (4,5,9),true,(8197/25000)⟩⟩,
   .regular ⟨.polynomial 26,[83],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 27,[67],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 28,[68],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[46, 19, 10, 24, 92, 26, 79],⟨areaIndex (1,2,7),true,(131987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[10, 55, 81, 21, 87, 25],⟨areaIndex (0,3,8),true,(143379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[11, 56, 82, 22, 94, 81, 1],⟨areaIndex (1,2,8),true,(65229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[12, 57, 83, 23, 94, 80, 26],⟨areaIndex (1,3,8),true,(247987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[47, 57, 21, 14, 90, 64],⟨areaIndex (3,4,7),true,(20819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,4,5, false⟩,[48, 58, 22, 15, 89, 8],⟨areaIndex (4,5,7),true,(118287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[43, 1, 14, 29, 84, 76, 11],⟨areaIndex (2,7,9),true,(143573/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(143573/1000000)⟩, ⟨areaIndex (4,5,7),true,(118287/1000000)⟩, ⟨areaIndex (3,4,7),true,(20819/200000)⟩,
   ⟨areaIndex (1,3,8),true,(247987/1000000)⟩, ⟨areaIndex (1,2,8),true,(65229/500000)⟩, ⟨areaIndex (0,3,8),true,(143379/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(131987/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(8197/25000)⟩, ⟨areaIndex (3,4,8),true,(72203/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[44, 11, 80, 3, 97, 93],⟨areaIndex (0,4,8),true,(106303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[15, 62, 20, 81, 97, 92, 89],⟨areaIndex (0,5,8),true,(62127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[43, 62, 25, 17, 100, 55, 34],⟨areaIndex (0,3,7),false,(436469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[44, 63, 26, 18, 47, 85],⟨areaIndex (1,3,7),false,(240477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[41, 5, 70, 6, 57, 95],⟨areaIndex (0,4,7),false,(262949/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[42, 6, 71, 7, 49, 33],⟨areaIndex (1,4,7),false,(110327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[43, 7, 72, 8, 19, 84],⟨areaIndex (2,3,7),true,(5433/40000)⟩⟩, .regular ⟨.polynomial 29,[94, 25],⟨areaIndex (0,4,9),true,(348601/500000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 72],⟨areaIndex (1,3,4),true,(352013/500000)⟩⟩, .regular ⟨.polynomial 31,[28, 27],⟨areaIndex (1,4,9),true,(354189/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 8, 75],⟨areaIndex (0,3,5),true,(360633/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 98, 72],⟨areaIndex (0,4,7),true,(292303/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(292303/1000000)⟩, ⟨areaIndex (0,3,5),true,(360633/1000000)⟩, ⟨areaIndex (1,4,9),true,(354189/500000)⟩,
   ⟨areaIndex (1,3,4),true,(352013/500000)⟩, ⟨areaIndex (0,4,9),true,(348601/500000)⟩, ⟨areaIndex (2,3,7),true,(5433/40000)⟩,
   ⟨areaIndex (1,4,7),false,(110327/200000)⟩, ⟨areaIndex (0,4,7),false,(262949/500000)⟩, ⟨areaIndex (1,3,7),false,(240477/500000)⟩,
   ⟨areaIndex (0,3,7),false,(436469/1000000)⟩, ⟨areaIndex (0,5,8),true,(62127/500000)⟩, ⟨areaIndex (0,4,8),true,(106303/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[10, 99, 71],⟨areaIndex (0,5,7),true,(155127/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 93, 87],⟨areaIndex (1,2,4),true,(158229/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 89, 16],⟨areaIndex (2,3,4),true,(8323/25000)⟩⟩, .regular ⟨.polynomial 37,[90, 15, 75],⟨areaIndex (2,4,9),true,(329573/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 80, 77],⟨areaIndex (3,4,8),true,(58019/200000)⟩⟩, .regular ⟨.polynomial 39,[116, 100, 113, 50, 26],⟨areaIndex (1,2,5),true,(5399/31250)⟩⟩,
   .regular ⟨.polynomial 2,[4, 100, 103, 9, 59],⟨areaIndex (1,2,3),true,(106121/1000000)⟩⟩, .regular ⟨.polynomial 3,[114, 86, 112, 96, 26],⟨areaIndex (0,3,9),true,(121649/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[113, 86, 9, 22, 57],⟨areaIndex (0,3,7),true,(18627/100000)⟩⟩, .regular ⟨.polynomial 40,[2, 88, 12, 98, 28],⟨areaIndex (1,3,9),true,(52249/500000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 88, 105, 24, 59],⟨areaIndex (1,3,7),true,(208229/1000000)⟩⟩, .regular ⟨.polynomial 6,[106, 86, 1, 89, 19],⟨areaIndex (3,5,9),true,(55281/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(55281/500000)⟩, ⟨areaIndex (1,3,7),true,(208229/1000000)⟩, ⟨areaIndex (1,3,9),true,(52249/500000)⟩,
   ⟨areaIndex (0,3,7),true,(18627/100000)⟩, ⟨areaIndex (0,3,9),true,(121649/1000000)⟩, ⟨areaIndex (1,2,3),true,(106121/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5399/31250)⟩, ⟨areaIndex (3,4,8),true,(58019/200000)⟩, ⟨areaIndex (2,4,9),true,(329573/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(8323/25000)⟩, ⟨areaIndex (1,2,4),true,(158229/500000)⟩, ⟨areaIndex (0,5,7),true,(155127/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[9, 90, 102, 26, 61],⟨areaIndex (2,3,7),true,(68673/500000)⟩⟩, .regular ⟨.polynomial 8,[122, 8, 118, 105, 69],⟨areaIndex (0,4,8),true,(21291/200000)⟩⟩,
   .regular ⟨.polynomial 9,[119, 86, 14, 93, 76],⟨areaIndex (3,4,7),true,(52109/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 93, 14, 0, 24],⟨areaIndex (4,5,7),true,(136363/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 108, 92, 125, 115, 19, 22],⟨areaIndex (0,3,8),true,(167913/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 5, 89, 18, 21, 95, 66],⟨areaIndex (0,7,9),true,(238483/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[45, 6, 90, 113, 20, 96, 67],⟨areaIndex (1,7,9),true,(4032/15625)⟩⟩, .regular ⟨.polynomial 13,[106, 7, 91, 109, 15, 97, 68],⟨areaIndex (2,7,9),true,(146923/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[130, 93, 23, 119, 129, 96, 85],⟨areaIndex (1,7,8),true,(4211/40000)⟩⟩, .regular ⟨.polynomial 17,[100, 120, 25, 97, 13, 94, 86],⟨areaIndex (7,8,9),true,(99903/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 121, 95],⟨areaIndex (0,4,7),true,(58491/200000)⟩⟩, .regular ⟨.polynomial 20,[115, 2, 96],⟨areaIndex (1,4,7),true,(11651/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(11651/40000)⟩, ⟨areaIndex (0,4,7),true,(58491/200000)⟩, ⟨areaIndex (7,8,9),true,(99903/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4211/40000)⟩, ⟨areaIndex (2,7,9),true,(146923/1000000)⟩, ⟨areaIndex (1,7,9),true,(4032/15625)⟩,
   ⟨areaIndex (0,7,9),true,(238483/1000000)⟩, ⟨areaIndex (0,3,8),true,(167913/1000000)⟩, ⟨areaIndex (4,5,7),true,(136363/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(52109/500000)⟩, ⟨areaIndex (0,4,8),true,(21291/200000)⟩, ⟨areaIndex (2,3,7),true,(68673/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[77, 5, 96],⟨areaIndex (1,4,7),false,(543257/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 112, 10],⟨areaIndex (2,3,4),true,(83641/250000)⟩⟩,
   .regular ⟨.polynomial 23,[113, 6, 98],⟨areaIndex (2,4,9),true,(332923/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 103, 100],⟨areaIndex (3,4,8),true,(145109/500000)⟩⟩,
   .regular ⟨.polynomial 43,[101, 100, 6],⟨areaIndex (4,8,9),true,(285903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[94, 14, 6, 20, 140, 22, 27],⟨areaIndex (1,2,7),true,(36639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[37, 103, 129, 16, 141, 28, 0],⟨areaIndex (1,2,8),true,(143357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[38, 104, 130, 17, 141, 34, 20],⟨areaIndex (1,3,8),true,(814/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[94, 104, 14, 9, 137, 111],⟨areaIndex (3,4,7),true,(52117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[89, 0, 9, 22, 130, 122, 6],⟨areaIndex (2,7,9),true,(148863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[90, 6, 126, 2, 143, 139],⟨areaIndex (0,4,8),true,(106469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 108, 14, 127, 143, 138, 34],⟨areaIndex (0,5,8),true,(130191/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(130191/1000000)⟩, ⟨areaIndex (0,4,8),true,(106469/1000000)⟩, ⟨areaIndex (2,7,9),true,(148863/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(52117/500000)⟩, ⟨areaIndex (1,3,8),true,(814/3125)⟩, ⟨areaIndex (1,2,8),true,(143357/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(36639/250000)⟩, ⟨areaIndex (4,8,9),true,(285903/1000000)⟩, ⟨areaIndex (3,4,8),true,(145109/500000)⟩,
   ⟨areaIndex (2,4,9),true,(332923/1000000)⟩, ⟨areaIndex (2,3,4),true,(83641/250000)⟩, ⟨areaIndex (1,4,7),false,(543257/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[89, 108, 17, 12, 146, 101, 28],⟨areaIndex (0,3,7),false,(428761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[90, 109, 18, 13, 93, 27],⟨areaIndex (1,3,7),false,(118999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[87, 22, 116, 5, 103, 141],⟨areaIndex (0,4,7),false,(525659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[88, 23, 117, 6, 32, 37, 33],⟨areaIndex (1,2,7),true,(15449/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[89, 24, 118, 7, 14, 130],⟨areaIndex (2,3,7),true,(137733/1000000)⟩⟩, .regular ⟨.polynomial 29,[140, 19],⟨areaIndex (0,4,9),true,(699753/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 118],⟨areaIndex (1,3,4),true,(5641/8000)⟩⟩, .regular ⟨.polynomial 31,[22, 21],⟨areaIndex (1,4,9),true,(178007/250000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 8, 121],⟨areaIndex (0,3,5),true,(6111/15625)⟩⟩, .regular ⟨.polynomial 33,[10, 144, 118],⟨areaIndex (0,4,7),true,(292469/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 145, 117],⟨areaIndex (0,5,7),true,(316191/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 139, 133],⟨areaIndex (1,2,4),true,(329357/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(329357/1000000)⟩, ⟨areaIndex (0,5,7),true,(316191/1000000)⟩, ⟨areaIndex (0,4,7),true,(292469/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6111/15625)⟩, ⟨areaIndex (1,4,9),true,(178007/250000)⟩, ⟨areaIndex (1,3,4),true,(5641/8000)⟩,
   ⟨areaIndex (0,4,9),true,(699753/1000000)⟩, ⟨areaIndex (2,3,7),true,(137733/1000000)⟩, ⟨areaIndex (1,2,7),true,(15449/100000)⟩,
   ⟨areaIndex (0,4,7),false,(525659/1000000)⟩, ⟨areaIndex (1,3,7),false,(118999/250000)⟩, ⟨areaIndex (0,3,7),false,(428761/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[7, 135, 15],⟨areaIndex (2,3,4),true,(334967/1000000)⟩⟩, .regular ⟨.polynomial 37,[136, 15, 121],⟨areaIndex (2,4,9),true,(334863/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[71, 112, 159, 42, 155],⟨areaIndex (0,1,9),false,(184773/500000)⟩⟩, .regular ⟨.polynomial 39,[162, 146, 159, 44, 72],⟨areaIndex (1,2,5),true,(174269/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[163, 8, 161, 149, 111],⟨areaIndex (0,1,9),true,(19603/200000)⟩⟩, .regular ⟨.polynomial 2,[5, 43, 150, 10, 106],⟨areaIndex (1,2,3),true,(111811/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[159, 132, 9, 21, 103],⟨areaIndex (0,3,7),true,(192157/1000000)⟩⟩, .regular ⟨.polynomial 40,[1, 134, 12, 144, 74],⟨areaIndex (1,3,9),true,(52687/500000)⟩⟩,
   .regular ⟨.polynomial 6,[151, 131, 0, 134, 18],⟨areaIndex (3,5,9),true,(22377/200000)⟩⟩, .regular ⟨.polynomial 41,[8, 135, 147, 24, 106],⟨areaIndex (2,3,7),true,(68901/500000)⟩⟩,
   .regular ⟨.polynomial 46,[167, 29, 16, 150, 111],⟨areaIndex (0,4,8),true,(53279/500000)⟩⟩, .regular ⟨.polynomial 9,[164, 131, 13, 138, 121],⟨areaIndex (3,4,7),true,(20847/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(20847/200000)⟩, ⟨areaIndex (0,4,8),true,(53279/500000)⟩, ⟨areaIndex (2,3,7),true,(68901/500000)⟩,
   ⟨areaIndex (3,5,9),true,(22377/200000)⟩, ⟨areaIndex (1,3,9),true,(52687/500000)⟩, ⟨areaIndex (0,3,7),true,(192157/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(111811/1000000)⟩, ⟨areaIndex (0,1,9),true,(19603/200000)⟩, ⟨areaIndex (1,2,5),true,(174269/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(184773/500000)⟩, ⟨areaIndex (2,4,9),true,(334863/1000000)⟩, ⟨areaIndex (2,3,4),true,(334967/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[14, 138, 13, 0, 23],⟨areaIndex (4,5,7),true,(70153/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 11, 19, 158, 114],⟨areaIndex (0,2,9),true,(27367/250000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 154, 138, 171, 161, 19, 37],⟨areaIndex (0,3,8),true,(171699/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 6, 135, 18, 21, 141, 112],⟨areaIndex (0,7,9),true,(122413/500000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 7, 136, 159, 20, 142, 113],⟨areaIndex (1,7,9),true,(32449/125000)⟩⟩, .regular ⟨.polynomial 16,[175, 138, 22, 164, 174, 141, 130],⟨areaIndex (1,7,8),true,(21079/200000)⟩⟩,
   .regular ⟨.polynomial 17,[145, 165, 24, 142, 58, 139, 131],⟨areaIndex (7,8,9),true,(50091/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 166, 140],⟨areaIndex (0,4,7),true,(146279/500000)⟩⟩,
   .regular ⟨.polynomial 20,[160, 2, 141],⟨areaIndex (1,4,7),true,(58279/200000)⟩⟩, .regular ⟨.polynomial 22,[11, 156, 9],⟨areaIndex (2,3,4),true,(335037/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[143, 142, 3],⟨areaIndex (4,8,9),true,(143091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[136, 11, 3, 16, 9, 160, 21],⟨areaIndex (2,7,9),true,(74887/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(74887/500000)⟩, ⟨areaIndex (4,8,9),true,(143091/500000)⟩, ⟨areaIndex (2,3,4),true,(335037/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(58279/200000)⟩, ⟨areaIndex (0,4,7),true,(146279/500000)⟩, ⟨areaIndex (7,8,9),true,(50091/500000)⟩,
   ⟨areaIndex (1,7,8),true,(21079/200000)⟩, ⟨areaIndex (1,7,9),true,(32449/125000)⟩, ⟨areaIndex (0,7,9),true,(122413/500000)⟩,
   ⟨areaIndex (0,3,8),true,(171699/1000000)⟩, ⟨areaIndex (0,2,9),true,(27367/250000)⟩, ⟨areaIndex (4,5,7),true,(70153/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[33, 145, 171, 13, 183, 24, 32],⟨areaIndex (1,2,8),true,(147281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[34, 146, 172, 14, 20, 29, 8],⟨areaIndex (1,8,9),true,(1197/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[136, 146, 10, 6, 183, 127],⟨areaIndex (1,4,7),false,(539873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[137, 147, 11, 7, 180, 154],⟨areaIndex (3,4,7),true,(20849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 149, 10, 168, 184, 179, 29],⟨areaIndex (0,5,8),true,(131447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[130, 149, 12, 8, 187, 142, 69],⟨areaIndex (0,3,7),false,(428631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[131, 7, 4, 170, 187, 36],⟨areaIndex (0,4,8),true,(106591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[128, 18, 157, 3, 144, 182],⟨areaIndex (0,4,7),false,(13141/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[129, 19, 158, 4, 26, 32, 28],⟨areaIndex (1,2,7),true,(5019/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[130, 20, 159, 5, 11, 171],⟨areaIndex (2,3,7),true,(68911/500000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 15],⟨areaIndex (0,4,9),true,(10938/15625)⟩⟩, .regular ⟨.polynomial 30,[17, 159],⟨areaIndex (1,3,4),true,(141049/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(141049/200000)⟩, ⟨areaIndex (0,4,9),true,(10938/15625)⟩, ⟨areaIndex (2,3,7),true,(68911/500000)⟩,
   ⟨areaIndex (1,2,7),true,(5019/31250)⟩, ⟨areaIndex (0,4,7),false,(13141/25000)⟩, ⟨areaIndex (0,4,8),true,(106591/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(428631/1000000)⟩, ⟨areaIndex (0,5,8),true,(131447/1000000)⟩, ⟨areaIndex (3,4,7),true,(20849/200000)⟩,
   ⟨areaIndex (1,4,7),false,(539873/1000000)⟩, ⟨areaIndex (1,8,9),true,(1197/5000)⟩, ⟨areaIndex (1,2,8),true,(147281/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[18, 17],⟨areaIndex (1,4,9),true,(712427/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 8, 162],⟨areaIndex (0,3,5),true,(198073/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 185, 159],⟨areaIndex (0,4,7),true,(292591/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 186, 158],⟨areaIndex (0,5,7),true,(317447/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 180, 174],⟨areaIndex (1,2,4),true,(333281/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 176, 13],⟨areaIndex (2,3,4),true,(335067/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 18, 162],⟨areaIndex (2,4,9),true,(167887/500000)⟩⟩, .regular ⟨.polynomial 39,[202, 186, 199, 37, 112],⟨areaIndex (1,2,5),true,(87999/500000)⟩⟩,
   .regular ⟨.polynomial 45,[203, 7, 201, 189, 151],⟨areaIndex (0,1,9),true,(98063/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 37, 190, 9, 146],⟨areaIndex (1,2,3),true,(112609/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[199, 172, 8, 18, 143],⟨areaIndex (0,3,7),true,(48281/250000)⟩⟩, .regular ⟨.polynomial 48,[9, 170, 87, 173, 17],⟨areaIndex (3,5,9),true,(22469/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(22469/200000)⟩, ⟨areaIndex (0,3,7),true,(48281/250000)⟩, ⟨areaIndex (1,2,3),true,(112609/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(98063/1000000)⟩, ⟨areaIndex (1,2,5),true,(87999/500000)⟩, ⟨areaIndex (2,4,9),true,(167887/500000)⟩,
   ⟨areaIndex (2,3,4),true,(335067/1000000)⟩, ⟨areaIndex (1,2,4),true,(333281/1000000)⟩, ⟨areaIndex (0,5,7),true,(317447/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(292591/1000000)⟩, ⟨areaIndex (0,3,5),true,(198073/500000)⟩, ⟨areaIndex (1,4,9),true,(712427/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[2, 175, 12, 185, 115],⟨areaIndex (1,3,9),true,(26373/250000)⟩⟩, .regular ⟨.polynomial 41,[7, 175, 187, 21, 146],⟨areaIndex (2,3,7),true,(137827/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[207, 27, 15, 190, 151],⟨areaIndex (0,4,8),true,(5331/50000)⟩⟩, .regular ⟨.polynomial 9,[204, 171, 12, 178, 161],⟨areaIndex (3,4,7),true,(13031/125000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 178, 12, 0, 22],⟨areaIndex (4,5,7),true,(14069/100000)⟩⟩, .regular ⟨.polynomial 47,[8, 10, 18, 198, 154],⟨areaIndex (0,2,9),true,(21923/200000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 194, 178, 211, 201, 18, 27],⟨areaIndex (0,3,8),true,(86481/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 7, 175, 17, 20, 181, 152],⟨areaIndex (0,7,9),true,(245999/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 8, 176, 199, 19, 182, 153],⟨areaIndex (1,7,9),true,(259929/1000000)⟩⟩, .regular ⟨.polynomial 16,[215, 178, 21, 204, 214, 181, 170],⟨areaIndex (1,7,8),true,(1647/15625)⟩⟩,
   .regular ⟨.polynomial 17,[185, 205, 23, 182, 98, 179, 171],⟨areaIndex (7,8,9),true,(100213/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 206, 180],⟨areaIndex (0,4,7),true,(14631/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(14631/50000)⟩, ⟨areaIndex (7,8,9),true,(100213/1000000)⟩, ⟨areaIndex (1,7,8),true,(1647/15625)⟩,
   ⟨areaIndex (1,7,9),true,(259929/1000000)⟩, ⟨areaIndex (0,7,9),true,(245999/1000000)⟩, ⟨areaIndex (0,3,8),true,(86481/500000)⟩,
   ⟨areaIndex (0,2,9),true,(21923/200000)⟩, ⟨areaIndex (4,5,7),true,(14069/100000)⟩, ⟨areaIndex (3,4,7),true,(13031/125000)⟩,
   ⟨areaIndex (0,4,8),true,(5331/50000)⟩, ⟨areaIndex (2,3,7),true,(137827/1000000)⟩, ⟨areaIndex (1,3,9),true,(26373/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[200, 2, 181],⟨areaIndex (1,4,7),true,(18213/62500)⟩⟩, .regular ⟨.polynomial 22,[11, 196, 9],⟨areaIndex (2,3,4),true,(13403/40000)⟩⟩,
   .regular ⟨.polynomial 43,[183, 182, 3],⟨areaIndex (4,8,9),true,(286213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[176, 11, 3, 16, 9, 200, 20],⟨areaIndex (2,7,9),true,(6011/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[32, 185, 211, 13, 223, 23, 31],⟨areaIndex (1,2,8),true,(5969/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[33, 186, 212, 14, 20, 28, 8],⟨areaIndex (1,8,9),true,(239593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[176, 186, 10, 6, 223, 167],⟨areaIndex (1,4,7),false,(538681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[177, 187, 11, 7, 220, 194],⟨areaIndex (3,4,7),true,(104251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 189, 10, 208, 224, 219, 28],⟨areaIndex (0,5,8),true,(131749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[170, 189, 12, 8, 227, 182, 109],⟨areaIndex (0,3,7),false,(428617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,2, true⟩,[171, 190, 13, 9, 177, 175],⟨areaIndex (1,2,7),false,(15749/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[172, 8, 5, 211, 228, 36],⟨areaIndex (0,4,8),true,(106623/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(106623/1000000)⟩, ⟨areaIndex (1,2,7),false,(15749/25000)⟩, ⟨areaIndex (0,3,7),false,(428617/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(131749/1000000)⟩, ⟨areaIndex (3,4,7),true,(104251/1000000)⟩, ⟨areaIndex (1,4,7),false,(538681/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(239593/1000000)⟩, ⟨areaIndex (1,2,8),true,(5969/40000)⟩, ⟨areaIndex (2,7,9),true,(6011/40000)⟩,
   ⟨areaIndex (4,8,9),true,(286213/1000000)⟩, ⟨areaIndex (2,3,4),true,(13403/40000)⟩, ⟨areaIndex (1,4,7),true,(18213/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[169, 19, 198, 4, 185, 223],⟨areaIndex (0,4,7),false,(52563/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[170, 20, 199, 5, 27, 32, 29],⟨areaIndex (1,2,7),true,(32423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[171, 21, 200, 6, 12, 212],⟨areaIndex (2,3,7),true,(137833/1000000)⟩⟩, .regular ⟨.polynomial 29,[222, 16],⟨areaIndex (0,4,9),true,(700063/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 200],⟨areaIndex (1,3,4),true,(352629/500000)⟩⟩, .regular ⟨.polynomial 31,[19, 18],⟨areaIndex (1,4,9),true,(712471/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 9, 203],⟨areaIndex (0,3,5),true,(397711/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 226, 200],⟨areaIndex (0,4,7),true,(292623/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 227, 199],⟨areaIndex (0,5,7),true,(317749/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 221, 215],⟨areaIndex (1,2,4),true,(13409/40000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 217, 14],⟨areaIndex (2,3,4),true,(83771/250000)⟩⟩, .regular ⟨.polynomial 37,[218, 19, 203],⟨areaIndex (2,4,9),true,(13451/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(13451/40000)⟩, ⟨areaIndex (2,3,4),true,(83771/250000)⟩, ⟨areaIndex (1,2,4),true,(13409/40000)⟩,
   ⟨areaIndex (0,5,7),true,(317749/1000000)⟩, ⟨areaIndex (0,4,7),true,(292623/1000000)⟩, ⟨areaIndex (0,3,5),true,(397711/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(712471/1000000)⟩, ⟨areaIndex (1,3,4),true,(352629/500000)⟩, ⟨areaIndex (0,4,9),true,(700063/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(137833/1000000)⟩, ⟨areaIndex (1,2,7),true,(32423/200000)⟩, ⟨areaIndex (0,4,7),false,(52563/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[16, 208, 205],⟨areaIndex (3,4,8),true,(290251/1000000)⟩⟩, .regular ⟨.polynomial 39,[244, 228, 241, 39, 154],⟨areaIndex (1,2,5),true,(176241/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[245, 8, 243, 231, 193],⟨areaIndex (0,1,9),true,(24517/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 38, 232, 10, 188],⟨areaIndex (1,2,3),true,(112883/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[241, 214, 9, 20, 185],⟨areaIndex (0,3,7),true,(96713/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 212, 129, 215, 19],⟨areaIndex (3,5,9),true,(112689/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 217, 13, 227, 157],⟨areaIndex (1,3,9),true,(105529/1000000)⟩⟩, .regular ⟨.polynomial 5,[14, 217, 234, 23, 188],⟨areaIndex (1,3,7),true,(208571/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 218, 230, 24, 189],⟨areaIndex (2,3,7),true,(27567/200000)⟩⟩, .regular ⟨.polynomial 46,[250, 30, 17, 233, 194],⟨areaIndex (0,4,8),true,(106627/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 220, 13, 26, 24],⟨areaIndex (4,5,7),true,(140777/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 11, 19, 240, 196],⟨areaIndex (0,2,9),true,(4387/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(4387/40000)⟩, ⟨areaIndex (4,5,7),true,(140777/1000000)⟩, ⟨areaIndex (0,4,8),true,(106627/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(27567/200000)⟩, ⟨areaIndex (1,3,7),true,(208571/1000000)⟩, ⟨areaIndex (1,3,9),true,(105529/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(112689/1000000)⟩, ⟨areaIndex (0,3,7),true,(96713/500000)⟩, ⟨areaIndex (1,2,3),true,(112883/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(24517/250000)⟩, ⟨areaIndex (1,2,5),true,(176241/1000000)⟩, ⟨areaIndex (3,4,8),true,(290251/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[7, 236, 220, 253, 243, 19, 29],⟨areaIndex (0,3,8),true,(173399/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 7, 217, 18, 21, 223, 194],⟨areaIndex (0,7,9),true,(12323/50000)⟩⟩,
   .regular ⟨.polynomial 12,[37, 8, 218, 241, 20, 224, 195],⟨areaIndex (1,7,9),true,(130061/500000)⟩⟩, .regular ⟨.polynomial 16,[257, 220, 22, 246, 256, 223, 212],⟨areaIndex (1,7,8),true,(10541/100000)⟩⟩,
   .regular ⟨.polynomial 17,[227, 247, 24, 224, 140, 221, 213],⟨areaIndex (7,8,9),true,(12527/125000)⟩⟩, .regular ⟨.polynomial 18,[7, 248, 222],⟨areaIndex (0,4,7),true,(292627/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[242, 2, 223],⟨areaIndex (1,4,7),true,(29141/100000)⟩⟩, .regular ⟨.polynomial 21,[0, 204, 223],⟨areaIndex (1,7,9),false,(101979/200000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 239, 36],⟨areaIndex (2,3,4),true,(167543/500000)⟩⟩, .regular ⟨.polynomial 49,[28],⟨areaIndex (0,1,4),false,(147371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[219, 38, 4, 17, 10, 243, 22],⟨areaIndex (2,7,9),true,(150483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[34, 228, 254, 13, 266, 25, 33],⟨areaIndex (1,2,8),true,(149877/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(149877/1000000)⟩, ⟨areaIndex (2,7,9),true,(150483/1000000)⟩, ⟨areaIndex (0,1,4),false,(147371/500000)⟩,
   ⟨areaIndex (2,3,4),true,(167543/500000)⟩, ⟨areaIndex (1,7,9),false,(101979/200000)⟩, ⟨areaIndex (1,4,7),true,(29141/100000)⟩,
   ⟨areaIndex (0,4,7),true,(292627/1000000)⟩, ⟨areaIndex (7,8,9),true,(12527/125000)⟩, ⟨areaIndex (1,7,8),true,(10541/100000)⟩,
   ⟨areaIndex (1,7,9),true,(130061/500000)⟩, ⟨areaIndex (0,7,9),true,(12323/50000)⟩, ⟨areaIndex (0,3,8),true,(173399/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[35, 229, 255, 14, 266, 31, 16],⟨areaIndex (1,3,8),true,(130421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[219, 229, 11, 7, 266, 210],⟨areaIndex (1,4,7),false,(538213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[220, 230, 12, 8, 263, 237],⟨areaIndex (3,4,7),true,(26063/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[215, 26, 251, 2, 7, 234, 231],⟨areaIndex (7,8,9),false,(271353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 233, 12, 252, 268, 263, 31],⟨areaIndex (0,5,8),true,(26367/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,2, true⟩,[214, 233, 14, 10, 272, 229, 227],⟨areaIndex (0,2,7),false,(347723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[215, 234, 15, 11, 272, 227, 154],⟨areaIndex (0,3,7),false,(85723/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[216, 235, 16, 12, 28, 225],⟨areaIndex (0,7,9),false,(491619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[217, 236, 17, 13, 224, 183, 253],⟨areaIndex (2,3,7),false,(9059/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, true⟩,[218, 237, 18, 14, 222, 185],⟨areaIndex (2,7,9),false,(9419/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[215, 23, 244, 7, 231, 269],⟨areaIndex (0,4,7),false,(131407/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[216, 24, 245, 8, 231, 230],⟨areaIndex (0,5,7),false,(647017/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(647017/1000000)⟩, ⟨areaIndex (0,4,7),false,(131407/250000)⟩, ⟨areaIndex (2,7,9),false,(9419/20000)⟩,
   ⟨areaIndex (2,3,7),false,(9059/20000)⟩, ⟨areaIndex (0,7,9),false,(491619/1000000)⟩, ⟨areaIndex (0,3,7),false,(85723/200000)⟩,
   ⟨areaIndex (0,2,7),false,(347723/500000)⟩, ⟨areaIndex (0,5,8),true,(26367/200000)⟩, ⟨areaIndex (7,8,9),false,(271353/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26063/250000)⟩, ⟨areaIndex (1,4,7),false,(538213/1000000)⟩, ⟨areaIndex (1,3,8),true,(130421/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[217, 25, 246, 9, 32, 38, 34],⟨areaIndex (1,2,7),true,(81333/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[218, 26, 247, 10, 44, 264],⟨areaIndex (1,3,7),true,(52143/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[219, 27, 248, 11, 225, 224],⟨areaIndex (1,5,7),false,(18221/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[220, 28, 249, 12, 18, 261],⟨areaIndex (2,3,7),true,(34459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[221, 29, 250, 13, 221],⟨areaIndex (4,5,7),false,(17539/50000)⟩⟩, .regular ⟨.polynomial 29,[272, 24],⟨areaIndex (0,4,9),true,(350033/500000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 250],⟨areaIndex (1,3,4),true,(35263/50000)⟩⟩, .regular ⟨.polynomial 31,[27, 26],⟨areaIndex (1,4,9),true,(178119/250000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 15, 253],⟨areaIndex (0,3,5),true,(199117/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 276, 250],⟨areaIndex (0,4,8),false,(84907/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 277, 249],⟨areaIndex (0,5,7),true,(63567/200000)⟩⟩, .regular ⟨.polynomial 34,[11, 278, 250],⟨areaIndex (0,5,8),false,(461017/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(461017/1000000)⟩, ⟨areaIndex (0,5,7),true,(63567/200000)⟩, ⟨areaIndex (0,4,8),false,(84907/250000)⟩,
   ⟨areaIndex (0,3,5),true,(199117/500000)⟩, ⟨areaIndex (1,4,9),true,(178119/250000)⟩, ⟨areaIndex (1,3,4),true,(35263/50000)⟩,
   ⟨areaIndex (0,4,9),true,(350033/500000)⟩, ⟨areaIndex (4,5,7),false,(17539/50000)⟩, ⟨areaIndex (2,3,7),true,(34459/250000)⟩,
   ⟨areaIndex (1,5,7),false,(18221/25000)⟩, ⟨areaIndex (1,3,7),true,(52143/250000)⟩, ⟨areaIndex (1,2,7),true,(81333/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[24, 272, 266],⟨areaIndex (1,2,4),true,(335877/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 268, 22],⟨areaIndex (2,3,4),true,(20943/62500)⟩⟩,
   .regular ⟨.polynomial 37,[269, 27, 254],⟨areaIndex (2,4,9),true,(336483/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 259, 256],⟨areaIndex (3,4,8),true,(72563/250000)⟩⟩,
   .regular ⟨.polynomial 50,[292, 10, 49, 287, 30],⟨areaIndex (0,5,9),true,(50367/200000)⟩⟩, .regular ⟨.polynomial 39,[296, 280, 293, 49, 206],⟨areaIndex (1,2,5),true,(44081/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 47, 283, 11, 239],⟨areaIndex (1,2,3),true,(56487/500000)⟩⟩, .regular ⟨.polynomial 4,[292, 265, 10, 28, 236],⟨areaIndex (0,3,7),true,(96763/500000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 263, 180, 266, 25],⟨areaIndex (3,5,9),true,(112803/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 268, 14, 278, 208],⟨areaIndex (1,3,9),true,(105541/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 268, 11, 31, 27],⟨areaIndex (4,5,7),true,(88/625)⟩⟩, .regular ⟨.polynomial 47,[56, 8, 17, 288, 244],⟨areaIndex (0,2,9),true,(54849/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(54849/500000)⟩, ⟨areaIndex (4,5,7),true,(88/625)⟩, ⟨areaIndex (1,3,9),true,(105541/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(112803/1000000)⟩, ⟨areaIndex (0,3,7),true,(96763/500000)⟩, ⟨areaIndex (1,2,3),true,(56487/500000)⟩,
   ⟨areaIndex (1,2,5),true,(44081/250000)⟩, ⟨areaIndex (0,5,9),true,(50367/200000)⟩, ⟨areaIndex (3,4,8),true,(72563/250000)⟩,
   ⟨areaIndex (2,4,9),true,(336483/1000000)⟩, ⟨areaIndex (2,3,4),true,(20943/62500)⟩, ⟨areaIndex (1,2,4),true,(335877/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[4, 284, 268, 301, 291, 17, 34],⟨areaIndex (0,3,8),true,(2712/15625)⟩⟩, .regular ⟨.polynomial 11,[43, 4, 265, 16, 19, 271, 242],⟨areaIndex (0,7,9),true,(246611/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[43, 5, 266, 289, 18, 272, 243],⟨areaIndex (1,7,9),true,(32523/125000)⟩⟩, .regular ⟨.polynomial 51,[302, 268, 13, 294, 301, 271, 260],⟨areaIndex (2,7,8),true,(101209/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[275, 295, 22, 272, 188, 269, 261],⟨areaIndex (7,8,9),true,(100217/1000000)⟩⟩, .regular ⟨.polynomial 52,[280, 1, 268],⟨areaIndex (2,5,7),true,(287209/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[39, 276, 7],⟨areaIndex (3,4,5),true,(84513/250000)⟩⟩, .regular ⟨.polynomial 43,[272, 271, 2],⟨areaIndex (4,8,9),true,(286217/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[25],⟨areaIndex (0,1,4),false,(14737/50000)⟩⟩, .regular ⟨.polynomial 54,[2],⟨areaIndex (2,3,5),false,(165487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[267, 43, 52, 14, 223, 1],⟨areaIndex (0,1,7),false,(265851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[268, 44, 53, 15, 11, 292, 20],⟨areaIndex (2,7,9),true,(75281/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(75281/500000)⟩, ⟨areaIndex (0,1,7),false,(265851/1000000)⟩, ⟨areaIndex (2,3,5),false,(165487/250000)⟩,
   ⟨areaIndex (0,1,4),false,(14737/50000)⟩, ⟨areaIndex (4,8,9),true,(286217/1000000)⟩, ⟨areaIndex (3,4,5),true,(84513/250000)⟩,
   ⟨areaIndex (2,5,7),true,(287209/1000000)⟩, ⟨areaIndex (7,8,9),true,(100217/1000000)⟩, ⟨areaIndex (2,7,8),true,(101209/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(32523/125000)⟩, ⟨areaIndex (0,7,9),true,(246611/1000000)⟩, ⟨areaIndex (0,3,8),true,(2712/15625)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[37, 277, 303, 62, 315, 23, 35],⟨areaIndex (1,2,8),true,(18763/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[38, 278, 304, 63, 315, 30, 35],⟨areaIndex (1,3,8),true,(260843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[39, 279, 305, 64, 71, 30, 11],⟨areaIndex (1,8,9),true,(119831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,7, true⟩,[40, 280, 306, 65, 44, 48],⟨areaIndex (3,7,8),false,(247387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,5, true⟩,[41, 281, 307, 66, 271, 35],⟨areaIndex (4,5,8),false,(376939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[271, 281, 15, 59, 318, 262],⟨areaIndex (1,4,7),false,(538059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[272, 282, 16, 60, 25, 258],⟨areaIndex (5,7,9),false,(187249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[43, 282, 310, 50, 319, 40],⟨areaIndex (1,5,8),false,(505951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[44, 283, 311, 51, 319, 302, 40],⟨areaIndex (2,3,8),true,(122/625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[269, 29, 305, 7, 269],⟨areaIndex (3,4,8),false,(270231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[270, 30, 306, 8, 267, 293],⟨areaIndex (4,8,9),false,(530791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 288, 67, 307, 323, 318, 36],⟨areaIndex (0,5,8),true,(131861/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(131861/1000000)⟩, ⟨areaIndex (4,8,9),false,(530791/1000000)⟩, ⟨areaIndex (3,4,8),false,(270231/500000)⟩,
   ⟨areaIndex (2,3,8),true,(122/625)⟩, ⟨areaIndex (1,5,8),false,(505951/1000000)⟩, ⟨areaIndex (5,7,9),false,(187249/500000)⟩,
   ⟨areaIndex (1,4,7),false,(538059/1000000)⟩, ⟨areaIndex (4,5,8),false,(376939/1000000)⟩, ⟨areaIndex (3,7,8),false,(247387/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(119831/500000)⟩, ⟨areaIndex (1,3,8),true,(260843/1000000)⟩, ⟨areaIndex (1,2,8),true,(18763/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[269, 16, 9, 308, 327, 284, 282],⟨areaIndex (0,2,8),false,(527433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[270, 17, 10, 309, 327, 282, 209],⟨areaIndex (0,3,8),false,(213937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[271, 18, 11, 310, 83, 280],⟨areaIndex (0,8,9),false,(237771/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,2, true⟩,[272, 19, 12, 311, 278, 276],⟨areaIndex (1,2,8),false,(253373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[273, 20, 13, 312, 273],⟨areaIndex (1,8,9),false,(32193/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 298, 304, 8, 332, 331, 329],⟨areaIndex (0,1,8),true,(101171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[271, 31, 300, 63, 35, 41, 36],⟨areaIndex (1,2,7),true,(162851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[9, 296, 299, 64, 333, 332, 1],⟨areaIndex (0,1,7),true,(110551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,9, false⟩,[10, 297, 300, 65, 303, 9],⟨areaIndex (4,7,9),false,(332117/1000000)⟩⟩, .regular ⟨.polynomial 29,[324, 28],⟨areaIndex (0,4,9),true,(700067/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[78, 29],⟨areaIndex (1,4,9),true,(712477/1000000)⟩⟩, .regular ⟨.polynomial 32,[34, 11, 304],⟨areaIndex (0,3,5),true,(398429/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(398429/1000000)⟩, ⟨areaIndex (1,4,9),true,(712477/1000000)⟩, ⟨areaIndex (0,4,9),true,(700067/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(332117/1000000)⟩, ⟨areaIndex (0,1,7),true,(110551/1000000)⟩, ⟨areaIndex (1,2,7),true,(162851/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(101171/1000000)⟩, ⟨areaIndex (1,8,9),false,(32193/62500)⟩, ⟨areaIndex (1,2,8),false,(253373/500000)⟩,
   ⟨areaIndex (0,8,9),false,(237771/500000)⟩, ⟨areaIndex (0,3,8),false,(213937/500000)⟩, ⟨areaIndex (0,2,8),false,(527433/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 34,[12, 327, 299],⟨areaIndex (0,5,7),true,(317861/1000000)⟩⟩, .regular ⟨.polynomial 35,[24, 321, 315],⟨areaIndex (1,2,4),true,(42013/125000)⟩⟩,
   .regular ⟨.polynomial 37,[317, 26, 302],⟨areaIndex (2,4,9),true,(168281/500000)⟩⟩, .regular ⟨.polynomial 50,[339, 5, 96, 334, 30],⟨areaIndex (0,5,9),true,(251837/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[343, 327, 340, 45, 253],⟨areaIndex (1,2,5),true,(5511/31250)⟩⟩, .regular ⟨.polynomial 45,[344, 6, 342, 330, 292],⟨areaIndex (0,1,9),true,(98069/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 44, 331, 59, 287],⟨areaIndex (1,2,3),true,(56503/500000)⟩⟩, .regular ⟨.polynomial 4,[340, 313, 7, 76, 284],⟨areaIndex (0,3,7),true,(193563/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 311, 228, 314, 73],⟨areaIndex (3,5,9),true,(22569/200000)⟩⟩, .regular ⟨.polynomial 40,[2, 316, 62, 326, 256],⟨areaIndex (1,3,9),true,(52773/500000)⟩⟩,
   .regular ⟨.polynomial 10,[88, 316, 9, 79, 75],⟨areaIndex (4,5,7),true,(70403/500000)⟩⟩, .regular ⟨.polynomial 47,[5, 8, 13, 336, 292],⟨areaIndex (0,2,9),true,(27427/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(27427/250000)⟩, ⟨areaIndex (4,5,7),true,(70403/500000)⟩, ⟨areaIndex (1,3,9),true,(52773/500000)⟩,
   ⟨areaIndex (3,5,9),true,(22569/200000)⟩, ⟨areaIndex (0,3,7),true,(193563/1000000)⟩, ⟨areaIndex (1,2,3),true,(56503/500000)⟩,
   ⟨areaIndex (0,1,9),true,(98069/1000000)⟩, ⟨areaIndex (1,2,5),true,(5511/31250)⟩, ⟨areaIndex (0,5,9),true,(251837/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(168281/500000)⟩, ⟨areaIndex (1,2,4),true,(42013/125000)⟩, ⟨areaIndex (0,5,7),true,(317861/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 42,[4, 332, 316, 349, 339, 65, 30],⟨areaIndex (0,3,8),true,(21703/125000)⟩⟩, .regular ⟨.polynomial 11,[91, 4, 313, 13, 15, 319, 290],⟨areaIndex (0,7,9),true,(246667/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[91, 5, 314, 337, 15, 320, 291],⟨areaIndex (1,7,9),true,(260207/1000000)⟩⟩, .regular ⟨.polynomial 53,[84, 321, 4],⟨areaIndex (3,4,5),true,(169029/500000)⟩⟩,
   .regular ⟨.polynomial 54,[0],⟨areaIndex (2,3,5),false,(330971/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[310, 86, 95, 9, 5, 334, 14],⟨areaIndex (2,7,9),true,(2353/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[311, 62, 104, 5, 267, 45],⟨areaIndex (0,1,8),false,(24883/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[80, 320, 346, 105, 358, 17, 24],⟨areaIndex (1,2,8),true,(75091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[310, 320, 6, 98, 357, 301],⟨areaIndex (1,4,7),false,(269001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 322, 101, 341, 357, 352, 20],⟨areaIndex (0,5,8),true,(131869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[303, 322, 7, 99, 306, 12],⟨areaIndex (1,3,7),false,(475503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[6, 328, 334, 38, 6],⟨areaIndex (3,5,8),false,(186871/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(186871/500000)⟩, ⟨areaIndex (1,3,7),false,(475503/1000000)⟩, ⟨areaIndex (0,5,8),true,(131869/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(269001/500000)⟩, ⟨areaIndex (1,2,8),true,(75091/500000)⟩, ⟨areaIndex (0,1,8),false,(24883/125000)⟩,
   ⟨areaIndex (2,7,9),true,(2353/15625)⟩, ⟨areaIndex (2,3,5),false,(330971/500000)⟩, ⟨areaIndex (3,4,5),true,(169029/500000)⟩,
   ⟨areaIndex (1,7,9),true,(260207/1000000)⟩, ⟨areaIndex (0,7,9),true,(246667/1000000)⟩, ⟨areaIndex (0,3,8),true,(21703/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[301, 13, 330, 93, 17, 22, 19],⟨areaIndex (1,2,7),true,(32583/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[39, 326, 329, 94, 1, 44],⟨areaIndex (5,7,8),false,(949/3125)⟩⟩,
   .regular ⟨.polynomial 32,[13, 4, 331],⟨areaIndex (0,3,5),true,(398493/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 354, 326],⟨areaIndex (0,5,7),true,(317869/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 348, 342],⟨areaIndex (1,2,4),true,(168091/500000)⟩⟩, .regular ⟨.polynomial 37,[344, 11, 329],⟨areaIndex (2,4,9),true,(21037/62500)⟩⟩,
   .regular ⟨.polynomial 39,[369, 353, 366, 23, 279],⟨areaIndex (1,2,5),true,(88181/500000)⟩⟩, .regular ⟨.polynomial 2,[2, 21, 356, 84, 312],⟨areaIndex (1,2,3),true,(113017/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[365, 338, 5, 101, 309],⟨areaIndex (0,3,7),true,(7743/40000)⟩⟩, .regular ⟨.polynomial 48,[6, 336, 253, 339, 98],⟨areaIndex (3,5,9),true,(112859/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 341, 87, 351, 281],⟨areaIndex (1,3,9),true,(105547/1000000)⟩⟩, .regular ⟨.polynomial 7,[372, 19, 366, 88, 328],⟨areaIndex (1,4,5),true,(119363/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(119363/1000000)⟩, ⟨areaIndex (1,3,9),true,(105547/1000000)⟩, ⟨areaIndex (3,5,9),true,(112859/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(7743/40000)⟩, ⟨areaIndex (1,2,3),true,(113017/1000000)⟩, ⟨areaIndex (1,2,5),true,(88181/500000)⟩,
   ⟨areaIndex (2,4,9),true,(21037/62500)⟩, ⟨areaIndex (1,2,4),true,(168091/500000)⟩, ⟨areaIndex (0,5,7),true,(317869/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(398493/1000000)⟩, ⟨areaIndex (5,7,8),false,(949/3125)⟩, ⟨areaIndex (1,2,7),true,(32583/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 10,[114, 342, 8, 105, 101],⟨areaIndex (4,5,7),true,(17601/125000)⟩⟩, .regular ⟨.polynomial 47,[31, 7, 39, 362, 318],⟨areaIndex (0,2,9),true,(109711/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 358, 342, 375, 365, 91, 17],⟨areaIndex (0,3,8),true,(43411/250000)⟩⟩, .regular ⟨.polynomial 11,[117, 5, 339, 12, 41, 345, 316],⟨areaIndex (0,7,9),true,(49337/200000)⟩⟩,
   .regular ⟨.polynomial 12,[117, 6, 340, 363, 41, 346, 317],⟨areaIndex (1,7,9),true,(130107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[334, 110, 119, 8, 3, 358, 11],⟨areaIndex (2,7,9),true,(75301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[103, 343, 369, 128, 381, 13, 17],⟨areaIndex (1,2,8),true,(150209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[104, 344, 370, 129, 37, 44, 2],⟨areaIndex (1,8,9),true,(239669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[334, 344, 4, 122, 381, 325],⟨areaIndex (1,4,7),false,(8406/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[0, 346, 125, 365, 381, 376, 17],⟨areaIndex (0,5,8),true,(4121/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,8, false⟩,[323, 9, 352, 115, 56, 132, 0],⟨areaIndex (0,7,8),false,(23069/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[324, 10, 353, 116, 15, 18, 16],⟨areaIndex (1,2,7),true,(162937/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(162937/1000000)⟩, ⟨areaIndex (0,7,8),false,(23069/100000)⟩, ⟨areaIndex (0,5,8),true,(4121/31250)⟩,
   ⟨areaIndex (1,4,7),false,(8406/15625)⟩, ⟨areaIndex (1,8,9),true,(239669/1000000)⟩, ⟨areaIndex (1,2,8),true,(150209/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(75301/500000)⟩, ⟨areaIndex (1,7,9),true,(130107/500000)⟩, ⟨areaIndex (0,7,9),true,(49337/200000)⟩,
   ⟨areaIndex (0,3,8),true,(43411/250000)⟩, ⟨areaIndex (0,2,9),true,(109711/1000000)⟩, ⟨areaIndex (4,5,7),true,(17601/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[9, 2, 353],⟨areaIndex (0,3,5),true,(99629/250000)⟩⟩, .regular ⟨.polynomial 34,[3, 376, 348],⟨areaIndex (0,5,7),true,(19867/62500)⟩⟩,
   .regular ⟨.polynomial 35,[7, 370, 364],⟨areaIndex (1,2,4),true,(336209/1000000)⟩⟩, .regular ⟨.polynomial 37,[366, 9, 351],⟨areaIndex (2,4,9),true,(168301/500000)⟩⟩,
   .regular ⟨.polynomial 39,[391, 375, 388, 20, 301],⟨areaIndex (1,2,5),true,(35273/200000)⟩⟩, .regular ⟨.polynomial 55,[389, 54, 47, 17, 80],⟨areaIndex (1,5,9),true,(10581/40000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 19, 379, 107, 335],⟨areaIndex (1,2,3),true,(5651/50000)⟩⟩, .regular ⟨.polynomial 4,[388, 361, 6, 124, 332],⟨areaIndex (0,3,7),true,(9679/50000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 359, 276, 362, 121],⟨areaIndex (3,5,9),true,(3527/31250)⟩⟩, .regular ⟨.polynomial 10,[135, 363, 7, 126, 122],⟨areaIndex (4,5,7),true,(140809/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[52, 6, 60, 383, 339],⟨areaIndex (0,2,9),true,(6857/62500)⟩⟩, .regular ⟨.polynomial 42,[3, 379, 363, 396, 386, 112, 14],⟨areaIndex (0,3,8),true,(173651/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(173651/1000000)⟩, ⟨areaIndex (0,2,9),true,(6857/62500)⟩, ⟨areaIndex (4,5,7),true,(140809/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(3527/31250)⟩, ⟨areaIndex (0,3,7),true,(9679/50000)⟩, ⟨areaIndex (1,2,3),true,(5651/50000)⟩,
   ⟨areaIndex (1,5,9),true,(10581/40000)⟩, ⟨areaIndex (1,2,5),true,(35273/200000)⟩, ⟨areaIndex (2,4,9),true,(168301/500000)⟩,
   ⟨areaIndex (1,2,4),true,(336209/1000000)⟩, ⟨areaIndex (0,5,7),true,(19867/62500)⟩, ⟨areaIndex (0,3,5),true,(99629/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 11,[138, 3, 360, 11, 62, 366, 337],⟨areaIndex (0,7,9),true,(61673/250000)⟩⟩, .regular ⟨.polynomial 15,[368, 11, 63, 367, 281, 3, 354],⟨areaIndex (5,7,9),true,(65853/500000)⟩⟩,
   .regular ⟨.polynomial 56,[2, 16, 367],⟨areaIndex (0,3,5),true,(398523/1000000)⟩⟩, .regular ⟨.polynomial 53,[132, 369, 5],⟨areaIndex (3,4,5),true,(338061/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[341, 370, 6],⟨areaIndex (3,4,7),false,(314223/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 365, 3],⟨areaIndex (4,5,9),true,(73103/200000)⟩⟩,
   .regular ⟨.polynomial 27,[14],⟨areaIndex (2,4,5),false,(331699/500000)⟩⟩, .regular ⟨.polynomial 57,[1],⟨areaIndex (2,5,9),false,(126897/200000)⟩⟩,
   .regular ⟨.polynomial 58,[2],⟨areaIndex (3,4,9),false,(257311/500000)⟩⟩, .regular ⟨.polynomial 59,[5],⟨areaIndex (3,5,9),false,(135519/250000)⟩⟩,
   .regular ⟨.polynomial 54,[6],⟨areaIndex (2,3,5),false,(661939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[364, 140, 149, 15, 12, 388, 19],⟨areaIndex (2,7,9),true,(75303/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(75303/500000)⟩, ⟨areaIndex (2,3,5),false,(661939/1000000)⟩, ⟨areaIndex (3,5,9),false,(135519/250000)⟩,
   ⟨areaIndex (3,4,9),false,(257311/500000)⟩, ⟨areaIndex (2,5,9),false,(126897/200000)⟩, ⟨areaIndex (2,4,5),false,(331699/500000)⟩,
   ⟨areaIndex (4,5,9),true,(73103/200000)⟩, ⟨areaIndex (3,4,7),false,(314223/1000000)⟩, ⟨areaIndex (3,4,5),true,(338061/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(398523/1000000)⟩, ⟨areaIndex (5,7,9),true,(65853/500000)⟩, ⟨areaIndex (0,7,9),true,(61673/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[133, 373, 399, 158, 411, 21, 24],⟨areaIndex (1,2,8),true,(75109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[363, 373, 12, 151, 410, 354],⟨areaIndex (1,4,7),false,(537977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[134, 373, 401, 28, 294, 17, 377],⟨areaIndex (3,8,9),true,(99973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 376, 155, 395, 411, 406, 25],⟨areaIndex (0,5,8),true,(131873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[5, 381, 387, 91, 5],⟨areaIndex (2,3,8),false,(475939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[6, 382, 388, 92, 6],⟨areaIndex (3,5,8),false,(373739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[7, 383, 389, 93, 356, 8],⟨areaIndex (3,8,9),false,(18083/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[356, 21, 385, 148, 412, 16],⟨areaIndex (0,3,7),true,(193581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[357, 22, 386, 149, 25, 29, 27],⟨areaIndex (1,2,7),true,(2546/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[358, 23, 387, 150, 10, 14],⟨areaIndex (2,5,7),false,(268413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, false⟩,[359, 24, 388, 151, 13, 12],⟨areaIndex (3,7,9),false,(398139/1000000)⟩⟩, .support 60 ⟨areaIndex (0,3,9), areaIndex (3,7,9), areaIndex (0,7,9), (1471369/1000000)⟩ [147, 0] ⟨areaIndex (0,3,9),false,(673997/1000000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(673997/1000000)⟩, ⟨areaIndex (3,7,9),false,(398139/1000000)⟩, ⟨areaIndex (2,5,7),false,(268413/500000)⟩,
   ⟨areaIndex (1,2,7),true,(2546/15625)⟩, ⟨areaIndex (0,3,7),true,(193581/1000000)⟩, ⟨areaIndex (3,8,9),false,(18083/40000)⟩,
   ⟨areaIndex (3,5,8),false,(373739/1000000)⟩, ⟨areaIndex (2,3,8),false,(475939/1000000)⟩, ⟨areaIndex (0,5,8),true,(131873/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(99973/1000000)⟩, ⟨areaIndex (1,4,7),false,(537977/1000000)⟩, ⟨areaIndex (1,2,8),true,(75109/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 32,[24, 8, 389],⟨areaIndex (0,3,5),true,(99631/250000)⟩⟩, .regular ⟨.polynomial 34,[9, 412, 384],⟨areaIndex (0,5,7),true,(317873/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 406, 400],⟨areaIndex (1,2,4),true,(168109/500000)⟩⟩, .regular ⟨.polynomial 37,[402, 15, 387],⟨areaIndex (2,4,9),true,(168303/500000)⟩⟩,
   .regular ⟨.polynomial 61,[6, 120, 387],⟨areaIndex (2,5,8),false,(342617/1000000)⟩⟩, .regular ⟨.polynomial 61,[7, 400, 388],⟨areaIndex (2,7,8),false,(175413/500000)⟩⟩,
   .regular ⟨.polynomial 62,[429, 5, 426, 425, 339],⟨areaIndex (0,2,5),true,(19683/100000)⟩⟩, .regular ⟨.polynomial 63,[430, 31, 97, 426, 340],⟨areaIndex (0,2,8),true,(67569/500000)⟩⟩,
   .regular ⟨.polynomial 39,[431, 415, 428, 37, 341],⟨areaIndex (1,2,5),true,(88183/500000)⟩⟩, .regular ⟨.polynomial 2,[6, 58, 418, 146, 374],⟨areaIndex (1,2,3),true,(113021/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 397, 314, 400, 159],⟨areaIndex (3,5,9),true,(56433/500000)⟩⟩, .regular ⟨.polynomial 40,[1, 402, 148, 412, 342],⟨areaIndex (1,3,9),true,(26387/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(26387/250000)⟩, ⟨areaIndex (3,5,9),true,(56433/500000)⟩, ⟨areaIndex (1,2,3),true,(113021/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(88183/500000)⟩, ⟨areaIndex (0,2,8),true,(67569/500000)⟩, ⟨areaIndex (0,2,5),true,(19683/100000)⟩,
   ⟨areaIndex (2,7,8),false,(175413/500000)⟩, ⟨areaIndex (2,5,8),false,(342617/1000000)⟩, ⟨areaIndex (2,4,9),true,(168303/500000)⟩,
   ⟨areaIndex (1,2,4),true,(168109/500000)⟩, ⟨areaIndex (0,5,7),true,(317873/1000000)⟩, ⟨areaIndex (0,3,5),true,(99631/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 64,[37, 30, 92, 8, 386],⟨areaIndex (2,5,9),true,(141877/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 417, 401, 434, 424, 150, 23],⟨areaIndex (0,3,8),true,(173653/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[425, 99, 129, 435, 37, 418, 24],⟨areaIndex (0,8,9),true,(371/2000)⟩⟩, .regular ⟨.polynomial 66,[35, 105, 430, 121, 14, 419, 392],⟨areaIndex (1,5,8),true,(112533/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[178, 5, 400, 15, 102, 406, 377],⟨areaIndex (0,7,9),true,(123347/500000)⟩⟩, .regular ⟨.polynomial 12,[178, 6, 401, 424, 102, 407, 378],⟨areaIndex (1,7,9),true,(130109/500000)⟩⟩,
   .regular ⟨.polynomial 67,[113, 4, 25],⟨areaIndex (0,2,3),false,(829719/1000000)⟩⟩, .regular ⟨.polynomial 56,[5, 27, 408],⟨areaIndex (0,3,5),true,(199263/500000)⟩⟩,
   .regular ⟨.polynomial 68,[162, 180, 21],⟨areaIndex (1,3,9),false,(349731/500000)⟩⟩, .regular ⟨.polynomial 69,[5, 185, 404],⟨areaIndex (1,5,7),true,(310943/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18],⟨areaIndex (2,4,5),false,(331697/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[400, 176, 185, 27, 48, 424, 19],⟨areaIndex (2,7,9),true,(150607/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(150607/1000000)⟩, ⟨areaIndex (2,4,5),false,(331697/500000)⟩, ⟨areaIndex (1,5,7),true,(310943/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(349731/500000)⟩, ⟨areaIndex (0,3,5),true,(199263/500000)⟩, ⟨areaIndex (0,2,3),false,(829719/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(130109/500000)⟩, ⟨areaIndex (0,7,9),true,(123347/500000)⟩, ⟨areaIndex (1,5,8),true,(112533/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(371/2000)⟩, ⟨areaIndex (0,3,8),true,(173653/1000000)⟩, ⟨areaIndex (2,5,9),true,(141877/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[169, 409, 435, 194, 447, 21, 27],⟨areaIndex (1,2,8),true,(150221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[170, 410, 436, 195, 446, 35],⟨areaIndex (1,4,8),false,(328907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[400, 410, 9, 188, 447, 391],⟨areaIndex (1,4,7),false,(21519/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,8, false⟩,[401, 411, 10, 189, 117, 431, 118],⟨areaIndex (1,7,8),false,(27953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[396, 156, 432, 134, 437, 429, 24],⟨areaIndex (2,8,9),true,(41013/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[394, 413, 11, 190, 26, 361],⟨areaIndex (2,4,7),false,(100317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,5, false⟩,[395, 414, 12, 191, 437, 391, 19],⟨areaIndex (3,5,7),false,(113547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,8, true⟩,[396, 415, 13, 192, 435, 128],⟨areaIndex (4,7,8),false,(311477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[397, 144, 72, 436, 400, 20],⟨areaIndex (1,3,8),false,(31507/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[35, 416, 149, 428, 10, 432],⟨areaIndex (2,4,8),false,(41743/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[36, 417, 150, 429, 50, 180],⟨areaIndex (2,8,9),false,(124059/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[396, 61, 425, 188, 454, 453, 28],⟨areaIndex (0,2,7),true,(46897/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(46897/200000)⟩, ⟨areaIndex (2,8,9),false,(124059/250000)⟩, ⟨areaIndex (2,4,8),false,(41743/100000)⟩,
   ⟨areaIndex (1,3,8),false,(31507/62500)⟩, ⟨areaIndex (4,7,8),false,(311477/1000000)⟩, ⟨areaIndex (3,5,7),false,(113547/500000)⟩,
   ⟨areaIndex (2,4,7),false,(100317/250000)⟩, ⟨areaIndex (2,8,9),true,(41013/250000)⟩, ⟨areaIndex (1,7,8),false,(27953/100000)⟩,
   ⟨areaIndex (1,4,7),false,(21519/40000)⟩, ⟨areaIndex (1,4,8),false,(328907/1000000)⟩, ⟨areaIndex (1,2,8),true,(150221/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[397, 62, 426, 189, 453, 16],⟨areaIndex (0,3,7),true,(96791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[398, 63, 427, 190, 27, 34, 28],⟨areaIndex (1,2,7),true,(162947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[399, 64, 428, 191, 51, 15],⟨areaIndex (2,5,7),false,(536823/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(536823/1000000)⟩, ⟨areaIndex (1,2,7),true,(162947/1000000)⟩, ⟨areaIndex (0,3,7),true,(96791/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(14737/50000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(328367672919/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(110551/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(265851/1000000)⟩, ⟨areaIndex (0,1,8),true,(101171/1000000)⟩, ⟨areaIndex (0,1,8),false,(24883/125000)⟩,
   ⟨areaIndex (0,1,9),true,(98069/1000000)⟩, ⟨areaIndex (0,1,9),false,(184773/500000)⟩, ⟨areaIndex (0,2,3),true,(7784698081/31250000000)⟩,
   ⟨areaIndex (0,2,3),false,(829719/1000000)⟩, ⟨areaIndex (0,2,4),true,(84892495949/250000000000)⟩, ⟨areaIndex (0,2,4),false,(13172688639/15625000000)⟩,
   ⟨areaIndex (0,2,5),true,(19683/100000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(46897/200000)⟩,
   ⟨areaIndex (0,2,7),false,(347723/500000)⟩, ⟨areaIndex (0,2,8),true,(67569/500000)⟩, ⟨areaIndex (0,2,8),false,(527433/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(6857/62500)⟩, ⟨areaIndex (0,2,9),false,(344397523383/500000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(199263/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(96791/500000)⟩, ⟨areaIndex (0,3,7),false,(85723/200000)⟩, ⟨areaIndex (0,3,8),true,(173653/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(213937/500000)⟩, ⟨areaIndex (0,3,9),true,(121649/1000000)⟩, ⟨areaIndex (0,3,9),false,(673997/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(493025463153/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(292627/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(131407/250000)⟩, ⟨areaIndex (0,4,8),true,(106627/1000000)⟩, ⟨areaIndex (0,4,8),false,(84907/250000)⟩,
   ⟨areaIndex (0,4,9),true,(700067/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(317873/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(647017/1000000)⟩, ⟨areaIndex (0,5,8),true,(131873/1000000)⟩, ⟨areaIndex (0,5,8),false,(461017/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(251837/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(23069/100000)⟩, ⟨areaIndex (0,7,9),true,(123347/500000)⟩, ⟨areaIndex (0,7,9),false,(491619/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(371/2000)⟩, ⟨areaIndex (0,8,9),false,(237771/500000)⟩, ⟨areaIndex (1,2,3),true,(113021/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(168109/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(88183/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(162947/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(15749/25000)⟩, ⟨areaIndex (1,2,8),true,(150221/1000000)⟩, ⟨areaIndex (1,2,8),false,(253373/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(143918740121/250000000000)⟩, ⟨areaIndex (1,3,4),true,(35263/50000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(467282217441/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(52143/250000)⟩, ⟨areaIndex (1,3,7),false,(475503/1000000)⟩, ⟨areaIndex (1,3,8),true,(260843/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(31507/62500)⟩, ⟨areaIndex (1,3,9),true,(26387/250000)⟩, ⟨areaIndex (1,3,9),false,(349731/500000)⟩,
   ⟨areaIndex (1,4,5),true,(119363/1000000)⟩, ⟨areaIndex (1,4,5),false,(560169/1000000)⟩, ⟨areaIndex (1,4,7),true,(29141/100000)⟩,
   ⟨areaIndex (1,4,7),false,(21519/40000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(328907/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(712477/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(310943/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(18221/25000)⟩, ⟨areaIndex (1,5,8),true,(112533/1000000)⟩, ⟨areaIndex (1,5,8),false,(505951/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(10581/40000)⟩, ⟨areaIndex (1,5,9),false,(97272667359/100000000000)⟩, ⟨areaIndex (1,7,8),true,(10541/100000)⟩,
   ⟨areaIndex (1,7,8),false,(27953/100000)⟩, ⟨areaIndex (1,7,9),true,(130109/500000)⟩, ⟨areaIndex (1,7,9),false,(101979/200000)⟩,
   ⟨areaIndex (1,8,9),true,(239669/1000000)⟩, ⟨areaIndex (1,8,9),false,(32193/62500)⟩, ⟨areaIndex (2,3,4),true,(20943/62500)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),true,(425658751511/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(661939/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(34459/250000)⟩, ⟨areaIndex (2,3,7),false,(9059/20000)⟩, ⟨areaIndex (2,3,8),true,(122/625)⟩,
   ⟨areaIndex (2,3,8),false,(475939/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(27722178003/62500000000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(331697/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(100317/250000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(41743/100000)⟩,
   ⟨areaIndex (2,4,9),true,(168303/500000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (2,5,7),true,(287209/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(536823/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(342617/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(141877/1000000)⟩, ⟨areaIndex (2,5,9),false,(126897/200000)⟩, ⟨areaIndex (2,7,8),true,(101209/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(175413/500000)⟩, ⟨areaIndex (2,7,9),true,(150607/1000000)⟩, ⟨areaIndex (2,7,9),false,(9419/20000)⟩,
   ⟨areaIndex (2,8,9),true,(41013/250000)⟩, ⟨areaIndex (2,8,9),false,(124059/250000)⟩, ⟨areaIndex (3,4,5),true,(338061/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(548031753833/1000000000000)⟩, ⟨areaIndex (3,4,7),true,(26063/250000)⟩, ⟨areaIndex (3,4,7),false,(314223/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(72563/250000)⟩, ⟨areaIndex (3,4,8),false,(270231/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(257311/500000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(113547/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(373739/1000000)⟩, ⟨areaIndex (3,5,9),true,(56433/500000)⟩,
   ⟨areaIndex (3,5,9),false,(135519/250000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(247387/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(398139/1000000)⟩, ⟨areaIndex (3,8,9),true,(99973/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(18083/40000)⟩, ⟨areaIndex (4,5,7),true,(140809/1000000)⟩, ⟨areaIndex (4,5,7),false,(17539/50000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(376939/1000000)⟩, ⟨areaIndex (4,5,9),true,(73103/200000)⟩,
   ⟨areaIndex (4,5,9),false,(713898915071/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(311477/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(332117/1000000)⟩, ⟨areaIndex (4,8,9),true,(286217/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(530791/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(949/3125)⟩,
   ⟨areaIndex (5,7,9),true,(65853/500000)⟩, ⟨areaIndex (5,7,9),false,(187249/500000)⟩, ⟨areaIndex (7,8,9),true,(100217/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(271353/1000000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmpStage0
