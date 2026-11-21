module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmStage0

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(18575646063/40000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(548031753833/1000000000000)⟩,
   ⟨areaIndex (2,7,9),false,(265369302051/500000000000)⟩, ⟨areaIndex (2,3,9),false,(27722178003/62500000000)⟩, ⟨areaIndex (2,3,4),false,(863540507/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(97272667359/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(560169/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(143918740121/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(493025463153/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(344397523383/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(13172688639/15625000000)⟩, ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,1,5),false,(328367672919/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(425658751511/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(212442030567/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(467282217441/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(84892495949/250000000000)⟩, ⟨areaIndex (0,2,3),true,(7784698081/31250000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (18575646063/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (548031753833/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (265369302051/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (208572187923/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (212442030567/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .fan (1,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,4,5) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 4 0 3 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 1 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms29 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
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
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,4,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,3,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 8 1 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 4 7 2 3 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[(0,3,5),(3,5,9)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (1,4,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨0,1,5,7,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,5,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 1 8 0 3 4 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 3 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 5 7 0 3 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-1),[(2,4,5),(2,5,9)]), ((-1156/625),[(2,4,5)]), ((1156/625),[(4,5,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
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
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation56 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 8 0 3 4 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hbox hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 34],⟨areaIndex (0,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 62],⟨areaIndex (3,7,8),false,(248991/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 36],⟨areaIndex (1,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 2,[24, 67, 42],⟨areaIndex (0,3,7),false,(476841/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 60, 43],⟨areaIndex (1,4,7),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 4,[16, 59, 43],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 45, 42],⟨areaIndex (4,5,7),false,(22627/62500)⟩⟩, .regular ⟨.polynomial 6,[67, 62, 66, 65, 14],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[78, 45, 75, 57, 13],⟨areaIndex (0,3,9),true,(6209/40000)⟩⟩, .regular ⟨.polynomial 8,[76, 45, 75, 48, 11],⟨areaIndex (0,3,7),true,(41279/250000)⟩⟩,
   .regular ⟨.polynomial 9,[68, 46, 67, 49, 12],⟨areaIndex (1,3,7),true,(197067/1000000)⟩⟩, .regular ⟨.polynomial 10,[62, 47, 61, 50, 13],⟨areaIndex (2,3,7),true,(119579/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(119579/1000000)⟩, ⟨areaIndex (1,3,7),true,(197067/1000000)⟩, ⟨areaIndex (0,3,7),true,(41279/250000)⟩,
   ⟨areaIndex (0,3,9),true,(6209/40000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,5,7),false,(22627/62500)⟩,
   ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (1,4,7),false,(141661/200000)⟩, ⟨areaIndex (0,3,7),false,(476841/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(58891/200000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[85, 52, 77, 70, 33],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 12,[86, 51, 80, 67, 24],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 50, 77, 53, 10],⟨areaIndex (4,5,7),true,(27207/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 69, 49, 88, 76, 73, 10],⟨areaIndex (0,3,8),true,(126679/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[90, 47, 74, 77, 89, 50, 37],⟨areaIndex (1,7,8),true,(6511/62500)⟩⟩, .regular ⟨.polynomial 16,[38, 7, 56],⟨areaIndex (0,4,7),false,(23629/40000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 80, 53],⟨areaIndex (0,3,5),true,(312679/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 80, 50],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 19,[31, 9, 59],⟨areaIndex (1,4,7),false,(302119/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 68, 60],⟨areaIndex (2,3,4),true,(305579/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 58, 7],⟨areaIndex (3,4,5),true,(73707/250000)⟩⟩, .regular ⟨.polynomial 22,[90],⟨areaIndex (0,1,3),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(73707/250000)⟩, ⟨areaIndex (2,3,4),true,(305579/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(302119/500000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩, ⟨areaIndex (0,3,5),true,(312679/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(23629/40000)⟩, ⟨areaIndex (1,7,8),true,(6511/62500)⟩, ⟨areaIndex (0,3,8),true,(126679/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(27207/250000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[72],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 24,[62],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (3,5,9),false,(585309/1000000)⟩⟩, .support 26 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 3] ⟨areaIndex (1,3,9),true,(54397/500000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,3,5),false,(176293/250000)⟩⟩, .regular ⟨.polynomial 28,[77],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[51, 69, 10, 20, 51],⟨areaIndex (0,3,7),false,(464697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, false⟩,[52, 70, 11, 21, 51, 49],⟨areaIndex (0,5,7),false,(88551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[53, 71, 12, 22, 107, 24, 92],⟨areaIndex (1,2,7),true,(131987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[54, 72, 13, 23, 98, 10],⟨areaIndex (4,5,7),true,(6957/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[16, 65, 95, 20, 101, 24],⟨areaIndex (0,3,8),true,(17331/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[17, 66, 96, 21, 110, 95, 2],⟨areaIndex (1,2,8),true,(64611/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(64611/500000)⟩, ⟨areaIndex (0,3,8),true,(17331/125000)⟩, ⟨areaIndex (4,5,7),true,(6957/62500)⟩,
   ⟨areaIndex (1,2,7),true,(131987/1000000)⟩, ⟨areaIndex (0,5,7),false,(88551/125000)⟩, ⟨areaIndex (0,3,7),false,(464697/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(176293/250000)⟩, ⟨areaIndex (1,3,9),true,(54397/500000)⟩,
   ⟨areaIndex (3,5,9),false,(585309/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[18, 67, 97, 22, 110, 94, 25],⟨areaIndex (1,3,8),true,(30599/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[5, 65, 98, 99, 107, 87, 25],⟨areaIndex (2,3,8),true,(88383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[49, 76, 92, 1, 113, 63, 62],⟨areaIndex (0,2,8),false,(550117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[50, 77, 93, 2, 113, 60],⟨areaIndex (0,3,8),false,(89719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[51, 78, 94, 3, 111, 59, 57],⟨areaIndex (0,8,9),false,(566873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[52, 79, 95, 4, 56, 55],⟨areaIndex (1,2,8),false,(8208/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[53, 80, 96, 5, 51, 49],⟨areaIndex (1,8,9),false,(595509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[22, 74, 26, 97, 115, 108, 106],⟨areaIndex (0,5,8),true,(121627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 79, 88, 6, 119, 118, 116],⟨areaIndex (0,1,8),true,(10067/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[47, 11, 81, 84, 112, 26],⟨areaIndex (0,3,7),true,(170831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[48, 12, 82, 85, 67, 111],⟨areaIndex (0,4,7),false,(272483/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[49, 13, 83, 86, 67, 65],⟨areaIndex (0,5,7),false,(10392/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(10392/15625)⟩, ⟨areaIndex (0,4,7),false,(272483/500000)⟩, ⟨areaIndex (0,3,7),true,(170831/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(10067/100000)⟩, ⟨areaIndex (0,5,8),true,(121627/1000000)⟩, ⟨areaIndex (1,8,9),false,(595509/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(8208/15625)⟩, ⟨areaIndex (0,8,9),false,(566873/1000000)⟩, ⟨areaIndex (0,3,8),false,(89719/200000)⟩,
   ⟨areaIndex (0,2,8),false,(550117/1000000)⟩, ⟨areaIndex (2,3,8),true,(88383/500000)⟩, ⟨areaIndex (1,3,8),true,(30599/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[50, 14, 84, 87, 59, 35],⟨areaIndex (1,4,7),false,(571983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[51, 15, 85, 88, 59, 57],⟨areaIndex (1,5,7),false,(74917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[52, 16, 86, 89, 22, 103, 102],⟨areaIndex (1,7,9),true,(77633/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[53, 17, 87, 90, 29, 101],⟨areaIndex (2,3,7),true,(124089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[54, 18, 88, 91, 22, 100],⟨areaIndex (2,4,7),false,(8579/20000)⟩⟩, .support 29 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [111, 54] ⟨areaIndex (1,4,9),true,(160391/500000)⟩,
   .regular ⟨.polynomial 1,[37, 88],⟨areaIndex (1,3,4),true,(352013/500000)⟩⟩, .regular ⟨.polynomial 30,[20, 11, 90],⟨areaIndex (0,3,5),true,(14131/40000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 117, 87],⟨areaIndex (0,4,8),false,(179483/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 118, 85],⟨areaIndex (0,5,7),true,(307627/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 119, 86],⟨areaIndex (0,5,8),false,(29943/62500)⟩⟩, .regular ⟨.polynomial 33,[23, 113, 105],⟨areaIndex (1,2,4),true,(157611/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(157611/500000)⟩, ⟨areaIndex (0,5,8),false,(29943/62500)⟩, ⟨areaIndex (0,5,7),true,(307627/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(179483/500000)⟩, ⟨areaIndex (0,3,5),true,(14131/40000)⟩, ⟨areaIndex (1,3,4),true,(352013/500000)⟩,
   ⟨areaIndex (1,4,9),true,(160391/500000)⟩, ⟨areaIndex (2,4,7),false,(8579/20000)⟩, ⟨areaIndex (2,3,7),true,(124089/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(77633/500000)⟩, ⟨areaIndex (1,5,7),false,(74917/100000)⟩, ⟨areaIndex (1,4,7),false,(571983/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[8, 107, 99],⟨areaIndex (2,3,4),true,(310089/1000000)⟩⟩, .regular ⟨.polynomial 5,[100, 97, 27],⟨areaIndex (3,4,5),true,(9291/31250)⟩⟩,
   .regular ⟨.polynomial 35,[129, 123, 16, 48, 15],⟨areaIndex (0,3,8),true,(4731/31250)⟩⟩, .regular ⟨.polynomial 36,[138, 120, 135, 55, 39],⟨areaIndex (1,2,5),true,(5399/31250)⟩⟩,
   .regular ⟨.polynomial 6,[4, 36, 123, 9, 71],⟨areaIndex (1,2,3),true,(2789/25000)⟩⟩, .regular ⟨.polynomial 7,[135, 102, 132, 114, 35],⟨areaIndex (0,3,9),true,(185913/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[133, 102, 10, 105, 68],⟨areaIndex (0,3,7),true,(4443/25000)⟩⟩, .regular ⟨.polynomial 37,[2, 104, 12, 116, 37],⟨areaIndex (1,3,9),true,(6699/50000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 104, 118, 107, 70],⟨areaIndex (2,3,7),true,(24971/200000)⟩⟩, .regular ⟨.polynomial 11,[142, 7, 134, 14, 90],⟨areaIndex (1,4,5),true,(57077/500000)⟩⟩,
   .regular ⟨.polynomial 13,[50, 106, 12, 109, 39],⟨areaIndex (4,5,7),true,(14979/125000)⟩⟩, .regular ⟨.polynomial 38,[108, 26, 17, 8, 3, 57, 82],⟨areaIndex (0,8,9),true,(101461/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(101461/1000000)⟩, ⟨areaIndex (4,5,7),true,(14979/125000)⟩, ⟨areaIndex (1,4,5),true,(57077/500000)⟩,
   ⟨areaIndex (2,3,7),true,(24971/200000)⟩, ⟨areaIndex (1,3,9),true,(6699/50000)⟩, ⟨areaIndex (0,3,7),true,(4443/25000)⟩,
   ⟨areaIndex (0,3,9),true,(185913/1000000)⟩, ⟨areaIndex (1,2,3),true,(2789/25000)⟩, ⟨areaIndex (1,2,5),true,(5399/31250)⟩,
   ⟨areaIndex (0,3,8),true,(4731/31250)⟩, ⟨areaIndex (3,4,5),true,(9291/31250)⟩, ⟨areaIndex (2,3,4),true,(310089/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[5, 126, 106, 145, 133, 17, 23],⟨areaIndex (0,3,8),true,(3211/20000)⟩⟩, .regular ⟨.polynomial 39,[123, 103, 116, 112, 122, 2, 46],⟨areaIndex (2,4,7),true,(2029/20000)⟩⟩,
   .regular ⟨.polynomial 15,[148, 105, 19, 135, 147, 108, 95],⟨areaIndex (1,7,8),true,(4211/40000)⟩⟩, .regular ⟨.polynomial 17,[2, 31, 110],⟨areaIndex (0,3,5),true,(375177/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[62, 4, 105],⟨areaIndex (0,4,9),true,(59921/200000)⟩⟩, .regular ⟨.polynomial 20,[8, 3, 116],⟨areaIndex (2,3,4),true,(63861/200000)⟩⟩,
   .regular ⟨.polynomial 21,[117, 114, 7],⟨areaIndex (3,4,5),true,(38229/125000)⟩⟩, .regular ⟨.polynomial 41,[24],⟨areaIndex (0,1,4),false,(147987/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (3,5,9),false,(114861/200000)⟩⟩, .support 42 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [5, 0] ⟨areaIndex (0,5,9),true,(32911/200000)⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(86771/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[104, 122, 63, 16, 59, 3],⟨areaIndex (0,1,7),false,(33797/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(33797/125000)⟩, ⟨areaIndex (2,3,5),false,(86771/125000)⟩, ⟨areaIndex (0,5,9),true,(32911/200000)⟩,
   ⟨areaIndex (3,5,9),false,(114861/200000)⟩, ⟨areaIndex (0,1,4),false,(147987/500000)⟩, ⟨areaIndex (3,4,5),true,(38229/125000)⟩,
   ⟨areaIndex (2,3,4),true,(63861/200000)⟩, ⟨areaIndex (0,4,9),true,(59921/200000)⟩, ⟨areaIndex (0,3,5),true,(375177/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4211/40000)⟩, ⟨areaIndex (2,4,7),true,(2029/20000)⟩, ⟨areaIndex (0,3,8),true,(3211/20000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[105, 123, 64, 17, 159, 19, 24],⟨areaIndex (1,2,7),true,(36473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[38, 116, 146, 71, 160, 25, 0],⟨areaIndex (1,2,8),true,(141127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[39, 117, 147, 72, 157, 32, 35],⟨areaIndex (1,8,9),true,(28777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[40, 118, 148, 73, 21, 124, 120],⟨areaIndex (3,8,9),true,(140597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,5, true⟩,[41, 119, 149, 74, 106, 81],⟨areaIndex (4,5,8),false,(5994/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[41, 117, 150, 45, 161, 39],⟨areaIndex (1,5,8),false,(131663/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[42, 118, 151, 46, 160, 140, 21],⟨areaIndex (2,3,8),true,(184291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[42, 122, 16, 145, 163, 156, 33],⟨areaIndex (0,5,8),true,(15987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 127, 136, 1, 167, 166, 164],⟨areaIndex (0,1,8),true,(100791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[95, 22, 129, 132, 27, 16, 11],⟨areaIndex (0,7,9),true,(96071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[96, 23, 130, 133, 29, 34, 30],⟨areaIndex (1,2,7),true,(156507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[97, 24, 131, 134, 106, 25],⟨areaIndex (1,4,7),false,(57141/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(57141/100000)⟩, ⟨areaIndex (1,2,7),true,(156507/1000000)⟩, ⟨areaIndex (0,7,9),true,(96071/500000)⟩,
   ⟨areaIndex (0,1,8),true,(100791/1000000)⟩, ⟨areaIndex (0,5,8),true,(15987/125000)⟩, ⟨areaIndex (2,3,8),true,(184291/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(131663/250000)⟩, ⟨areaIndex (4,5,8),false,(5994/15625)⟩, ⟨areaIndex (3,8,9),true,(140597/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(28777/200000)⟩, ⟨areaIndex (1,2,8),true,(141127/1000000)⟩, ⟨areaIndex (1,2,7),true,(36473/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[98, 25, 132, 135, 28, 42, 148],⟨areaIndex (1,7,9),true,(89497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[99, 26, 133, 136, 19, 147],⟨areaIndex (2,3,7),true,(126419/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 132],⟨areaIndex (1,3,4),true,(5641/8000)⟩⟩, .regular ⟨.polynomial 30,[26, 7, 134],⟨areaIndex (0,3,5),true,(190723/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 161, 128],⟨areaIndex (0,5,7),true,(39237/125000)⟩⟩, .regular ⟨.polynomial 33,[15, 155, 147],⟨areaIndex (1,2,4),true,(327127/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[156, 15, 131],⟨areaIndex (1,4,9),true,(65977/200000)⟩⟩, .regular ⟨.polynomial 34,[5, 29, 142],⟨areaIndex (2,3,4),true,(320869/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[80, 121, 177, 38, 171],⟨areaIndex (0,1,9),false,(179879/500000)⟩⟩, .regular ⟨.polynomial 45,[12, 39, 176, 32, 81],⟨areaIndex (0,8,9),true,(110031/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[178, 12, 177, 5, 22],⟨areaIndex (0,5,9),true,(174059/1000000)⟩⟩, .regular ⟨.polynomial 36,[182, 164, 179, 42, 83],⟨areaIndex (1,2,5),true,(87961/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(87961/500000)⟩, ⟨areaIndex (0,5,9),true,(174059/1000000)⟩, ⟨areaIndex (0,8,9),true,(110031/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(179879/500000)⟩, ⟨areaIndex (2,3,4),true,(320869/1000000)⟩, ⟨areaIndex (1,4,9),true,(65977/200000)⟩,
   ⟨areaIndex (1,2,4),true,(327127/1000000)⟩, ⟨areaIndex (0,5,7),true,(39237/125000)⟩, ⟨areaIndex (0,3,5),true,(190723/500000)⟩,
   ⟨areaIndex (1,3,4),true,(5641/8000)⟩, ⟨areaIndex (2,3,7),true,(126419/1000000)⟩, ⟨areaIndex (1,7,9),true,(89497/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[6, 40, 167, 9, 115],⟨areaIndex (1,2,3),true,(24467/200000)⟩⟩, .regular ⟨.polynomial 8,[176, 145, 9, 148, 111],⟨areaIndex (0,3,7),true,(182501/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 147, 11, 159, 80],⟨areaIndex (1,3,9),true,(138291/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 147, 161, 150, 113],⟨areaIndex (2,3,7),true,(31671/250000)⟩⟩,
   .regular ⟨.polynomial 11,[185, 33, 177, 13, 133],⟨areaIndex (1,4,5),true,(23067/200000)⟩⟩, .regular ⟨.polynomial 13,[93, 149, 12, 152, 82],⟨areaIndex (4,5,7),true,(60543/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 168, 148, 187, 175, 15, 18],⟨areaIndex (0,3,8),true,(40417/250000)⟩⟩, .regular ⟨.polynomial 39,[165, 145, 158, 154, 164, 1, 34],⟨areaIndex (2,4,7),true,(25899/250000)⟩⟩,
   .regular ⟨.polynomial 15,[190, 147, 17, 177, 189, 150, 137],⟨areaIndex (1,7,8),true,(21079/200000)⟩⟩, .regular ⟨.polynomial 40,[103, 11, 146],⟨areaIndex (0,4,9),true,(12327/40000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 2, 157],⟨areaIndex (2,3,4),true,(4041/12500)⟩⟩, .regular ⟨.polynomial 21,[158, 155, 5],⟨areaIndex (3,4,5),true,(153543/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(153543/500000)⟩, ⟨areaIndex (2,3,4),true,(4041/12500)⟩, ⟨areaIndex (0,4,9),true,(12327/40000)⟩,
   ⟨areaIndex (1,7,8),true,(21079/200000)⟩, ⟨areaIndex (2,4,7),true,(25899/250000)⟩, ⟨areaIndex (0,3,8),true,(40417/250000)⟩,
   ⟨areaIndex (4,5,7),true,(60543/500000)⟩, ⟨areaIndex (1,4,5),true,(23067/200000)⟩, ⟨areaIndex (2,3,7),true,(31671/250000)⟩,
   ⟨areaIndex (1,3,9),true,(138291/1000000)⟩, ⟨areaIndex (0,3,7),true,(182501/1000000)⟩, ⟨areaIndex (1,2,3),true,(24467/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[21],⟨areaIndex (0,1,4),false,(2359/8000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (3,5,9),false,(573051/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(346457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[144, 162, 103, 13, 99, 2],⟨areaIndex (0,1,7),false,(270083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[77, 155, 185, 110, 199, 22, 29],⟨areaIndex (1,2,8),true,(145207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[78, 156, 186, 111, 196, 22, 28],⟨areaIndex (1,8,9),true,(2344/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[78, 154, 187, 34, 196, 176, 14],⟨areaIndex (2,3,8),true,(23201/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[31, 158, 10, 181, 199, 192, 26],⟨areaIndex (0,5,8),true,(128951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 163, 172, 1, 203, 202, 200],⟨areaIndex (0,1,8),true,(20161/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[131, 15, 165, 168, 63, 11, 22],⟨areaIndex (0,7,9),true,(199437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[132, 16, 166, 169, 21, 28, 22],⟨areaIndex (1,2,7),true,(166181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[133, 17, 167, 170, 142, 18],⟨areaIndex (1,4,7),false,(571209/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(571209/1000000)⟩, ⟨areaIndex (1,2,7),true,(166181/1000000)⟩, ⟨areaIndex (0,7,9),true,(199437/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(20161/200000)⟩, ⟨areaIndex (0,5,8),true,(128951/1000000)⟩, ⟨areaIndex (2,3,8),true,(23201/125000)⟩,
   ⟨areaIndex (1,8,9),true,(2344/15625)⟩, ⟨areaIndex (1,2,8),true,(145207/1000000)⟩, ⟨areaIndex (0,1,7),false,(270083/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(346457/500000)⟩, ⟨areaIndex (3,5,9),false,(573051/1000000)⟩, ⟨areaIndex (0,1,4),false,(2359/8000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[134, 18, 168, 171, 21, 29, 184],⟨areaIndex (1,7,9),true,(183387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[135, 19, 169, 172, 14, 183],⟨areaIndex (2,3,7),true,(127093/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[17, 168],⟨areaIndex (1,3,4),true,(141049/200000)⟩⟩, .regular ⟨.polynomial 30,[20, 7, 170],⟨areaIndex (0,3,5),true,(383619/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 197, 164],⟨areaIndex (0,5,7),true,(314951/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 191, 183],⟨areaIndex (1,2,4),true,(331207/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[192, 12, 167],⟨areaIndex (1,4,9),true,(21001/62500)⟩⟩, .regular ⟨.polynomial 34,[5, 23, 178],⟨areaIndex (2,3,4),true,(323689/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 74, 211, 25, 116],⟨areaIndex (0,8,9),true,(110379/1000000)⟩⟩, .regular ⟨.polynomial 46,[213, 11, 212, 4, 17],⟨areaIndex (0,5,9),true,(177123/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[217, 199, 214, 33, 118],⟨areaIndex (1,2,5),true,(179197/1000000)⟩⟩, .regular ⟨.polynomial 6,[5, 32, 202, 8, 150],⟨areaIndex (1,2,3),true,(24911/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(24911/200000)⟩, ⟨areaIndex (1,2,5),true,(179197/1000000)⟩, ⟨areaIndex (0,5,9),true,(177123/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(110379/1000000)⟩, ⟨areaIndex (2,3,4),true,(323689/1000000)⟩, ⟨areaIndex (1,4,9),true,(21001/62500)⟩,
   ⟨areaIndex (1,2,4),true,(331207/1000000)⟩, ⟨areaIndex (0,5,7),true,(314951/1000000)⟩, ⟨areaIndex (0,3,5),true,(383619/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(141049/200000)⟩, ⟨areaIndex (2,3,7),true,(127093/1000000)⟩, ⟨areaIndex (1,7,9),true,(183387/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[211, 180, 8, 183, 146],⟨areaIndex (0,3,7),true,(18287/100000)⟩⟩, .regular ⟨.polynomial 37,[1, 182, 10, 194, 115],⟨areaIndex (1,3,9),true,(27833/200000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 182, 203, 185, 148],⟨areaIndex (1,3,7),true,(7959/40000)⟩⟩, .regular ⟨.polynomial 10,[7, 183, 197, 186, 149],⟨areaIndex (2,3,7),true,(63581/500000)⟩⟩,
   .regular ⟨.polynomial 11,[221, 28, 213, 13, 169],⟨areaIndex (1,4,5),true,(7219/62500)⟩⟩, .regular ⟨.polynomial 13,[129, 185, 12, 188, 118],⟨areaIndex (4,5,7),true,(60649/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 204, 184, 223, 211, 15, 18],⟨areaIndex (0,3,8),true,(40451/250000)⟩⟩, .regular ⟨.polynomial 39,[201, 181, 194, 190, 200, 1, 29],⟨areaIndex (2,4,7),true,(51929/500000)⟩⟩,
   .regular ⟨.polynomial 15,[226, 183, 17, 213, 225, 186, 173],⟨areaIndex (1,7,8),true,(1647/15625)⟩⟩, .regular ⟨.polynomial 40,[139, 12, 182],⟨areaIndex (0,4,9),true,(308523/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 2, 193],⟨areaIndex (2,3,4),true,(16201/50000)⟩⟩, .regular ⟨.polynomial 21,[194, 191, 5],⟨areaIndex (3,4,5),true,(153649/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(153649/500000)⟩, ⟨areaIndex (2,3,4),true,(16201/50000)⟩, ⟨areaIndex (0,4,9),true,(308523/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1647/15625)⟩, ⟨areaIndex (2,4,7),true,(51929/500000)⟩, ⟨areaIndex (0,3,8),true,(40451/250000)⟩,
   ⟨areaIndex (4,5,7),true,(60649/500000)⟩, ⟨areaIndex (1,4,5),true,(7219/62500)⟩, ⟨areaIndex (2,3,7),true,(63581/500000)⟩,
   ⟨areaIndex (1,3,7),true,(7959/40000)⟩, ⟨areaIndex (1,3,9),true,(27833/200000)⟩, ⟨areaIndex (0,3,7),true,(18287/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[21],⟨areaIndex (0,1,4),false,(58951/200000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (3,5,9),false,(572839/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(346351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[180, 198, 139, 14, 135, 2],⟨areaIndex (0,1,7),false,(67513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[113, 191, 221, 146, 235, 22, 29],⟨areaIndex (1,2,8),true,(14777/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[114, 192, 222, 147, 235, 26, 14],⟨areaIndex (1,3,8),true,(254941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[115, 193, 223, 148, 233, 23, 29],⟨areaIndex (1,8,9),true,(15191/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[115, 191, 224, 35, 233, 213, 15],⟨areaIndex (2,3,8),true,(185953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[175, 202, 218, 2, 175],⟨areaIndex (3,4,8),false,(136591/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[33, 196, 12, 219, 237, 230, 28],⟨areaIndex (0,5,8),true,(8071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 201, 210, 2, 241, 240, 238],⟨areaIndex (0,1,8),true,(12601/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[169, 17, 203, 206, 101, 13, 25],⟨areaIndex (0,7,9),true,(100683/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(100683/500000)⟩, ⟨areaIndex (0,1,8),true,(12601/125000)⟩, ⟨areaIndex (0,5,8),true,(8071/62500)⟩,
   ⟨areaIndex (3,4,8),false,(136591/250000)⟩, ⟨areaIndex (2,3,8),true,(185953/1000000)⟩, ⟨areaIndex (1,8,9),true,(15191/100000)⟩,
   ⟨areaIndex (1,3,8),true,(254941/1000000)⟩, ⟨areaIndex (1,2,8),true,(14777/100000)⟩, ⟨areaIndex (0,1,7),false,(67513/250000)⟩,
   ⟨areaIndex (2,3,5),false,(346351/500000)⟩, ⟨areaIndex (3,5,9),false,(572839/1000000)⟩, ⟨areaIndex (0,1,4),false,(58951/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[170, 18, 204, 207, 24, 30, 25],⟨areaIndex (1,2,7),true,(2639/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[171, 19, 205, 208, 180, 20],⟨areaIndex (1,4,7),false,(571181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[172, 20, 206, 209, 24, 31, 222],⟨areaIndex (1,7,9),true,(37001/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[173, 21, 207, 210, 16, 221],⟨areaIndex (2,3,7),true,(127219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[7, 203, 206, 211, 246, 245, 5],⟨areaIndex (0,1,7),true,(11021/100000)⟩⟩, .regular ⟨.polynomial 1,[20, 207],⟨areaIndex (1,3,4),true,(352629/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 8, 209],⟨areaIndex (0,3,5),true,(19197/50000)⟩⟩, .regular ⟨.polynomial 32,[9, 236, 203],⟨areaIndex (0,5,7),true,(4924/15625)⟩⟩,
   .regular ⟨.polynomial 33,[15, 230, 222],⟨areaIndex (1,2,4),true,(33377/100000)⟩⟩, .regular ⟨.polynomial 43,[231, 14, 206],⟨areaIndex (1,4,9),true,(33791/100000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 26, 217],⟨areaIndex (2,3,4),true,(324077/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 113, 250, 28, 155],⟨areaIndex (0,8,9),true,(55211/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(55211/500000)⟩, ⟨areaIndex (2,3,4),true,(324077/1000000)⟩, ⟨areaIndex (1,4,9),true,(33791/100000)⟩,
   ⟨areaIndex (1,2,4),true,(33377/100000)⟩, ⟨areaIndex (0,5,7),true,(4924/15625)⟩, ⟨areaIndex (0,3,5),true,(19197/50000)⟩,
   ⟨areaIndex (1,3,4),true,(352629/500000)⟩, ⟨areaIndex (0,1,7),true,(11021/100000)⟩, ⟨areaIndex (2,3,7),true,(127219/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(37001/200000)⟩, ⟨areaIndex (1,4,7),false,(571181/1000000)⟩, ⟨areaIndex (1,2,7),true,(2639/15625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[252, 12, 251, 4, 20],⟨areaIndex (0,5,9),true,(177871/1000000)⟩⟩, .regular ⟨.polynomial 36,[256, 238, 253, 37, 157],⟨areaIndex (1,2,5),true,(5621/31250)⟩⟩,
   .regular ⟨.polynomial 6,[5, 36, 241, 8, 189],⟨areaIndex (1,2,3),true,(125279/1000000)⟩⟩, .regular ⟨.polynomial 8,[250, 219, 8, 222, 185],⟨areaIndex (0,3,7),true,(45731/250000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 221, 10, 233, 154],⟨areaIndex (1,3,9),true,(139447/1000000)⟩⟩, .regular ⟨.polynomial 9,[11, 221, 242, 224, 187],⟨areaIndex (1,3,7),true,(198977/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 222, 236, 225, 188],⟨areaIndex (2,3,7),true,(31807/250000)⟩⟩, .regular ⟨.polynomial 11,[260, 31, 252, 13, 208],⟨areaIndex (1,4,5),true,(28883/250000)⟩⟩,
   .regular ⟨.polynomial 13,[168, 224, 12, 227, 157],⟨areaIndex (4,5,7),true,(24267/200000)⟩⟩, .regular ⟨.polynomial 14,[5, 243, 223, 262, 250, 15, 19],⟨areaIndex (0,3,8),true,(161823/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[240, 220, 233, 229, 239, 1, 32],⟨areaIndex (2,4,7),true,(51951/500000)⟩⟩, .regular ⟨.polynomial 15,[265, 222, 17, 252, 264, 225, 212],⟨areaIndex (1,7,8),true,(10541/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(10541/100000)⟩, ⟨areaIndex (2,4,7),true,(51951/500000)⟩, ⟨areaIndex (0,3,8),true,(161823/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(24267/200000)⟩, ⟨areaIndex (1,4,5),true,(28883/250000)⟩, ⟨areaIndex (2,3,7),true,(31807/250000)⟩,
   ⟨areaIndex (1,3,7),true,(198977/1000000)⟩, ⟨areaIndex (1,3,9),true,(139447/1000000)⟩, ⟨areaIndex (0,3,7),true,(45731/250000)⟩,
   ⟨areaIndex (1,2,3),true,(125279/1000000)⟩, ⟨areaIndex (1,2,5),true,(5621/31250)⟩, ⟨areaIndex (0,5,9),true,(177871/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[178, 12, 221],⟨areaIndex (0,4,9),true,(154283/500000)⟩⟩, .regular ⟨.polynomial 47,[247, 1, 224],⟨areaIndex (1,4,7),true,(29141/100000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 3, 233],⟨areaIndex (2,3,4),true,(32413/100000)⟩⟩, .regular ⟨.polynomial 21,[234, 231, 6],⟨areaIndex (3,4,5),true,(61467/200000)⟩⟩,
   .regular ⟨.polynomial 41,[22],⟨areaIndex (0,1,4),false,(147371/500000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (3,5,9),false,(286401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[219, 237, 178, 14, 174, 1],⟨areaIndex (0,1,7),false,(270049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[220, 237, 185, 9, 175, 2],⟨areaIndex (0,1,8),false,(203277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[153, 231, 261, 186, 275, 23, 31],⟨areaIndex (1,2,8),true,(148731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[154, 232, 262, 187, 272, 23, 30],⟨areaIndex (1,8,9),true,(30509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[213, 241, 8, 16, 213],⟨areaIndex (1,3,7),false,(101979/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, true⟩,[214, 242, 9, 17, 212, 210],⟨areaIndex (1,7,9),false,(29571/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(29571/40000)⟩, ⟨areaIndex (1,3,7),false,(101979/200000)⟩, ⟨areaIndex (1,8,9),true,(30509/200000)⟩,
   ⟨areaIndex (1,2,8),true,(148731/1000000)⟩, ⟨areaIndex (0,1,8),false,(203277/1000000)⟩, ⟨areaIndex (0,1,7),false,(270049/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(286401/500000)⟩, ⟨areaIndex (0,1,4),false,(147371/500000)⟩, ⟨areaIndex (3,4,5),true,(61467/200000)⟩,
   ⟨areaIndex (2,3,4),true,(32413/100000)⟩, ⟨areaIndex (1,4,7),true,(29141/100000)⟩, ⟨areaIndex (0,4,9),true,(154283/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[215, 243, 10, 18, 219, 174],⟨areaIndex (2,3,7),false,(241627/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[35, 236, 13, 259, 277, 270, 29],⟨areaIndex (0,5,8),true,(8073/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[208, 17, 242, 245, 140, 13, 25],⟨areaIndex (0,7,9),true,(20183/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[209, 18, 243, 246, 24, 30, 25],⟨areaIndex (1,2,7),true,(169923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[210, 19, 244, 247, 219, 20],⟨areaIndex (1,4,7),false,(71397/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[211, 20, 245, 248, 24, 31, 261],⟨areaIndex (1,7,9),true,(23189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[212, 21, 246, 249, 15, 260],⟨areaIndex (2,3,7),true,(127237/1000000)⟩⟩, .regular ⟨.polynomial 1,[19, 245],⟨areaIndex (1,3,4),true,(35263/50000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 6, 247],⟨areaIndex (0,3,5),true,(383991/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 274, 241],⟨areaIndex (0,5,7),true,(9849/31250)⟩⟩,
   .regular ⟨.polynomial 33,[13, 268, 260],⟨areaIndex (1,2,4),true,(334731/1000000)⟩⟩, .regular ⟨.polynomial 43,[269, 13, 244],⟨areaIndex (1,4,9),true,(67709/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(67709/200000)⟩, ⟨areaIndex (1,2,4),true,(334731/1000000)⟩, ⟨areaIndex (0,5,7),true,(9849/31250)⟩,
   ⟨areaIndex (0,3,5),true,(383991/1000000)⟩, ⟨areaIndex (1,3,4),true,(35263/50000)⟩, ⟨areaIndex (2,3,7),true,(127237/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(23189/125000)⟩, ⟨areaIndex (1,4,7),false,(71397/125000)⟩, ⟨areaIndex (1,2,7),true,(169923/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(20183/100000)⟩, ⟨areaIndex (0,5,8),true,(8073/62500)⟩, ⟨areaIndex (2,3,7),false,(241627/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[5, 25, 255],⟨areaIndex (2,3,4),true,(324139/1000000)⟩⟩, .regular ⟨.polynomial 45,[50, 151, 288, 27, 193],⟨areaIndex (0,8,9),true,(27607/250000)⟩⟩,
   .regular ⟨.polynomial 46,[290, 11, 289, 4, 19],⟨areaIndex (0,5,9),true,(44511/250000)⟩⟩, .regular ⟨.polynomial 36,[294, 276, 291, 36, 195],⟨areaIndex (1,2,5),true,(45023/250000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 35, 279, 8, 227],⟨areaIndex (1,2,3),true,(62767/500000)⟩⟩, .regular ⟨.polynomial 8,[288, 257, 8, 260, 223],⟨areaIndex (0,3,7),true,(182933/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 259, 10, 271, 192],⟨areaIndex (1,3,9),true,(69773/500000)⟩⟩, .regular ⟨.polynomial 9,[11, 259, 280, 262, 225],⟨areaIndex (1,3,7),true,(99489/500000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 260, 274, 263, 226],⟨areaIndex (2,3,7),true,(127239/1000000)⟩⟩, .regular ⟨.polynomial 11,[298, 29, 290, 13, 246],⟨areaIndex (1,4,5),true,(115537/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[206, 262, 12, 265, 195],⟨areaIndex (4,5,7),true,(121341/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 281, 261, 300, 288, 15, 18],⟨areaIndex (0,3,8),true,(80913/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(80913/500000)⟩, ⟨areaIndex (4,5,7),true,(121341/1000000)⟩, ⟨areaIndex (1,4,5),true,(115537/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(127239/1000000)⟩, ⟨areaIndex (1,3,7),true,(99489/500000)⟩, ⟨areaIndex (1,3,9),true,(69773/500000)⟩,
   ⟨areaIndex (0,3,7),true,(182933/1000000)⟩, ⟨areaIndex (1,2,3),true,(62767/500000)⟩, ⟨areaIndex (1,2,5),true,(45023/250000)⟩,
   ⟨areaIndex (0,5,9),true,(44511/250000)⟩, ⟨areaIndex (0,8,9),true,(27607/250000)⟩, ⟨areaIndex (2,3,4),true,(324139/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[278, 258, 271, 267, 277, 1, 30],⟨areaIndex (2,4,7),true,(10391/100000)⟩⟩, .regular ⟨.polynomial 40,[215, 11, 258],⟨areaIndex (0,4,9),true,(77143/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 1, 269],⟨areaIndex (2,3,4),true,(324149/1000000)⟩⟩, .regular ⟨.polynomial 21,[270, 267, 4],⟨areaIndex (3,4,5),true,(307341/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[20],⟨areaIndex (0,1,4),false,(14737/50000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (3,5,9),false,(143199/250000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(692659/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(675851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[257, 275, 216, 14, 212, 3],⟨areaIndex (0,1,7),false,(8439/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[190, 268, 298, 223, 312, 22, 29],⟨areaIndex (1,2,8),true,(149093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[191, 269, 299, 224, 312, 26, 14],⟨areaIndex (1,3,8),true,(7967/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[192, 270, 300, 225, 310, 23, 29],⟨areaIndex (1,8,9),true,(152751/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(152751/1000000)⟩, ⟨areaIndex (1,3,8),true,(7967/31250)⟩, ⟨areaIndex (1,2,8),true,(149093/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(8439/31250)⟩, ⟨areaIndex (2,4,5),false,(675851/1000000)⟩, ⟨areaIndex (2,3,5),false,(692659/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(143199/250000)⟩, ⟨areaIndex (0,1,4),false,(14737/50000)⟩, ⟨areaIndex (3,4,5),true,(307341/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(324149/1000000)⟩, ⟨areaIndex (0,4,9),true,(77143/250000)⟩, ⟨areaIndex (2,4,7),true,(10391/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[192, 268, 301, 34, 310, 290, 15],⟨areaIndex (2,3,8),true,(23251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[252, 279, 295, 2, 252],⟨areaIndex (3,4,8),false,(546361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[253, 280, 296, 3, 249, 279],⟨areaIndex (4,8,9),false,(129337/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[34, 274, 51, 297, 315, 308, 29],⟨areaIndex (0,5,8),true,(129173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[214, 283, 15, 19, 269, 268],⟨areaIndex (0,2,7),false,(366523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[215, 284, 16, 20, 313, 264, 262],⟨areaIndex (0,7,9),false,(185303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[216, 285, 17, 21, 261, 260],⟨areaIndex (1,2,7),false,(664003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[12, 282, 291, 6, 251, 13],⟨areaIndex (3,8,9),false,(478537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[250, 21, 284, 287, 182, 18, 29],⟨areaIndex (0,7,9),true,(12621/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[251, 22, 285, 288, 28, 34, 29],⟨areaIndex (1,2,7),true,(42573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[252, 23, 286, 289, 261, 24],⟨areaIndex (1,4,7),false,(22847/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[253, 24, 287, 290, 28, 35, 303],⟨areaIndex (1,7,9),true,(92843/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(92843/500000)⟩, ⟨areaIndex (1,4,7),false,(22847/40000)⟩, ⟨areaIndex (1,2,7),true,(42573/250000)⟩,
   ⟨areaIndex (0,7,9),true,(12621/62500)⟩, ⟨areaIndex (3,8,9),false,(478537/1000000)⟩, ⟨areaIndex (1,2,7),false,(664003/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(185303/250000)⟩, ⟨areaIndex (0,2,7),false,(366523/500000)⟩, ⟨areaIndex (0,5,8),true,(129173/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(129337/250000)⟩, ⟨areaIndex (3,4,8),false,(546361/1000000)⟩, ⟨areaIndex (2,3,8),true,(23251/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[254, 25, 288, 291, 21, 302],⟨areaIndex (2,3,7),true,(127241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[255, 26, 289, 292, 18, 17],⟨areaIndex (2,5,7),false,(71533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[12, 285, 288, 293, 6, 11],⟨areaIndex (7,8,9),false,(422681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[256, 285, 288, 294, 14, 301, 296],⟨areaIndex (2,7,8),true,(105463/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 12, 291],⟨areaIndex (0,3,5),true,(383999/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 318, 285],⟨areaIndex (0,5,7),true,(315173/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 312, 304],⟨areaIndex (1,2,4),true,(335093/1000000)⟩⟩, .regular ⟨.polynomial 43,[313, 19, 288],⟨areaIndex (1,4,9),true,(338751/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[304, 4, 288],⟨areaIndex (2,5,7),true,(291463/1000000)⟩⟩, .regular ⟨.polynomial 49,[336, 4, 333, 331, 237],⟨areaIndex (0,2,5),true,(38483/200000)⟩⟩,
   .regular ⟨.polynomial 45,[95, 196, 333, 34, 238],⟨areaIndex (0,8,9),true,(110429/1000000)⟩⟩, .regular ⟨.polynomial 46,[335, 14, 334, 5, 26],⟨areaIndex (0,5,9),true,(178083/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(178083/1000000)⟩, ⟨areaIndex (0,8,9),true,(110429/1000000)⟩, ⟨areaIndex (0,2,5),true,(38483/200000)⟩,
   ⟨areaIndex (2,5,7),true,(291463/1000000)⟩, ⟨areaIndex (1,4,9),true,(338751/1000000)⟩, ⟨areaIndex (1,2,4),true,(335093/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(315173/1000000)⟩, ⟨areaIndex (0,3,5),true,(383999/1000000)⟩, ⟨areaIndex (2,7,8),true,(105463/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(422681/1000000)⟩, ⟨areaIndex (2,5,7),false,(71533/125000)⟩, ⟨areaIndex (2,3,7),true,(127241/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[339, 321, 336, 43, 240],⟨areaIndex (1,2,5),true,(180169/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 42, 324, 53, 272],⟨areaIndex (1,2,3),true,(31407/250000)⟩⟩,
   .regular ⟨.polynomial 8,[333, 302, 9, 305, 268],⟨areaIndex (0,3,7),true,(91467/500000)⟩⟩, .regular ⟨.polynomial 37,[1, 304, 55, 316, 237],⟨areaIndex (1,3,9),true,(139583/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[318, 305, 317, 36, 238],⟨areaIndex (3,5,9),true,(204357/1000000)⟩⟩, .regular ⟨.polynomial 11,[342, 37, 334, 57, 290],⟨areaIndex (1,4,5),true,(57769/500000)⟩⟩,
   .regular ⟨.polynomial 13,[250, 306, 12, 309, 239],⟨areaIndex (4,5,7),true,(60671/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 325, 305, 344, 332, 59, 20],⟨areaIndex (0,3,8),true,(161827/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[40, 105, 337, 33, 15, 326, 293],⟨areaIndex (1,5,8),true,(106503/1000000)⟩⟩, .regular ⟨.polynomial 52,[290, 38, 310, 11, 207, 321, 340],⟨areaIndex (2,5,9),false,(363171/500000)⟩⟩,
   .regular ⟨.polynomial 39,[324, 304, 317, 313, 323, 3, 40],⟨areaIndex (2,4,7),true,(103911/1000000)⟩⟩, .regular ⟨.polynomial 53,[312, 17, 45, 311, 209, 4, 296],⟨areaIndex (5,7,9),true,(20497/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(20497/125000)⟩, ⟨areaIndex (2,4,7),true,(103911/1000000)⟩, ⟨areaIndex (2,5,9),false,(363171/500000)⟩,
   ⟨areaIndex (1,5,8),true,(106503/1000000)⟩, ⟨areaIndex (0,3,8),true,(161827/1000000)⟩, ⟨areaIndex (4,5,7),true,(60671/500000)⟩,
   ⟨areaIndex (1,4,5),true,(57769/500000)⟩, ⟨areaIndex (3,5,9),true,(204357/1000000)⟩, ⟨areaIndex (1,3,9),true,(139583/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(91467/500000)⟩, ⟨areaIndex (1,2,3),true,(31407/250000)⟩, ⟨areaIndex (1,2,5),true,(180169/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 17,[4, 32, 311],⟨areaIndex (0,3,5),true,(48/125)⟩⟩, .regular ⟨.polynomial 40,[263, 14, 306],⟨areaIndex (0,4,9),true,(308573/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 86, 306],⟨areaIndex (1,5,7),true,(304913/1000000)⟩⟩, .regular ⟨.polynomial 20,[26, 4, 318],⟨areaIndex (2,3,4),true,(40519/125000)⟩⟩,
   .regular ⟨.polynomial 21,[319, 316, 9],⟨areaIndex (3,4,5),true,(153671/500000)⟩⟩, .regular ⟨.polynomial 21,[283, 317, 10],⟨areaIndex (3,4,7),false,(33369/100000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (3,5,9),false,(114559/200000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(346329/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(84481/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[306, 324, 265, 18, 8, 287],⟨areaIndex (3,5,7),false,(64487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[239, 317, 347, 272, 361, 27, 36],⟨areaIndex (1,2,8),true,(74613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[240, 318, 348, 273, 360, 36],⟨areaIndex (1,4,8),false,(358193/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(358193/1000000)⟩, ⟨areaIndex (1,2,8),true,(74613/500000)⟩, ⟨areaIndex (3,5,7),false,(64487/250000)⟩,
   ⟨areaIndex (2,4,5),false,(84481/125000)⟩, ⟨areaIndex (2,3,5),false,(346329/500000)⟩, ⟨areaIndex (3,5,9),false,(114559/200000)⟩,
   ⟨areaIndex (3,4,7),false,(33369/100000)⟩, ⟨areaIndex (3,4,5),true,(153671/500000)⟩, ⟨areaIndex (2,3,4),true,(40519/125000)⟩,
   ⟨areaIndex (1,5,7),true,(304913/1000000)⟩, ⟨areaIndex (0,4,9),true,(308573/1000000)⟩, ⟨areaIndex (0,3,5),true,(48/125)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[241, 319, 349, 274, 359, 28, 36],⟨areaIndex (1,8,9),true,(7641/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[241, 317, 350, 45, 359, 339, 36],⟨areaIndex (2,3,8),true,(18601/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,7, false⟩,[301, 328, 344, 51, 39, 329],⟨areaIndex (4,7,8),false,(339279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[40, 322, 99, 345, 363, 356, 33],⟨areaIndex (0,5,8),true,(64587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 327, 336, 2, 8],⟨areaIndex (2,3,8),false,(253329/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[9, 328, 337, 3, 9],⟨areaIndex (3,5,8),false,(25853/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[10, 329, 338, 4, 298, 11],⟨areaIndex (3,8,9),false,(59817/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[41, 323, 39, 339, 10, 20],⟨areaIndex (2,4,8),false,(219647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[298, 25, 332, 335, 366, 365, 34],⟨areaIndex (0,2,7),true,(11497/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[299, 26, 333, 336, 231, 19, 33],⟨areaIndex (0,7,9),true,(5049/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[300, 27, 334, 337, 32, 39, 33],⟨areaIndex (1,2,7),true,(170429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[301, 28, 335, 338, 31, 39, 351],⟨areaIndex (1,7,9),true,(37149/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(37149/200000)⟩, ⟨areaIndex (1,2,7),true,(170429/1000000)⟩, ⟨areaIndex (0,7,9),true,(5049/25000)⟩,
   ⟨areaIndex (0,2,7),true,(11497/50000)⟩, ⟨areaIndex (2,4,8),false,(219647/500000)⟩, ⟨areaIndex (3,8,9),false,(59817/125000)⟩,
   ⟨areaIndex (3,5,8),false,(25853/62500)⟩, ⟨areaIndex (2,3,8),false,(253329/500000)⟩, ⟨areaIndex (0,5,8),true,(64587/500000)⟩,
   ⟨areaIndex (4,7,8),false,(339279/1000000)⟩, ⟨areaIndex (2,3,8),true,(18601/100000)⟩, ⟨areaIndex (1,8,9),true,(7641/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[302, 29, 336, 339, 16, 15],⟨areaIndex (2,5,7),false,(572263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[303, 30, 337, 340, 18, 275],⟨areaIndex (5,7,9),false,(9857/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[60, 333, 336, 341, 8, 213],⟨areaIndex (5,7,8),false,(338127/1000000)⟩⟩, .support 55 ⟨areaIndex (2,4,5), areaIndex (2,5,9), areaIndex (4,5,9), (1156/625)⟩ [351, 29] ⟨areaIndex (4,5,9),true,(42359/250000)⟩,
   .regular ⟨.polynomial 30,[32, 12, 339],⟨areaIndex (0,3,5),true,(384001/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 366, 333],⟨areaIndex (0,5,7),true,(157587/500000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 360, 352],⟨areaIndex (1,2,4),true,(167613/500000)⟩⟩, .regular ⟨.polynomial 43,[361, 18, 336],⟨areaIndex (1,4,9),true,(16941/50000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 52, 336],⟨areaIndex (2,5,8),false,(1869/5000)⟩⟩, .regular ⟨.polynomial 48,[8, 353, 337],⟨areaIndex (2,7,8),false,(386263/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[385, 5, 382, 380, 286],⟨areaIndex (0,2,5),true,(6013/31250)⟩⟩, .regular ⟨.polynomial 56,[386, 39, 144, 381, 287],⟨areaIndex (0,2,8),true,(131249/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(131249/1000000)⟩, ⟨areaIndex (0,2,5),true,(6013/31250)⟩, ⟨areaIndex (2,7,8),false,(386263/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(1869/5000)⟩, ⟨areaIndex (1,4,9),true,(16941/50000)⟩, ⟨areaIndex (1,2,4),true,(167613/500000)⟩,
   ⟨areaIndex (0,5,7),true,(157587/500000)⟩, ⟨areaIndex (0,3,5),true,(384001/1000000)⟩, ⟨areaIndex (4,5,9),true,(42359/250000)⟩,
   ⟨areaIndex (5,7,8),false,(338127/1000000)⟩, ⟨areaIndex (5,7,9),false,(9857/20000)⟩, ⟨areaIndex (2,5,7),false,(572263/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 46,[384, 14, 383, 6, 75],⟨areaIndex (0,5,9),true,(44523/250000)⟩⟩, .regular ⟨.polynomial 36,[388, 370, 385, 47, 289],⟨areaIndex (1,2,5),true,(90099/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 46, 373, 102, 321],⟨areaIndex (1,2,3),true,(62831/500000)⟩⟩, .regular ⟨.polynomial 37,[0, 352, 103, 364, 285],⟨areaIndex (1,3,9),true,(34899/250000)⟩⟩,
   .regular ⟨.polynomial 52,[333, 32, 353, 5, 250, 364, 383],⟨areaIndex (2,5,9),false,(726341/1000000)⟩⟩, .regular ⟨.polynomial 57,[334, 24, 354, 5, 251, 363, 384],⟨areaIndex (2,8,9),false,(564871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[271, 349, 379, 304, 393, 11, 19],⟨areaIndex (1,2,8),true,(5971/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[272, 350, 380, 305, 390, 11, 19],⟨areaIndex (1,8,9),true,(152843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[322, 49, 356, 359, 254, 42, 7],⟨areaIndex (0,7,9),true,(100983/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[323, 50, 357, 360, 6, 14, 7],⟨areaIndex (1,2,7),true,(170479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[324, 51, 358, 361, 6, 14, 374],⟨areaIndex (1,7,9),true,(37153/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,9, true⟩,[325, 52, 359, 362, 324, 19],⟨areaIndex (4,7,9),false,(214853/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(214853/500000)⟩, ⟨areaIndex (1,7,9),true,(37153/200000)⟩, ⟨areaIndex (1,2,7),true,(170479/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(100983/500000)⟩, ⟨areaIndex (1,8,9),true,(152843/1000000)⟩, ⟨areaIndex (1,2,8),true,(5971/40000)⟩,
   ⟨areaIndex (2,8,9),false,(564871/1000000)⟩, ⟨areaIndex (2,5,9),false,(726341/1000000)⟩, ⟨areaIndex (1,3,9),true,(34899/250000)⟩,
   ⟨areaIndex (1,2,3),true,(62831/500000)⟩, ⟨areaIndex (1,2,5),true,(90099/500000)⟩, ⟨areaIndex (0,5,9),true,(44523/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[5, 378, 370],⟨areaIndex (1,2,4),true,(13411/40000)⟩⟩, .regular ⟨.polynomial 43,[379, 5, 354],⟨areaIndex (1,4,9),true,(338843/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[398, 5, 397, 20, 89],⟨areaIndex (0,5,9),true,(89047/500000)⟩⟩, .regular ⟨.polynomial 36,[402, 384, 399, 12, 303],⟨areaIndex (1,2,5),true,(11263/62500)⟩⟩,
   .regular ⟨.polynomial 6,[3, 12, 387, 116, 335],⟨areaIndex (1,2,3),true,(5027/40000)⟩⟩, .regular ⟨.polynomial 37,[0, 366, 117, 378, 299],⟨areaIndex (1,3,9),true,(139601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[354, 376, 316, 18, 9, 372, 360],⟨areaIndex (7,8,9),true,(5251/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[284, 362, 392, 317, 406, 6, 9],⟨areaIndex (1,2,8),true,(149293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[285, 363, 393, 318, 403, 6, 9],⟨areaIndex (1,8,9),true,(152851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[335, 62, 369, 372, 267, 55, 6],⟨areaIndex (0,7,9),true,(201967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[336, 63, 370, 373, 5, 9, 6],⟨areaIndex (1,2,7),true,(170497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[337, 64, 371, 374, 5, 9, 387],⟨areaIndex (1,7,9),true,(46443/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(46443/250000)⟩, ⟨areaIndex (1,2,7),true,(170497/1000000)⟩, ⟨areaIndex (0,7,9),true,(201967/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(152851/1000000)⟩, ⟨areaIndex (1,2,8),true,(149293/1000000)⟩, ⟨areaIndex (7,8,9),true,(5251/50000)⟩,
   ⟨areaIndex (1,3,9),true,(139601/1000000)⟩, ⟨areaIndex (1,2,3),true,(5027/40000)⟩, ⟨areaIndex (1,2,5),true,(11263/62500)⟩,
   ⟨areaIndex (0,5,9),true,(89047/500000)⟩, ⟨areaIndex (1,4,9),true,(338843/1000000)⟩, ⟨areaIndex (1,2,4),true,(13411/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 33,[4, 390, 382],⟨areaIndex (1,2,4),true,(335293/1000000)⟩⟩, .regular ⟨.polynomial 43,[391, 4, 366],⟨areaIndex (1,4,9),true,(338851/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[413, 395, 410, 9, 314],⟨areaIndex (1,2,5),true,(45053/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 9, 398, 127, 346],⟨areaIndex (1,2,3),true,(1571/12500)⟩⟩,
   .regular ⟨.polynomial 37,[0, 377, 128, 389, 310],⟨areaIndex (1,3,9),true,(139603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[294, 372, 402, 327, 416, 4, 6],⟨areaIndex (1,2,8),true,(1493/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[295, 373, 403, 328, 413, 4, 6],⟨areaIndex (1,8,9),true,(76427/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[345, 72, 379, 382, 3, 6, 4],⟨areaIndex (1,2,7),true,(21313/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[346, 73, 380, 383, 3, 6, 396],⟨areaIndex (1,7,9),true,(7431/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(7431/40000)⟩, ⟨areaIndex (1,2,7),true,(21313/125000)⟩, ⟨areaIndex (1,8,9),true,(76427/500000)⟩,
   ⟨areaIndex (1,2,8),true,(1493/10000)⟩, ⟨areaIndex (1,3,9),true,(139603/1000000)⟩, ⟨areaIndex (1,2,3),true,(1571/12500)⟩,
   ⟨areaIndex (1,2,5),true,(45053/250000)⟩, ⟨areaIndex (1,4,9),true,(338851/1000000)⟩, ⟨areaIndex (1,2,4),true,(335293/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(14737/50000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(328367672919/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(11021/100000)⟩,
   ⟨areaIndex (0,1,7),false,(8439/31250)⟩, ⟨areaIndex (0,1,8),true,(12601/125000)⟩, ⟨areaIndex (0,1,8),false,(203277/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(179879/500000)⟩, ⟨areaIndex (0,2,3),true,(7784698081/31250000000)⟩,
   ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,2,4),true,(84892495949/250000000000)⟩, ⟨areaIndex (0,2,4),false,(13172688639/15625000000)⟩,
   ⟨areaIndex (0,2,5),true,(6013/31250)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(11497/50000)⟩,
   ⟨areaIndex (0,2,7),false,(366523/500000)⟩, ⟨areaIndex (0,2,8),true,(131249/1000000)⟩, ⟨areaIndex (0,2,8),false,(550117/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(344397523383/500000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(384001/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(91467/500000)⟩, ⟨areaIndex (0,3,7),false,(464697/1000000)⟩, ⟨areaIndex (0,3,8),true,(161827/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(89719/200000)⟩, ⟨areaIndex (0,3,9),true,(185913/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(493025463153/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (0,4,7),false,(272483/500000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (0,4,8),false,(179483/500000)⟩,
   ⟨areaIndex (0,4,9),true,(308573/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(157587/500000)⟩,
   ⟨areaIndex (0,5,7),false,(10392/15625)⟩, ⟨areaIndex (0,5,8),true,(64587/500000)⟩, ⟨areaIndex (0,5,8),false,(29943/62500)⟩,
   ⟨areaIndex (0,5,9),true,(89047/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,9),true,(201967/1000000)⟩, ⟨areaIndex (0,7,9),false,(185303/250000)⟩,
   ⟨areaIndex (0,8,9),true,(110429/1000000)⟩, ⟨areaIndex (0,8,9),false,(566873/1000000)⟩, ⟨areaIndex (1,2,3),true,(1571/12500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(335293/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(45053/250000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(21313/125000)⟩,
   ⟨areaIndex (1,2,7),false,(664003/1000000)⟩, ⟨areaIndex (1,2,8),true,(1493/10000)⟩, ⟨areaIndex (1,2,8),false,(8208/15625)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(143918740121/250000000000)⟩, ⟨areaIndex (1,3,4),true,(35263/50000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(467282217441/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(99489/500000)⟩, ⟨areaIndex (1,3,7),false,(101979/200000)⟩, ⟨areaIndex (1,3,8),true,(7967/31250)⟩,
   ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,9),true,(139603/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(57769/500000)⟩, ⟨areaIndex (1,4,5),false,(560169/1000000)⟩, ⟨areaIndex (1,4,7),true,(29141/100000)⟩,
   ⟨areaIndex (1,4,7),false,(22847/40000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(358193/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(338851/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(304913/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(74917/100000)⟩, ⟨areaIndex (1,5,8),true,(106503/1000000)⟩, ⟨areaIndex (1,5,8),false,(131663/250000)⟩,
   ⟨areaIndex (1,5,9),true,(212442030567/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(97272667359/100000000000)⟩, ⟨areaIndex (1,7,8),true,(10541/100000)⟩,
   ⟨areaIndex (1,7,8),false,(58891/200000)⟩, ⟨areaIndex (1,7,9),true,(7431/40000)⟩, ⟨areaIndex (1,7,9),false,(29571/40000)⟩,
   ⟨areaIndex (1,8,9),true,(76427/500000)⟩, ⟨areaIndex (1,8,9),false,(595509/1000000)⟩, ⟨areaIndex (2,3,4),true,(40519/125000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),true,(425658751511/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(346329/500000)⟩,
   ⟨areaIndex (2,3,7),true,(127241/1000000)⟩, ⟨areaIndex (2,3,7),false,(241627/500000)⟩, ⟨areaIndex (2,3,8),true,(18601/100000)⟩,
   ⟨areaIndex (2,3,8),false,(253329/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(27722178003/62500000000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(84481/125000)⟩, ⟨areaIndex (2,4,7),true,(103911/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(8579/20000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(219647/500000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (2,5,7),true,(291463/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(572263/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(1869/5000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(726341/1000000)⟩, ⟨areaIndex (2,7,8),true,(105463/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(386263/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(265369302051/500000000000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(564871/1000000)⟩, ⟨areaIndex (3,4,5),true,(153671/500000)⟩,
   ⟨areaIndex (3,4,5),false,(548031753833/1000000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(33369/100000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(546361/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(64487/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(25853/62500)⟩, ⟨areaIndex (3,5,9),true,(204357/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(114559/200000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(18575646063/40000000000)⟩, ⟨areaIndex (3,8,9),true,(140597/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(59817/125000)⟩, ⟨areaIndex (4,5,7),true,(60671/500000)⟩, ⟨areaIndex (4,5,7),false,(22627/62500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(5994/15625)⟩, ⟨areaIndex (4,5,9),true,(42359/250000)⟩,
   ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(339279/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(214853/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),false,(129337/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(338127/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(20497/125000)⟩, ⟨areaIndex (5,7,9),false,(9857/20000)⟩, ⟨areaIndex (7,8,9),true,(5251/50000)⟩,
   ⟨areaIndex (7,8,9),false,(422681/1000000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmStage0
