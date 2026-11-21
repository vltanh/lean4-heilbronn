module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73251/250000)), ((21139/200000),(373087/1000000)), ((110247/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(560169/1000000)), ((62983/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((16401/40000),(907/1000)), ((517139/1000000),(907/1000)), ((39739/200000),(679131/1000000)), ((340523/1000000),(782173/1000000)), ((71/100),(1)), ((119863/1000000),(19537/31250))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(545374294931/1000000000000)⟩, ⟨areaIndex (2,7,9),false,(8224710253/15625000000)⟩, ⟨areaIndex (2,3,9),false,(110004757161/250000000000)⟩,
   ⟨areaIndex (2,3,4),false,(863122751/1000000000)⟩, ⟨areaIndex (1,5,9),false,(6002398893/6250000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(560169/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(7579203317/15625000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(493025463153/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(29292312393/50000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(13172688639/15625000000)⟩, ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,1,5),false,(328367672919/1000000000000)⟩,
   ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(426374263277/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(214477658913/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(471070025787/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(748553/5000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(15794511079/50000000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(2737247631/12500000000)⟩, ⟨areaIndex (0,2,4),true,(85686452457/250000000000)⟩, ⟨areaIndex (0,2,3),true,(31305053597/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (545374294931/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (8224710253/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (110004757161/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (863122751/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (6002398893/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[1, 13])] (7579203317/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (29292312393/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (426374263277/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (214477658913/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (471070025787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (748553/5000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (15794511079/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (2737247631/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (85686452457/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (31305053597/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 1 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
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

def terms23 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[(3,4,8),(3,4,9)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(4,8,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 8) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,5,7) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,9) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (4,5,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (5,7,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨0,1,5,7,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,4,5,7,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 4 0 3 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 7 2 3 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 8 1 2 3 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 8 9 0 2 5 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,4,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (4,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (0,2,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,4,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,4,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def terms52 : SignedPoly := [((1),[(3,4,9),(3,4,8)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 8) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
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
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (0,4,7) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,5,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,5,7) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (3,4,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 8 0 3 4 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,3,4,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hbox hs,
   clause63_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 61, 38],⟨areaIndex (0,3,7),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 52, 38],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 40, 37],⟨areaIndex (4,5,7),false,(23/64)⟩⟩, .regular ⟨.polynomial 3,[59, 55, 58, 57, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 40, 68, 51, 7],⟨areaIndex (0,3,9),true,(15573/100000)⟩⟩, .regular ⟨.polynomial 5,[69, 40, 68, 43, 5],⟨areaIndex (0,3,7),true,(1037/6250)⟩⟩,
   .regular ⟨.polynomial 6,[60, 41, 59, 44, 6],⟨areaIndex (1,3,7),true,(198673/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 42, 55, 45, 7],⟨areaIndex (2,3,7),true,(30071/250000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 47, 70, 62, 26],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 9,[80, 46, 73, 60, 18],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 45, 69, 48, 9],⟨areaIndex (4,5,7),true,(27207/250000)⟩⟩, .regular ⟨.polynomial 11,[49, 37, 46, 39, 8],⟨areaIndex (3,7,9),true,(96267/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(96267/1000000)⟩, ⟨areaIndex (4,5,7),true,(27207/250000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (2,3,7),true,(30071/250000)⟩, ⟨areaIndex (1,3,7),true,(198673/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(1037/6250)⟩, ⟨areaIndex (0,3,9),true,(15573/100000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(23/64)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (0,3,7),false,(476841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[84, 41, 66, 69, 83, 44, 30],⟨areaIndex (1,7,8),true,(6511/62500)⟩⟩, .regular ⟨.polynomial 13,[31, 7, 51],⟨areaIndex (0,4,7),false,(589921/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 71, 43],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩, .regular ⟨.polynomial 15,[24, 8, 53],⟨areaIndex (1,4,7),false,(75329/125000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 61, 54],⟨areaIndex (2,3,4),true,(76571/250000)⟩⟩, .regular ⟨.polynomial 17,[55, 52, 6],⟨areaIndex (3,4,5),true,(73707/250000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 6, 46],⟨areaIndex (3,4,9),true,(282267/1000000)⟩⟩, .regular ⟨.polynomial 19,[83],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[74],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[51],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(59787/100000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (3,5,9),false,(585309/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(585309/1000000)⟩, ⟨areaIndex (4,5,9),false,(59787/100000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,9),true,(282267/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(73707/250000)⟩, ⟨areaIndex (2,3,4),true,(76571/250000)⟩, ⟨areaIndex (1,4,7),false,(75329/125000)⟩,
   ⟨areaIndex (0,4,7),true,(36393/125000)⟩, ⟨areaIndex (0,4,7),false,(589921/1000000)⟩, ⟨areaIndex (1,7,8),true,(6511/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 23 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [19, 4] ⟨areaIndex (1,3,9),true,(27287/250000)⟩, .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [62, 3] ⟨areaIndex (4,8,9),true,(115053/1000000)⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,5),false,(176293/250000)⟩⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,4,5),false,(173429/250000)⟩⟩,
   .regular ⟨.polynomial 26,[74],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[47, 67, 14, 23, 9, 8],⟨areaIndex (0,1,7),false,(10899/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[48, 68, 15, 24, 48],⟨areaIndex (0,3,7),false,(464697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[49, 69, 16, 25, 104, 27, 87],⟨areaIndex (1,2,7),true,(132163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[50, 70, 17, 26, 94, 14],⟨areaIndex (4,5,7),true,(6957/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[19, 62, 90, 23, 97, 27],⟨areaIndex (0,3,8),true,(6949/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[20, 63, 91, 24, 107, 90, 2],⟨areaIndex (1,2,8),true,(64651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[21, 64, 92, 25, 107, 89, 28],⟨areaIndex (1,3,8),true,(49041/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(49041/200000)⟩, ⟨areaIndex (1,2,8),true,(64651/500000)⟩, ⟨areaIndex (0,3,8),true,(6949/50000)⟩,
   ⟨areaIndex (4,5,7),true,(6957/62500)⟩, ⟨areaIndex (1,2,7),true,(132163/1000000)⟩, ⟨areaIndex (0,3,7),false,(464697/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(10899/40000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(173429/250000)⟩,
   ⟨areaIndex (2,3,5),false,(176293/250000)⟩, ⟨areaIndex (4,8,9),true,(115053/1000000)⟩, ⟨areaIndex (1,3,9),true,(27287/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[45, 73, 87, 0, 109, 58, 57],⟨areaIndex (0,2,8),false,(550117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[46, 74, 88, 1, 109, 55],⟨areaIndex (0,3,8),false,(89719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[47, 75, 89, 2, 51, 50],⟨areaIndex (1,2,8),false,(8208/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[48, 76, 90, 3, 46, 44],⟨areaIndex (1,8,9),false,(595509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[24, 69, 27, 91, 110, 102, 99],⟨areaIndex (0,5,8),true,(15213/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[13, 72, 84, 85, 88, 22, 74],⟨areaIndex (3,8,9),true,(35827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[14, 73, 85, 86, 83, 70, 68],⟨areaIndex (7,8,9),true,(23587/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[43, 10, 78, 81, 61, 105],⟨areaIndex (0,4,7),false,(108697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[44, 11, 79, 82, 39, 104, 102],⟨areaIndex (0,7,9),true,(44819/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[45, 12, 80, 83, 54, 36],⟨areaIndex (1,4,7),false,(570413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[46, 13, 81, 84, 29, 94],⟨areaIndex (2,3,7),true,(15617/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[47, 14, 82, 85, 20, 19],⟨areaIndex (2,5,7),false,(582969/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(582969/1000000)⟩, ⟨areaIndex (2,3,7),true,(15617/125000)⟩, ⟨areaIndex (1,4,7),false,(570413/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(44819/250000)⟩, ⟨areaIndex (0,4,7),false,(108697/200000)⟩, ⟨areaIndex (7,8,9),true,(23587/200000)⟩,
   ⟨areaIndex (3,8,9),true,(35827/250000)⟩, ⟨areaIndex (0,5,8),true,(15213/125000)⟩, ⟨areaIndex (1,8,9),false,(595509/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(8208/15625)⟩, ⟨areaIndex (0,3,8),false,(89719/200000)⟩, ⟨areaIndex (0,2,8),false,(550117/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[48, 15, 83, 86, 24, 25],⟨areaIndex (5,7,9),false,(98671/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[0, 6, 74, 76, 26, 77],⟨areaIndex (4,8,9),false,(44367/125000)⟩⟩,
   .regular ⟨.polynomial 27,[37, 82],⟨areaIndex (1,3,4),true,(352013/500000)⟩⟩, .regular ⟨.polynomial 28,[17, 10, 85],⟨areaIndex (0,3,5),true,(88421/250000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 109, 79],⟨areaIndex (0,5,7),true,(38463/125000)⟩⟩, .regular ⟨.polynomial 30,[18, 104, 97],⟨areaIndex (1,2,4),true,(157651/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 99, 92],⟨areaIndex (2,3,4),true,(38867/125000)⟩⟩, .regular ⟨.polynomial 2,[93, 90, 22],⟨areaIndex (3,4,5),true,(9291/31250)⟩⟩,
   .regular ⟨.polynomial 32,[90, 14, 81],⟨areaIndex (3,5,9),true,(82327/250000)⟩⟩, .regular ⟨.polynomial 33,[88, 31, 82],⟨areaIndex (4,5,9),true,(301053/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 83, 15],⟨areaIndex (5,7,9),true,(60787/200000)⟩⟩, .regular ⟨.polynomial 35,[132, 7, 129, 127, 39],⟨areaIndex (0,2,5),true,(91803/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(91803/500000)⟩, ⟨areaIndex (5,7,9),true,(60787/200000)⟩, ⟨areaIndex (4,5,9),true,(301053/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(82327/250000)⟩, ⟨areaIndex (3,4,5),true,(9291/31250)⟩, ⟨areaIndex (2,3,4),true,(38867/125000)⟩,
   ⟨areaIndex (1,2,4),true,(157651/500000)⟩, ⟨areaIndex (0,5,7),true,(38463/125000)⟩, ⟨areaIndex (0,3,5),true,(88421/250000)⟩,
   ⟨areaIndex (1,3,4),true,(352013/500000)⟩, ⟨areaIndex (4,8,9),false,(44367/125000)⟩, ⟨areaIndex (5,7,9),false,(98671/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[130, 15, 129, 7, 30],⟨areaIndex (0,5,9),true,(166213/1000000)⟩⟩, .regular ⟨.polynomial 37,[134, 114, 131, 57, 41],⟨areaIndex (1,2,5),true,(1087/6250)⟩⟩,
   .regular ⟨.polynomial 3,[8, 37, 117, 11, 67],⟨areaIndex (1,2,3),true,(55847/500000)⟩⟩, .regular ⟨.polynomial 4,[131, 44, 127, 110, 34],⟨areaIndex (0,3,9),true,(187563/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[128, 99, 12, 102, 64],⟨areaIndex (0,3,7),true,(5583/31250)⟩⟩, .regular ⟨.polynomial 38,[2, 46, 14, 112, 36],⟨areaIndex (1,3,9),true,(67269/500000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 101, 114, 104, 66],⟨areaIndex (2,3,7),true,(125729/1000000)⟩⟩, .regular ⟨.polynomial 39,[105, 10, 48, 102, 67],⟨areaIndex (3,7,9),true,(3259/31250)⟩⟩,
   .regular ⟨.polynomial 8,[139, 12, 130, 17, 86],⟨areaIndex (1,4,5),true,(57077/500000)⟩⟩, .regular ⟨.polynomial 40,[13, 94, 103, 11, 45],⟨areaIndex (4,5,8),true,(47537/500000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 105, 17, 108, 39],⟨areaIndex (4,5,7),true,(119847/1000000)⟩⟩, .regular ⟨.polynomial 41,[6, 122, 103, 142, 128, 20, 25],⟨areaIndex (0,3,8),true,(20143/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(20143/125000)⟩, ⟨areaIndex (4,5,7),true,(119847/1000000)⟩, ⟨areaIndex (4,5,8),true,(47537/500000)⟩,
   ⟨areaIndex (1,4,5),true,(57077/500000)⟩, ⟨areaIndex (3,7,9),true,(3259/31250)⟩, ⟨areaIndex (2,3,7),true,(125729/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(67269/500000)⟩, ⟨areaIndex (0,3,7),true,(5583/31250)⟩, ⟨areaIndex (0,3,9),true,(187563/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(55847/500000)⟩, ⟨areaIndex (1,2,5),true,(1087/6250)⟩, ⟨areaIndex (0,5,9),true,(166213/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[120, 100, 114, 110, 119, 1, 48],⟨areaIndex (2,4,7),true,(50783/500000)⟩⟩, .regular ⟨.polynomial 43,[120, 124, 7, 117, 128, 110, 23],⟨areaIndex (1,2,3),true,(66361/500000)⟩⟩,
   .regular ⟨.polynomial 12,[146, 103, 23, 131, 145, 106, 92],⟨areaIndex (1,7,8),true,(4211/40000)⟩⟩, .regular ⟨.polynomial 44,[15, 32, 22, 115, 141, 100, 27],⟨areaIndex (0,8,9),true,(30291/250000)⟩⟩,
   .regular ⟨.polynomial 45,[66, 0, 50],⟨areaIndex (0,4,9),true,(341361/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 4, 115],⟨areaIndex (2,3,4),true,(64059/200000)⟩⟩,
   .regular ⟨.polynomial 46,[122, 121, 8],⟨areaIndex (2,4,5),true,(140537/500000)⟩⟩, .regular ⟨.polynomial 17,[117, 114, 8],⟨areaIndex (3,4,5),true,(305847/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[118, 12, 108],⟨areaIndex (3,4,9),true,(18143/62500)⟩⟩, .regular ⟨.polynomial 47,[11, 55, 106],⟨areaIndex (4,5,9),true,(303127/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[31],⟨areaIndex (0,1,4),false,(147987/500000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (3,4,9),false,(57701/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(57701/100000)⟩, ⟨areaIndex (0,1,4),false,(147987/500000)⟩, ⟨areaIndex (4,5,9),true,(303127/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(18143/62500)⟩, ⟨areaIndex (3,4,5),true,(305847/1000000)⟩, ⟨areaIndex (2,4,5),true,(140537/500000)⟩,
   ⟨areaIndex (2,3,4),true,(64059/200000)⟩, ⟨areaIndex (0,4,9),true,(341361/1000000)⟩, ⟨areaIndex (0,8,9),true,(30291/250000)⟩,
   ⟨areaIndex (1,7,8),true,(4211/40000)⟩, ⟨areaIndex (1,2,3),true,(66361/500000)⟩, ⟨areaIndex (2,4,7),true,(50783/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(589849/1000000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (3,5,9),false,(57429/100000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [123, 2] ⟨areaIndex (4,8,9),true,(121633/1000000)⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,5),false,(694153/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10],⟨areaIndex (2,4,5),false,(135941/200000)⟩⟩, .regular ⟨.polynomial 26,[10],⟨areaIndex (2,3,4),false,(359463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[108, 128, 75, 25, 70, 7],⟨areaIndex (0,1,7),false,(54073/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[45, 120, 16, 142, 161, 153, 38],⟨areaIndex (0,5,8),true,(25601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[3, 22, 135, 136, 139, 11, 35],⟨areaIndex (3,8,9),true,(76163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 23, 136, 137, 134, 121, 34],⟨areaIndex (7,8,9),true,(6093/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[94, 23, 129, 132, 162, 161, 34],⟨areaIndex (0,2,7),true,(22543/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[95, 24, 130, 133, 31, 18, 34],⟨areaIndex (0,7,9),true,(200771/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(200771/1000000)⟩, ⟨areaIndex (0,2,7),true,(22543/100000)⟩, ⟨areaIndex (7,8,9),true,(6093/50000)⟩,
   ⟨areaIndex (3,8,9),true,(76163/500000)⟩, ⟨areaIndex (0,5,8),true,(25601/200000)⟩, ⟨areaIndex (0,1,7),false,(54073/200000)⟩,
   ⟨areaIndex (2,3,4),false,(359463/500000)⟩, ⟨areaIndex (2,4,5),false,(135941/200000)⟩, ⟨areaIndex (2,3,5),false,(694153/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(121633/1000000)⟩, ⟨areaIndex (3,5,9),false,(57429/100000)⟩, ⟨areaIndex (4,5,9),false,(589849/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[96, 25, 131, 134, 105, 27],⟨areaIndex (1,4,7),false,(569837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[97, 26, 132, 135, 19, 145],⟨areaIndex (2,3,7),true,(5093/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[98, 27, 133, 136, 10, 9],⟨areaIndex (2,5,7),false,(573319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[99, 28, 134, 137, 18, 42],⟨areaIndex (3,7,9),true,(13207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[100, 29, 135, 138, 14, 15],⟨areaIndex (5,7,9),false,(242923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[15, 126, 8, 135, 101, 17],⟨areaIndex (3,4,8),false,(475179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[16, 127, 9, 136, 16],⟨areaIndex (3,8,9),false,(38829/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[17, 128, 10, 137, 23, 21],⟨areaIndex (4,5,8),true,(12327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[19, 129, 17, 0, 171, 44, 169],⟨areaIndex (0,2,8),true,(7553/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[20, 130, 18, 1, 51, 43, 160],⟨areaIndex (1,2,8),true,(4523/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[5, 12, 131, 133, 21, 134],⟨areaIndex (4,8,9),false,(346231/1000000)⟩⟩, .regular ⟨.polynomial 27,[32, 139],⟨areaIndex (1,3,4),true,(5641/8000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(5641/8000)⟩, ⟨areaIndex (4,8,9),false,(346231/1000000)⟩, ⟨areaIndex (1,2,8),true,(4523/31250)⟩,
   ⟨areaIndex (0,2,8),true,(7553/50000)⟩, ⟨areaIndex (4,5,8),true,(12327/125000)⟩, ⟨areaIndex (3,8,9),false,(38829/100000)⟩,
   ⟨areaIndex (3,4,8),false,(475179/1000000)⟩, ⟨areaIndex (5,7,9),false,(242923/500000)⟩, ⟨areaIndex (3,7,9),true,(13207/125000)⟩,
   ⟨areaIndex (2,5,7),false,(573319/1000000)⟩, ⟨areaIndex (2,3,7),true,(5093/40000)⟩, ⟨areaIndex (1,4,7),false,(569837/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[3, 98, 152],⟨areaIndex (0,2,4),true,(87301/250000)⟩⟩, .regular ⟨.polynomial 28,[37, 17, 143],⟨areaIndex (0,3,5),true,(382149/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 167, 137],⟨areaIndex (0,5,7),true,(62801/200000)⟩⟩, .regular ⟨.polynomial 30,[5, 162, 155],⟨areaIndex (1,2,4),true,(20671/62500)⟩⟩,
   .regular ⟨.polynomial 31,[14, 39, 150],⟨areaIndex (2,3,4),true,(321891/1000000)⟩⟩, .regular ⟨.polynomial 49,[151, 13, 141],⟨areaIndex (3,4,9),true,(36457/125000)⟩⟩,
   .regular ⟨.polynomial 32,[148, 21, 139],⟨areaIndex (3,5,9),true,(169163/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 28, 140],⟨areaIndex (4,5,9),true,(313249/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[143, 141, 22],⟨areaIndex (5,7,9),true,(15393/50000)⟩⟩, .regular ⟨.polynomial 35,[190, 7, 187, 185, 97],⟨areaIndex (0,2,5),true,(192257/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[188, 22, 187, 7, 27],⟨areaIndex (0,5,9),true,(11067/62500)⟩⟩, .regular ⟨.polynomial 37,[192, 172, 189, 45, 99],⟨areaIndex (1,2,5),true,(36701/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(36701/200000)⟩, ⟨areaIndex (0,5,9),true,(11067/62500)⟩, ⟨areaIndex (0,2,5),true,(192257/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(15393/50000)⟩, ⟨areaIndex (4,5,9),true,(313249/1000000)⟩, ⟨areaIndex (3,5,9),true,(169163/500000)⟩,
   ⟨areaIndex (3,4,9),true,(36457/125000)⟩, ⟨areaIndex (2,3,4),true,(321891/1000000)⟩, ⟨areaIndex (1,2,4),true,(20671/62500)⟩,
   ⟨areaIndex (0,5,7),true,(62801/200000)⟩, ⟨areaIndex (0,3,5),true,(382149/1000000)⟩, ⟨areaIndex (0,2,4),true,(87301/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[188, 6, 184, 167, 30],⟨areaIndex (0,3,9),true,(95687/500000)⟩⟩, .regular ⟨.polynomial 5,[185, 156, 11, 159, 121],⟨areaIndex (0,3,7),true,(18351/100000)⟩⟩,
   .regular ⟨.polynomial 38,[48, 8, 14, 169, 32],⟨areaIndex (1,3,9),true,(145057/1000000)⟩⟩, .regular ⟨.polynomial 6,[15, 158, 176, 161, 123],⟨areaIndex (1,3,7),true,(20057/100000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 159, 172, 162, 124],⟨areaIndex (2,3,7),true,(63799/500000)⟩⟩, .regular ⟨.polynomial 39,[163, 10, 11, 160, 125],⟨areaIndex (3,7,9),true,(107427/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[197, 46, 188, 18, 144],⟨areaIndex (1,4,5),true,(115337/1000000)⟩⟩, .regular ⟨.polynomial 40,[47, 152, 161, 11, 41],⟨areaIndex (4,5,8),true,(20051/200000)⟩⟩,
   .regular ⟨.polynomial 10,[113, 163, 17, 166, 97],⟨areaIndex (4,5,7),true,(30277/250000)⟩⟩, .regular ⟨.polynomial 50,[176, 42, 169, 15, 26],⟨areaIndex (2,4,9),true,(98987/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 181, 162, 201, 187, 22, 33],⟨areaIndex (0,3,8),true,(162279/1000000)⟩⟩, .regular ⟨.polynomial 42,[179, 159, 173, 169, 178, 2, 45],⟨areaIndex (2,4,7),true,(103719/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(103719/1000000)⟩, ⟨areaIndex (0,3,8),true,(162279/1000000)⟩, ⟨areaIndex (2,4,9),true,(98987/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30277/250000)⟩, ⟨areaIndex (4,5,8),true,(20051/200000)⟩, ⟨areaIndex (1,4,5),true,(115337/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(107427/1000000)⟩, ⟨areaIndex (2,3,7),true,(63799/500000)⟩, ⟨areaIndex (1,3,7),true,(20057/100000)⟩,
   ⟨areaIndex (1,3,9),true,(145057/1000000)⟩, ⟨areaIndex (0,3,7),true,(18351/100000)⟩, ⟨areaIndex (0,3,9),true,(95687/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[179, 183, 9, 176, 187, 169, 25],⟨areaIndex (1,2,3),true,(27777/200000)⟩⟩, .regular ⟨.polynomial 12,[205, 162, 25, 190, 204, 165, 151],⟨areaIndex (1,7,8),true,(21079/200000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 40, 23, 174, 39, 159, 35],⟨areaIndex (0,8,9),true,(8023/62500)⟩⟩, .regular ⟨.polynomial 45,[125, 0, 48],⟨areaIndex (0,4,9),true,(71029/200000)⟩⟩,
   .regular ⟨.polynomial 51,[187, 2, 165],⟨areaIndex (1,4,7),true,(58279/200000)⟩⟩, .regular ⟨.polynomial 16,[12, 5, 175],⟨areaIndex (2,3,4),true,(324317/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[182, 181, 10],⟨areaIndex (2,4,5),true,(57251/200000)⟩⟩, .regular ⟨.polynomial 17,[177, 174, 10],⟨areaIndex (3,4,5),true,(76777/250000)⟩⟩,
   .regular ⟨.polynomial 18,[178, 14, 168],⟨areaIndex (3,4,9),true,(293427/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 54, 166],⟨areaIndex (4,5,9),true,(39361/125000)⟩⟩,
   .regular ⟨.polynomial 20,[34],⟨areaIndex (0,1,4),false,(2359/8000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (3,4,9),false,(565249/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(565249/1000000)⟩, ⟨areaIndex (0,1,4),false,(2359/8000)⟩, ⟨areaIndex (4,5,9),true,(39361/125000)⟩,
   ⟨areaIndex (3,4,9),true,(293427/1000000)⟩, ⟨areaIndex (3,4,5),true,(76777/250000)⟩, ⟨areaIndex (2,4,5),true,(57251/200000)⟩,
   ⟨areaIndex (2,3,4),true,(324317/1000000)⟩, ⟨areaIndex (1,4,7),true,(58279/200000)⟩, ⟨areaIndex (0,4,9),true,(71029/200000)⟩,
   ⟨areaIndex (0,8,9),true,(8023/62500)⟩, ⟨areaIndex (1,7,8),true,(21079/200000)⟩, ⟨areaIndex (1,2,3),true,(27777/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(58671/100000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (3,5,9),false,(573029/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[31],⟨areaIndex (3,4,5),false,(541811/1000000)⟩⟩, .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [184, 3] ⟨areaIndex (4,8,9),true,(124841/1000000)⟩,
   .support 52 ⟨areaIndex (3,4,9), areaIndex (3,4,8), areaIndex (3,8,9), (1023/1000)⟩ [7, 46] ⟨areaIndex (3,8,9),true,(157131/1000000)⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(173223/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12],⟨areaIndex (2,4,5),false,(675683/1000000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(142749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[170, 190, 137, 30, 132, 9],⟨areaIndex (0,1,7),false,(27007/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[109, 182, 210, 143, 225, 45, 29],⟨areaIndex (1,3,8),true,(255511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[163, 192, 17, 30, 209, 201, 24],⟨areaIndex (2,7,9),true,(47171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[164, 192, 206, 1, 210, 202, 25],⟨areaIndex (2,8,9),true,(9471/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(9471/100000)⟩, ⟨areaIndex (2,7,9),true,(47171/500000)⟩, ⟨areaIndex (1,3,8),true,(255511/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(27007/100000)⟩, ⟨areaIndex (2,3,4),false,(142749/200000)⟩, ⟨areaIndex (2,4,5),false,(675683/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(173223/250000)⟩, ⟨areaIndex (3,8,9),true,(157131/1000000)⟩, ⟨areaIndex (4,8,9),true,(124841/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(541811/1000000)⟩, ⟨areaIndex (3,5,9),false,(573029/1000000)⟩, ⟨areaIndex (4,5,9),false,(58671/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[59, 185, 22, 207, 226, 218, 45],⟨areaIndex (0,5,8),true,(129069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 29, 200, 201, 2, 185, 40],⟨areaIndex (7,8,9),true,(30693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 29, 193, 196, 226, 49, 40],⟨areaIndex (0,2,7),true,(232201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[12, 30, 194, 197, 177, 221],⟨areaIndex (0,4,7),false,(541477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[13, 31, 195, 198, 39, 24, 41],⟨areaIndex (0,7,9),true,(105417/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[14, 32, 196, 199, 170, 34],⟨areaIndex (1,4,7),false,(227/400)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[15, 33, 197, 200, 24, 210],⟨areaIndex (2,3,7),true,(128853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[16, 34, 198, 201, 13, 12],⟨areaIndex (2,5,7),false,(285503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[17, 35, 199, 202, 23, 49],⟨areaIndex (3,7,9),true,(54219/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[18, 36, 200, 203, 19, 20],⟨areaIndex (5,7,9),false,(241473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[20, 191, 17, 200, 19, 22],⟨areaIndex (3,4,8),false,(93417/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[21, 192, 18, 201, 21],⟨areaIndex (3,8,9),false,(387029/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(387029/1000000)⟩, ⟨areaIndex (3,4,8),false,(93417/200000)⟩, ⟨areaIndex (5,7,9),false,(241473/500000)⟩,
   ⟨areaIndex (3,7,9),true,(54219/500000)⟩, ⟨areaIndex (2,5,7),false,(285503/500000)⟩, ⟨areaIndex (2,3,7),true,(128853/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(227/400)⟩, ⟨areaIndex (0,7,9),true,(105417/500000)⟩, ⟨areaIndex (0,4,7),false,(541477/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(232201/1000000)⟩, ⟨areaIndex (7,8,9),true,(30693/250000)⟩, ⟨areaIndex (0,5,8),true,(129069/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[22, 193, 19, 202, 28, 26],⟨areaIndex (4,5,8),true,(100947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 194, 21, 0, 60, 51, 234],⟨areaIndex (0,2,8),true,(154731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[25, 195, 22, 1, 58, 50, 225],⟨areaIndex (1,2,8),true,(149941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[5, 13, 196, 198, 26, 199],⟨areaIndex (4,8,9),false,(171419/500000)⟩⟩,
   .regular ⟨.polynomial 27,[38, 204],⟨areaIndex (1,3,4),true,(141049/200000)⟩⟩, .regular ⟨.polynomial 48,[3, 163, 217],⟨areaIndex (0,2,4),true,(2823/8000)⟩⟩,
   .regular ⟨.polynomial 28,[43, 17, 208],⟨areaIndex (0,3,5),true,(96087/250000)⟩⟩, .regular ⟨.polynomial 29,[18, 232, 202],⟨areaIndex (0,5,7),true,(315069/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 227, 220],⟨areaIndex (1,2,4),true,(335941/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 45, 215],⟨areaIndex (2,3,4),true,(81393/250000)⟩⟩,
   .regular ⟨.polynomial 49,[216, 13, 206],⟨areaIndex (3,4,9),true,(147219/500000)⟩⟩, .regular ⟨.polynomial 32,[213, 30, 204],⟨areaIndex (3,5,9),true,(343131/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(343131/1000000)⟩, ⟨areaIndex (3,4,9),true,(147219/500000)⟩, ⟨areaIndex (2,3,4),true,(81393/250000)⟩,
   ⟨areaIndex (1,2,4),true,(335941/1000000)⟩, ⟨areaIndex (0,5,7),true,(315069/1000000)⟩, ⟨areaIndex (0,3,5),true,(96087/250000)⟩,
   ⟨areaIndex (0,2,4),true,(2823/8000)⟩, ⟨areaIndex (1,3,4),true,(141049/200000)⟩, ⟨areaIndex (4,8,9),false,(171419/500000)⟩,
   ⟨areaIndex (1,2,8),true,(149941/1000000)⟩, ⟨areaIndex (0,2,8),true,(154731/1000000)⟩, ⟨areaIndex (4,5,8),true,(100947/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[11, 32, 205],⟨areaIndex (4,5,9),true,(79697/250000)⟩⟩, .regular ⟨.polynomial 34,[208, 206, 23],⟨areaIndex (5,7,9),true,(77193/250000)⟩⟩,
   .regular ⟨.polynomial 35,[255, 7, 252, 250, 162],⟨areaIndex (0,2,5),true,(7717/40000)⟩⟩, .regular ⟨.polynomial 36,[253, 22, 252, 7, 30],⟨areaIndex (0,5,9),true,(181097/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[257, 237, 254, 51, 164],⟨areaIndex (1,2,5),true,(92689/500000)⟩⟩, .regular ⟨.polynomial 4,[253, 6, 249, 232, 33],⟨areaIndex (0,3,9),true,(9687/50000)⟩⟩,
   .regular ⟨.polynomial 5,[250, 221, 11, 224, 39],⟨areaIndex (0,3,7),true,(92547/500000)⟩⟩, .regular ⟨.polynomial 38,[54, 8, 14, 234, 35],⟨areaIndex (1,3,9),true,(74593/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 223, 241, 226, 41],⟨areaIndex (1,3,7),true,(20191/100000)⟩⟩, .regular ⟨.polynomial 7,[11, 224, 237, 227, 42],⟨areaIndex (2,3,7),true,(32267/250000)⟩⟩,
   .regular ⟨.polynomial 39,[228, 10, 11, 225, 43],⟨areaIndex (3,7,9),true,(27359/250000)⟩⟩, .regular ⟨.polynomial 8,[262, 51, 253, 18, 209],⟨areaIndex (1,4,5),true,(115507/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(115507/1000000)⟩, ⟨areaIndex (3,7,9),true,(27359/250000)⟩, ⟨areaIndex (2,3,7),true,(32267/250000)⟩,
   ⟨areaIndex (1,3,7),true,(20191/100000)⟩, ⟨areaIndex (1,3,9),true,(74593/500000)⟩, ⟨areaIndex (0,3,7),true,(92547/500000)⟩,
   ⟨areaIndex (0,3,9),true,(9687/50000)⟩, ⟨areaIndex (1,2,5),true,(92689/500000)⟩, ⟨areaIndex (0,5,9),true,(181097/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(7717/40000)⟩, ⟨areaIndex (5,7,9),true,(77193/250000)⟩, ⟨areaIndex (4,5,9),true,(79697/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[52, 217, 226, 11, 46],⟨areaIndex (4,5,8),true,(5079/50000)⟩⟩, .regular ⟨.polynomial 10,[178, 228, 17, 231, 162],⟨areaIndex (4,5,7),true,(121321/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[241, 46, 38, 15, 26],⟨areaIndex (2,4,9),true,(2041/20000)⟩⟩, .regular ⟨.polynomial 41,[8, 246, 227, 266, 252, 22, 33],⟨areaIndex (0,3,8),true,(81613/500000)⟩⟩,
   .regular ⟨.polynomial 42,[244, 224, 238, 234, 243, 2, 50],⟨areaIndex (2,4,7),true,(103981/1000000)⟩⟩, .regular ⟨.polynomial 43,[244, 248, 9, 241, 252, 234, 25],⟨areaIndex (1,2,3),true,(141379/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[270, 227, 25, 255, 269, 230, 216],⟨areaIndex (1,7,8),true,(1647/15625)⟩⟩, .regular ⟨.polynomial 44,[16, 41, 23, 43, 40, 224, 35],⟨areaIndex (0,8,9),true,(65779/500000)⟩⟩,
   .regular ⟨.polynomial 45,[190, 0, 52],⟨areaIndex (0,4,9),true,(361543/1000000)⟩⟩, .regular ⟨.polynomial 51,[252, 2, 230],⟨areaIndex (1,4,7),true,(18213/62500)⟩⟩,
   .regular ⟨.polynomial 16,[12, 5, 240],⟨areaIndex (2,3,4),true,(326049/1000000)⟩⟩, .regular ⟨.polynomial 46,[247, 246, 10],⟨areaIndex (2,4,5),true,(14379/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(14379/50000)⟩, ⟨areaIndex (2,3,4),true,(326049/1000000)⟩, ⟨areaIndex (1,4,7),true,(18213/62500)⟩,
   ⟨areaIndex (0,4,9),true,(361543/1000000)⟩, ⟨areaIndex (0,8,9),true,(65779/500000)⟩, ⟨areaIndex (1,7,8),true,(1647/15625)⟩,
   ⟨areaIndex (1,2,3),true,(141379/1000000)⟩, ⟨areaIndex (2,4,7),true,(103981/1000000)⟩, ⟨areaIndex (0,3,8),true,(81613/500000)⟩,
   ⟨areaIndex (2,4,9),true,(2041/20000)⟩, ⟨areaIndex (4,5,7),true,(121321/1000000)⟩, ⟨areaIndex (4,5,8),true,(5079/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 17,[242, 239, 10],⟨areaIndex (3,4,5),true,(307321/1000000)⟩⟩, .regular ⟨.polynomial 18,[243, 14, 233],⟨areaIndex (3,4,9),true,(73859/250000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 58, 231],⟨areaIndex (4,5,9),true,(319421/1000000)⟩⟩, .regular ⟨.polynomial 20,[34],⟨areaIndex (0,1,4),false,(58951/200000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (3,4,9),false,(140179/250000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(584701/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (3,5,9),false,(35801/62500)⟩⟩, .regular ⟨.polynomial 22,[31],⟨areaIndex (3,4,5),false,(268503/500000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [249, 3] ⟨areaIndex (4,8,9),true,(126077/1000000)⟩, .support 52 ⟨areaIndex (3,4,9), areaIndex (3,4,8), areaIndex (3,8,9), (1023/1000)⟩ [7, 46] ⟨areaIndex (3,8,9),true,(5017/31250)⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(692679/1000000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (2,4,5),false,(673951/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(673951/1000000)⟩, ⟨areaIndex (2,3,5),false,(692679/1000000)⟩, ⟨areaIndex (3,8,9),true,(5017/31250)⟩,
   ⟨areaIndex (4,8,9),true,(126077/1000000)⟩, ⟨areaIndex (3,4,5),false,(268503/500000)⟩, ⟨areaIndex (3,5,9),false,(35801/62500)⟩,
   ⟨areaIndex (4,5,9),false,(584701/1000000)⟩, ⟨areaIndex (3,4,9),false,(140179/250000)⟩, ⟨areaIndex (0,1,4),false,(58951/200000)⟩,
   ⟨areaIndex (4,5,9),true,(319421/1000000)⟩, ⟨areaIndex (3,4,9),true,(73859/250000)⟩, ⟨areaIndex (3,4,5),true,(307321/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(35621/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[235, 255, 202, 30, 197, 9],⟨areaIndex (0,1,7),false,(270023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[58, 247, 275, 208, 290, 45, 29],⟨areaIndex (1,3,8),true,(256179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[228, 257, 17, 30, 274, 266, 24],⟨areaIndex (2,7,9),true,(95043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[229, 257, 271, 1, 275, 267, 25],⟨areaIndex (2,8,9),true,(11949/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[59, 250, 22, 272, 291, 283, 45],⟨areaIndex (0,5,8),true,(129391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 29, 265, 266, 2, 250, 40],⟨areaIndex (7,8,9),true,(61541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 29, 258, 261, 291, 49, 40],⟨areaIndex (0,2,7),true,(233619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[12, 30, 259, 262, 242, 286],⟨areaIndex (0,4,7),false,(538727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[13, 31, 260, 263, 39, 24, 41],⟨areaIndex (0,7,9),true,(215203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[14, 32, 261, 264, 28, 49, 41],⟨areaIndex (1,2,7),true,(182693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[15, 33, 262, 265, 236, 35],⟨areaIndex (1,4,7),false,(282273/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(282273/500000)⟩, ⟨areaIndex (1,2,7),true,(182693/1000000)⟩, ⟨areaIndex (0,7,9),true,(215203/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(538727/1000000)⟩, ⟨areaIndex (0,2,7),true,(233619/1000000)⟩, ⟨areaIndex (7,8,9),true,(61541/500000)⟩,
   ⟨areaIndex (0,5,8),true,(129391/1000000)⟩, ⟨areaIndex (2,8,9),true,(11949/125000)⟩, ⟨areaIndex (2,7,9),true,(95043/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(256179/1000000)⟩, ⟨areaIndex (0,1,7),false,(270023/1000000)⟩, ⟨areaIndex (2,3,4),false,(35621/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[16, 34, 263, 266, 25, 276],⟨areaIndex (2,3,7),true,(65153/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[17, 35, 264, 267, 14, 13],⟨areaIndex (2,5,7),false,(142369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[18, 36, 265, 268, 24, 50],⟨areaIndex (3,7,9),true,(27647/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[19, 37, 266, 269, 20, 21],⟨areaIndex (5,7,9),false,(120189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[21, 257, 18, 266, 20, 23],⟨areaIndex (3,4,8),false,(115759/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[22, 258, 19, 267, 22],⟨areaIndex (3,8,9),false,(6044/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[23, 259, 20, 268, 29, 27],⟨areaIndex (4,5,8),true,(20351/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 260, 22, 0, 61, 52, 300],⟨areaIndex (0,2,8),true,(155881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[26, 261, 23, 1, 59, 51, 291],⟨areaIndex (1,2,8),true,(3789/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[5, 14, 262, 264, 27, 265],⟨areaIndex (4,8,9),false,(21281/62500)⟩⟩,
   .regular ⟨.polynomial 27,[39, 270],⟨areaIndex (1,3,4),true,(352629/500000)⟩⟩, .regular ⟨.polynomial 48,[3, 229, 283],⟨areaIndex (0,2,4),true,(14161/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(14161/40000)⟩, ⟨areaIndex (1,3,4),true,(352629/500000)⟩, ⟨areaIndex (4,8,9),false,(21281/62500)⟩,
   ⟨areaIndex (1,2,8),true,(3789/25000)⟩, ⟨areaIndex (0,2,8),true,(155881/1000000)⟩, ⟨areaIndex (4,5,8),true,(20351/200000)⟩,
   ⟨areaIndex (3,8,9),false,(6044/15625)⟩, ⟨areaIndex (3,4,8),false,(115759/250000)⟩, ⟨areaIndex (5,7,9),false,(120189/250000)⟩,
   ⟨areaIndex (3,7,9),true,(27647/250000)⟩, ⟨areaIndex (2,5,7),false,(142369/250000)⟩, ⟨areaIndex (2,3,7),true,(65153/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[44, 18, 274],⟨areaIndex (0,3,5),true,(385617/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 298, 268],⟨areaIndex (0,5,7),true,(315391/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 293, 286],⟨areaIndex (1,2,4),true,(8439/25000)⟩⟩, .regular ⟨.polynomial 31,[14, 46, 281],⟨areaIndex (2,3,4),true,(327287/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[282, 13, 272],⟨areaIndex (3,4,9),true,(74147/250000)⟩⟩, .regular ⟨.polynomial 32,[279, 31, 270],⟨areaIndex (3,5,9),true,(21659/62500)⟩⟩,
   .regular ⟨.polynomial 33,[11, 33, 271],⟨areaIndex (4,5,9),true,(5013/15625)⟩⟩, .regular ⟨.polynomial 34,[274, 272, 24],⟨areaIndex (5,7,9),true,(154541/500000)⟩⟩,
   .regular ⟨.polynomial 35,[321, 7, 318, 316, 228],⟨areaIndex (0,2,5),true,(193311/1000000)⟩⟩, .regular ⟨.polynomial 36,[319, 23, 318, 7, 31],⟨areaIndex (0,5,9),true,(22843/125000)⟩⟩,
   .regular ⟨.polynomial 37,[323, 303, 320, 52, 230],⟨areaIndex (1,2,5),true,(23267/125000)⟩⟩, .regular ⟨.polynomial 4,[319, 6, 315, 298, 34],⟨areaIndex (0,3,9),true,(24357/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(24357/125000)⟩, ⟨areaIndex (1,2,5),true,(23267/125000)⟩, ⟨areaIndex (0,5,9),true,(22843/125000)⟩,
   ⟨areaIndex (0,2,5),true,(193311/1000000)⟩, ⟨areaIndex (5,7,9),true,(154541/500000)⟩, ⟨areaIndex (4,5,9),true,(5013/15625)⟩,
   ⟨areaIndex (3,5,9),true,(21659/62500)⟩, ⟨areaIndex (3,4,9),true,(74147/250000)⟩, ⟨areaIndex (2,3,4),true,(327287/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(8439/25000)⟩, ⟨areaIndex (0,5,7),true,(315391/1000000)⟩, ⟨areaIndex (0,3,5),true,(385617/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[316, 287, 11, 290, 40],⟨areaIndex (0,3,7),true,(18697/100000)⟩⟩, .regular ⟨.polynomial 38,[55, 8, 14, 300, 36],⟨areaIndex (1,3,9),true,(75461/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 289, 307, 292, 42],⟨areaIndex (1,3,7),true,(203719/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 290, 303, 293, 43],⟨areaIndex (2,3,7),true,(3263/25000)⟩⟩,
   .regular ⟨.polynomial 39,[294, 10, 11, 291, 44],⟨areaIndex (3,7,9),true,(111379/1000000)⟩⟩, .regular ⟨.polynomial 8,[328, 52, 319, 18, 275],⟨areaIndex (1,4,5),true,(23107/200000)⟩⟩,
   .regular ⟨.polynomial 40,[53, 283, 292, 11, 47],⟨areaIndex (4,5,8),true,(3187/31250)⟩⟩, .regular ⟨.polynomial 10,[244, 294, 17, 297, 228],⟨areaIndex (4,5,7),true,(60693/500000)⟩⟩,
   .regular ⟨.polynomial 50,[307, 47, 39, 15, 26],⟨areaIndex (2,4,9),true,(51803/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 312, 293, 332, 318, 22, 33],⟨areaIndex (0,3,8),true,(164391/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[310, 290, 304, 300, 309, 2, 51],⟨areaIndex (2,4,7),true,(104031/1000000)⟩⟩, .regular ⟨.polynomial 43,[310, 314, 9, 307, 318, 300, 25],⟨areaIndex (1,2,3),true,(71413/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71413/500000)⟩, ⟨areaIndex (2,4,7),true,(104031/1000000)⟩, ⟨areaIndex (0,3,8),true,(164391/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(51803/500000)⟩, ⟨areaIndex (4,5,7),true,(60693/500000)⟩, ⟨areaIndex (4,5,8),true,(3187/31250)⟩,
   ⟨areaIndex (1,4,5),true,(23107/200000)⟩, ⟨areaIndex (3,7,9),true,(111379/1000000)⟩, ⟨areaIndex (2,3,7),true,(3263/25000)⟩,
   ⟨areaIndex (1,3,7),true,(203719/1000000)⟩, ⟨areaIndex (1,3,9),true,(75461/500000)⟩, ⟨areaIndex (0,3,7),true,(18697/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 12,[336, 293, 25, 321, 335, 296, 282],⟨areaIndex (1,7,8),true,(10541/100000)⟩⟩, .regular ⟨.polynomial 44,[16, 42, 23, 44, 41, 290, 35],⟨areaIndex (0,8,9),true,(132873/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[256, 0, 53],⟨areaIndex (0,4,9),true,(182047/500000)⟩⟩, .regular ⟨.polynomial 51,[318, 2, 296],⟨areaIndex (1,4,7),true,(29141/100000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 5, 306],⟨areaIndex (2,3,4),true,(327551/1000000)⟩⟩, .regular ⟨.polynomial 46,[313, 312, 10],⟨areaIndex (2,4,5),true,(17999/62500)⟩⟩,
   .regular ⟨.polynomial 17,[308, 305, 10],⟨areaIndex (3,4,5),true,(153693/500000)⟩⟩, .regular ⟨.polynomial 18,[309, 14, 299],⟨areaIndex (3,4,9),true,(297379/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 59, 297],⟨areaIndex (4,5,9),true,(321061/1000000)⟩⟩, .regular ⟨.polynomial 20,[34],⟨areaIndex (0,1,4),false,(147371/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (3,4,9),false,(139769/250000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(291379/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(291379/500000)⟩, ⟨areaIndex (3,4,9),false,(139769/250000)⟩, ⟨areaIndex (0,1,4),false,(147371/500000)⟩,
   ⟨areaIndex (4,5,9),true,(321061/1000000)⟩, ⟨areaIndex (3,4,9),true,(297379/1000000)⟩, ⟨areaIndex (3,4,5),true,(153693/500000)⟩,
   ⟨areaIndex (2,4,5),true,(17999/62500)⟩, ⟨areaIndex (2,3,4),true,(327551/1000000)⟩, ⟨areaIndex (1,4,7),true,(29141/100000)⟩,
   ⟨areaIndex (0,4,9),true,(182047/500000)⟩, ⟨areaIndex (0,8,9),true,(132873/1000000)⟩, ⟨areaIndex (1,7,8),true,(10541/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[5],⟨areaIndex (3,5,9),false,(572751/1000000)⟩⟩, .regular ⟨.polynomial 22,[31],⟨areaIndex (3,4,5),false,(533593/1000000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [315, 3] ⟨areaIndex (4,8,9),true,(31631/250000)⟩, .support 52 ⟨areaIndex (3,4,9), areaIndex (3,4,8), areaIndex (3,8,9), (1023/1000)⟩ [7, 46] ⟨areaIndex (3,8,9),true,(162777/1000000)⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(346307/500000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (2,4,5),false,(672449/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(44501/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[301, 321, 268, 30, 263, 9],⟨areaIndex (0,1,7),false,(53999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[59, 313, 341, 274, 357, 41, 57],⟨areaIndex (1,2,8),true,(152723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[60, 314, 342, 275, 357, 46, 30],⟨areaIndex (1,3,8),true,(257071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[295, 324, 18, 31, 295],⟨areaIndex (1,3,7),false,(101979/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[296, 325, 19, 32, 342, 334, 26],⟨areaIndex (2,7,9),true,(11927/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(11927/125000)⟩, ⟨areaIndex (1,3,7),false,(101979/200000)⟩, ⟨areaIndex (1,3,8),true,(257071/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(152723/1000000)⟩, ⟨areaIndex (0,1,7),false,(53999/200000)⟩, ⟨areaIndex (2,3,4),false,(44501/62500)⟩,
   ⟨areaIndex (2,4,5),false,(672449/1000000)⟩, ⟨areaIndex (2,3,5),false,(346307/500000)⟩, ⟨areaIndex (3,8,9),true,(162777/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(31631/250000)⟩, ⟨areaIndex (3,4,5),false,(533593/1000000)⟩, ⟨areaIndex (3,5,9),false,(572751/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[297, 325, 339, 2, 343, 335, 27],⟨areaIndex (2,8,9),true,(6003/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[61, 318, 24, 340, 359, 351, 47],⟨areaIndex (0,5,8),true,(25927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[8, 31, 333, 334, 2, 318, 42],⟨areaIndex (7,8,9),true,(493/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[13, 31, 326, 329, 359, 51, 42],⟨areaIndex (0,2,7),true,(117159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[14, 32, 327, 330, 310, 354],⟨areaIndex (0,4,7),false,(536743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[15, 33, 328, 331, 41, 26, 43],⟨areaIndex (0,7,9),true,(108553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[16, 34, 329, 332, 30, 51, 43],⟨areaIndex (1,2,7),true,(92157/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[17, 35, 330, 333, 56, 348],⟨areaIndex (1,3,7),true,(102511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[18, 36, 331, 334, 305, 38],⟨areaIndex (1,4,7),false,(8788/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[19, 37, 332, 335, 28, 345],⟨areaIndex (2,3,7),true,(131401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[20, 38, 333, 336, 17, 16],⟨areaIndex (2,5,7),false,(8881/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[21, 39, 334, 337, 27, 53],⟨areaIndex (3,7,9),true,(112229/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(112229/1000000)⟩, ⟨areaIndex (2,5,7),false,(8881/15625)⟩, ⟨areaIndex (2,3,7),true,(131401/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(8788/15625)⟩, ⟨areaIndex (1,3,7),true,(102511/500000)⟩, ⟨areaIndex (1,2,7),true,(92157/500000)⟩,
   ⟨areaIndex (0,7,9),true,(108553/500000)⟩, ⟨areaIndex (0,4,7),false,(536743/1000000)⟩, ⟨areaIndex (0,2,7),true,(117159/500000)⟩,
   ⟨areaIndex (7,8,9),true,(493/4000)⟩, ⟨areaIndex (0,5,8),true,(25927/200000)⟩, ⟨areaIndex (2,8,9),true,(6003/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[22, 40, 335, 338, 23, 24],⟨areaIndex (5,7,9),false,(478913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[68, 330, 333, 339, 348, 40, 12],⟨areaIndex (2,7,9),true,(47871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[25, 327, 22, 336, 24, 27],⟨areaIndex (3,4,8),false,(92211/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[26, 328, 23, 337, 26],⟨areaIndex (3,8,9),false,(386751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[27, 329, 24, 338, 33, 31],⟨areaIndex (4,5,8),true,(102043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[29, 330, 26, 0, 65, 56, 370],⟨areaIndex (0,2,8),true,(78217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[5, 15, 331, 333, 30, 334],⟨areaIndex (4,8,9),false,(5287/15625)⟩⟩, .regular ⟨.polynomial 27,[42, 339],⟨areaIndex (1,3,4),true,(35263/50000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 298, 352],⟨areaIndex (0,2,4),true,(177289/500000)⟩⟩, .regular ⟨.polynomial 28,[47, 19, 343],⟨areaIndex (0,3,5),true,(193513/500000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 367, 337],⟨areaIndex (0,5,7),true,(63127/200000)⟩⟩, .regular ⟨.polynomial 30,[26, 362, 355],⟨areaIndex (1,2,4),true,(338723/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(338723/1000000)⟩, ⟨areaIndex (0,5,7),true,(63127/200000)⟩, ⟨areaIndex (0,3,5),true,(193513/500000)⟩,
   ⟨areaIndex (0,2,4),true,(177289/500000)⟩, ⟨areaIndex (1,3,4),true,(35263/50000)⟩, ⟨areaIndex (4,8,9),false,(5287/15625)⟩,
   ⟨areaIndex (0,2,8),true,(78217/500000)⟩, ⟨areaIndex (4,5,8),true,(102043/1000000)⟩, ⟨areaIndex (3,8,9),false,(386751/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(92211/200000)⟩, ⟨areaIndex (2,7,9),true,(47871/500000)⟩, ⟨areaIndex (5,7,9),false,(478913/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 31,[14, 49, 350],⟨areaIndex (2,3,4),true,(20527/62500)⟩⟩, .regular ⟨.polynomial 49,[351, 13, 341],⟨areaIndex (3,4,9),true,(298229/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[348, 34, 339],⟨areaIndex (3,5,9),true,(348777/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 36, 340],⟨areaIndex (4,5,9),true,(321567/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[343, 341, 25],⟨areaIndex (5,7,9),true,(1237/4000)⟩⟩, .regular ⟨.polynomial 35,[390, 7, 387, 385, 297],⟨areaIndex (0,2,5),true,(193739/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[388, 24, 387, 7, 34],⟨areaIndex (0,5,9),true,(183503/1000000)⟩⟩, .regular ⟨.polynomial 37,[392, 372, 389, 55, 299],⟨areaIndex (1,2,5),true,(11661/62500)⟩⟩,
   .regular ⟨.polynomial 4,[388, 6, 384, 367, 37],⟨areaIndex (0,3,9),true,(24443/125000)⟩⟩, .regular ⟨.polynomial 5,[385, 356, 11, 359, 43],⟨areaIndex (0,3,7),true,(47103/250000)⟩⟩,
   .regular ⟨.polynomial 38,[58, 8, 14, 369, 39],⟨areaIndex (1,3,9),true,(7597/50000)⟩⟩, .regular ⟨.polynomial 7,[10, 358, 371, 361, 45],⟨areaIndex (2,3,7),true,(26311/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(26311/200000)⟩, ⟨areaIndex (1,3,9),true,(7597/50000)⟩, ⟨areaIndex (0,3,7),true,(47103/250000)⟩,
   ⟨areaIndex (0,3,9),true,(24443/125000)⟩, ⟨areaIndex (1,2,5),true,(11661/62500)⟩, ⟨areaIndex (0,5,9),true,(183503/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(193739/1000000)⟩, ⟨areaIndex (5,7,9),true,(1237/4000)⟩, ⟨areaIndex (4,5,9),true,(321567/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(348777/1000000)⟩, ⟨areaIndex (3,4,9),true,(298229/1000000)⟩, ⟨areaIndex (2,3,4),true,(20527/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[362, 9, 10, 359, 46],⟨areaIndex (3,7,9),true,(56383/500000)⟩⟩, .regular ⟨.polynomial 8,[396, 54, 387, 17, 343],⟨areaIndex (1,4,5),true,(115543/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[55, 351, 360, 10, 49],⟨areaIndex (4,5,8),true,(817/8000)⟩⟩, .regular ⟨.polynomial 10,[312, 362, 16, 365, 296],⟨areaIndex (4,5,7),true,(60717/500000)⟩⟩,
   .regular ⟨.polynomial 50,[375, 49, 39, 14, 24],⟨areaIndex (2,4,9),true,(13061/125000)⟩⟩, .regular ⟨.polynomial 41,[7, 380, 361, 400, 386, 21, 32],⟨areaIndex (0,3,8),true,(2582/15625)⟩⟩,
   .regular ⟨.polynomial 42,[378, 358, 372, 368, 377, 2, 53],⟨areaIndex (2,4,7),true,(2081/20000)⟩⟩, .regular ⟨.polynomial 43,[378, 382, 8, 375, 386, 368, 24],⟨areaIndex (1,2,3),true,(36001/250000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 41, 21, 43, 40, 357, 33],⟨areaIndex (0,8,9),true,(133687/1000000)⟩⟩, .regular ⟨.polynomial 45,[323, 0, 54],⟨areaIndex (0,4,9),true,(73071/200000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 3, 372],⟨areaIndex (2,3,4),true,(65721/200000)⟩⟩, .regular ⟨.polynomial 46,[379, 378, 8],⟨areaIndex (2,4,5),true,(461/1600)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(461/1600)⟩, ⟨areaIndex (2,3,4),true,(65721/200000)⟩, ⟨areaIndex (0,4,9),true,(73071/200000)⟩,
   ⟨areaIndex (0,8,9),true,(133687/1000000)⟩, ⟨areaIndex (1,2,3),true,(36001/250000)⟩, ⟨areaIndex (2,4,7),true,(2081/20000)⟩,
   ⟨areaIndex (0,3,8),true,(2582/15625)⟩, ⟨areaIndex (2,4,9),true,(13061/125000)⟩, ⟨areaIndex (4,5,7),true,(60717/500000)⟩,
   ⟨areaIndex (4,5,8),true,(817/8000)⟩, ⟨areaIndex (1,4,5),true,(115543/1000000)⟩, ⟨areaIndex (3,7,9),true,(56383/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[374, 371, 8],⟨areaIndex (3,4,5),true,(153717/500000)⟩⟩, .regular ⟨.polynomial 18,[375, 12, 365],⟨areaIndex (3,4,9),true,(149383/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 59, 363],⟨areaIndex (4,5,9),true,(321649/1000000)⟩⟩, .regular ⟨.polynomial 20,[31],⟨areaIndex (0,1,4),false,(14737/50000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (3,4,9),false,(69811/125000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(581371/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (3,5,9),false,(572703/1000000)⟩⟩, .regular ⟨.polynomial 22,[28],⟨areaIndex (3,4,5),false,(3321/6250)⟩⟩,
   .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [381, 3] ⟨areaIndex (4,8,9),true,(25337/200000)⟩, .support 52 ⟨areaIndex (3,4,9), areaIndex (3,4,8), areaIndex (3,8,9), (1023/1000)⟩ [7, 42] ⟨areaIndex (3,8,9),true,(32823/200000)⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (2,3,5),false,(346283/500000)⟩⟩, .regular ⟨.polynomial 26,[12],⟨areaIndex (2,4,5),false,(134279/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(134279/200000)⟩, ⟨areaIndex (2,3,5),false,(346283/500000)⟩, ⟨areaIndex (3,8,9),true,(32823/200000)⟩,
   ⟨areaIndex (4,8,9),true,(25337/200000)⟩, ⟨areaIndex (3,4,5),false,(3321/6250)⟩, ⟨areaIndex (3,5,9),false,(572703/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(581371/1000000)⟩, ⟨areaIndex (3,4,9),false,(69811/125000)⟩, ⟨areaIndex (0,1,4),false,(14737/50000)⟩,
   ⟨areaIndex (4,5,9),true,(321649/1000000)⟩, ⟨areaIndex (3,4,9),true,(149383/500000)⟩, ⟨areaIndex (3,4,5),true,(153717/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 26,[12],⟨areaIndex (2,3,4),false,(1139/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[367, 387, 334, 27, 329, 9],⟨areaIndex (0,1,7),false,(10799/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[57, 379, 407, 340, 423, 38, 55],⟨areaIndex (1,2,8),true,(153463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[58, 380, 408, 341, 423, 43, 55],⟨areaIndex (1,3,8),true,(128859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[361, 389, 403, 0, 407, 399, 23],⟨areaIndex (2,8,9),true,(9631/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[56, 382, 88, 404, 423, 415, 42],⟨areaIndex (0,5,8),true,(129813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 27, 397, 398, 52, 382, 37],⟨areaIndex (7,8,9),true,(123371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 27, 390, 393, 423, 46, 37],⟨areaIndex (0,2,7),true,(234847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[12, 28, 391, 394, 374, 418],⟨areaIndex (0,4,7),false,(535431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[13, 29, 392, 395, 36, 23, 38],⟨areaIndex (0,7,9),true,(109041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[14, 30, 393, 396, 26, 46, 38],⟨areaIndex (1,2,7),true,(37107/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[15, 31, 394, 397, 51, 412],⟨areaIndex (1,3,7),true,(51471/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(51471/250000)⟩, ⟨areaIndex (1,2,7),true,(37107/200000)⟩, ⟨areaIndex (0,7,9),true,(109041/500000)⟩,
   ⟨areaIndex (0,4,7),false,(535431/1000000)⟩, ⟨areaIndex (0,2,7),true,(234847/1000000)⟩, ⟨areaIndex (7,8,9),true,(123371/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(129813/1000000)⟩, ⟨areaIndex (2,8,9),true,(9631/100000)⟩, ⟨areaIndex (1,3,8),true,(128859/500000)⟩,
   ⟨areaIndex (1,2,8),true,(153463/1000000)⟩, ⟨areaIndex (0,1,7),false,(10799/40000)⟩, ⟨areaIndex (2,3,4),false,(1139/1600)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[16, 32, 395, 398, 369, 34],⟨areaIndex (1,4,7),false,(140259/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[17, 33, 396, 399, 26, 409],⟨areaIndex (2,3,7),true,(66069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[18, 34, 397, 400, 15, 14],⟨areaIndex (2,5,7),false,(283823/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[19, 35, 398, 401, 25, 48],⟨areaIndex (3,7,9),true,(56667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[20, 36, 399, 402, 21, 22],⟨areaIndex (5,7,9),false,(238819/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[62, 394, 397, 403, 412, 36, 12],⟨areaIndex (2,7,9),true,(5999/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[23, 391, 20, 400, 22, 25],⟨areaIndex (3,4,8),false,(460023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[24, 392, 21, 401, 24],⟨areaIndex (3,8,9),false,(386703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[25, 393, 22, 402, 31, 29],⟨areaIndex (4,5,8),true,(20431/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[27, 394, 24, 0, 60, 51, 434],⟨areaIndex (0,2,8),true,(31359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[5, 15, 395, 397, 28, 398],⟨areaIndex (4,8,9),false,(84217/250000)⟩⟩, .regular ⟨.polynomial 48,[1, 361, 415],⟨areaIndex (0,2,4),true,(354939/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(354939/1000000)⟩, ⟨areaIndex (4,8,9),false,(84217/250000)⟩, ⟨areaIndex (0,2,8),true,(31359/200000)⟩,
   ⟨areaIndex (4,5,8),true,(20431/200000)⟩, ⟨areaIndex (3,8,9),false,(386703/1000000)⟩, ⟨areaIndex (3,4,8),false,(460023/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(5999/62500)⟩, ⟨areaIndex (5,7,9),false,(238819/500000)⟩, ⟨areaIndex (3,7,9),true,(56667/500000)⟩,
   ⟨areaIndex (2,5,7),false,(283823/500000)⟩, ⟨areaIndex (2,3,7),true,(66069/500000)⟩, ⟨areaIndex (1,4,7),false,(140259/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 28,[42, 18, 406],⟨areaIndex (0,3,5),true,(388061/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 430, 400],⟨areaIndex (0,5,7),true,(315813/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 425, 418],⟨areaIndex (1,2,4),true,(339463/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 44, 413],⟨areaIndex (2,3,4),true,(82297/250000)⟩⟩,
   .regular ⟨.polynomial 49,[414, 12, 404],⟨areaIndex (3,4,9),true,(149667/500000)⟩⟩, .regular ⟨.polynomial 32,[411, 31, 402],⟨areaIndex (3,5,9),true,(70023/200000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 33, 403],⟨areaIndex (4,5,9),true,(4023/12500)⟩⟩, .regular ⟨.polynomial 34,[406, 404, 24],⟨areaIndex (5,7,9),true,(309371/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[453, 7, 450, 448, 360],⟨areaIndex (0,2,5),true,(97027/500000)⟩⟩, .regular ⟨.polynomial 36,[451, 23, 450, 7, 31],⟨areaIndex (0,5,9),true,(91957/500000)⟩⟩,
   .regular ⟨.polynomial 37,[455, 435, 452, 50, 362],⟨areaIndex (1,2,5),true,(93467/500000)⟩⟩, .regular ⟨.polynomial 4,[451, 6, 447, 430, 34],⟨areaIndex (0,3,9),true,(195971/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(195971/1000000)⟩, ⟨areaIndex (1,2,5),true,(93467/500000)⟩, ⟨areaIndex (0,5,9),true,(91957/500000)⟩,
   ⟨areaIndex (0,2,5),true,(97027/500000)⟩, ⟨areaIndex (5,7,9),true,(309371/1000000)⟩, ⟨areaIndex (4,5,9),true,(4023/12500)⟩,
   ⟨areaIndex (3,5,9),true,(70023/200000)⟩, ⟨areaIndex (3,4,9),true,(149667/500000)⟩, ⟨areaIndex (2,3,4),true,(82297/250000)⟩,
   ⟨areaIndex (1,2,4),true,(339463/1000000)⟩, ⟨areaIndex (0,5,7),true,(315813/1000000)⟩, ⟨areaIndex (0,3,5),true,(388061/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 5,[448, 419, 11, 422, 40],⟨areaIndex (0,3,7),true,(37877/200000)⟩⟩, .regular ⟨.polynomial 38,[53, 8, 77, 432, 36],⟨areaIndex (1,3,9),true,(152687/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 421, 434, 424, 42],⟨areaIndex (2,3,7),true,(1653/12500)⟩⟩, .regular ⟨.polynomial 39,[425, 9, 10, 422, 43],⟨areaIndex (3,7,9),true,(28417/250000)⟩⟩,
   .regular ⟨.polynomial 8,[459, 51, 450, 80, 406],⟨areaIndex (1,4,5),true,(115549/1000000)⟩⟩, .regular ⟨.polynomial 40,[52, 414, 423, 10, 46],⟨areaIndex (4,5,8),true,(51093/500000)⟩⟩,
   .regular ⟨.polynomial 10,[375, 425, 16, 428, 359],⟨areaIndex (4,5,7),true,(12147/100000)⟩⟩, .regular ⟨.polynomial 50,[438, 46, 38, 14, 23],⟨areaIndex (2,4,9),true,(105017/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 443, 424, 463, 449, 84, 31],⟨areaIndex (0,3,8),true,(165821/1000000)⟩⟩, .regular ⟨.polynomial 42,[441, 421, 435, 431, 440, 2, 50],⟨areaIndex (2,4,7),true,(20813/200000)⟩⟩,
   .regular ⟨.polynomial 43,[441, 445, 8, 438, 449, 431, 23],⟨areaIndex (1,2,3),true,(144851/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 40, 21, 42, 39, 420, 32],⟨areaIndex (0,8,9),true,(134233/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(134233/1000000)⟩, ⟨areaIndex (1,2,3),true,(144851/1000000)⟩, ⟨areaIndex (2,4,7),true,(20813/200000)⟩,
   ⟨areaIndex (0,3,8),true,(165821/1000000)⟩, ⟨areaIndex (2,4,9),true,(105017/1000000)⟩, ⟨areaIndex (4,5,7),true,(12147/100000)⟩,
   ⟨areaIndex (4,5,8),true,(51093/500000)⟩, ⟨areaIndex (1,4,5),true,(115549/1000000)⟩, ⟨areaIndex (3,7,9),true,(28417/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1653/12500)⟩, ⟨areaIndex (1,3,9),true,(152687/1000000)⟩, ⟨areaIndex (0,3,7),true,(37877/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[386, 0, 51],⟨areaIndex (0,4,9),true,(183031/500000)⟩⟩, .regular ⟨.polynomial 16,[10, 3, 435],⟨areaIndex (2,3,4),true,(65861/200000)⟩⟩,
   .regular ⟨.polynomial 46,[442, 441, 8],⟨areaIndex (2,4,5),true,(144093/500000)⟩⟩, .regular ⟨.polynomial 17,[437, 434, 8],⟨areaIndex (3,4,5),true,(30747/100000)⟩⟩,
   .regular ⟨.polynomial 18,[438, 12, 428],⟨areaIndex (3,4,9),true,(74917/250000)⟩⟩, .regular ⟨.polynomial 47,[11, 56, 426],⟨areaIndex (4,5,9),true,(321871/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(279133/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(580469/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(572667/1000000)⟩⟩, .regular ⟨.polynomial 22,[27],⟨areaIndex (3,4,5),false,(265011/500000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [443, 3] ⟨areaIndex (4,8,9),true,(25349/200000)⟩, .support 52 ⟨areaIndex (3,4,9), areaIndex (3,4,8), areaIndex (3,8,9), (1023/1000)⟩ [6, 40] ⟨areaIndex (3,8,9),true,(164913/1000000)⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(164913/1000000)⟩, ⟨areaIndex (4,8,9),true,(25349/200000)⟩, ⟨areaIndex (3,4,5),false,(265011/500000)⟩,
   ⟨areaIndex (3,5,9),false,(572667/1000000)⟩, ⟨areaIndex (4,5,9),false,(580469/1000000)⟩, ⟨areaIndex (3,4,9),false,(279133/500000)⟩,
   ⟨areaIndex (4,5,9),true,(321871/1000000)⟩, ⟨areaIndex (3,4,9),true,(74917/250000)⟩, ⟨areaIndex (3,4,5),true,(30747/100000)⟩,
   ⟨areaIndex (2,4,5),true,(144093/500000)⟩, ⟨areaIndex (2,3,4),true,(65861/200000)⟩, ⟨areaIndex (0,4,9),true,(183031/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,5),false,(69253/100000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,4,5),false,(134139/200000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(355907/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[429, 449, 396, 26, 391, 71],⟨areaIndex (0,1,7),false,(269963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[55, 441, 469, 402, 485, 37, 53],⟨areaIndex (1,2,8),true,(153979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[56, 442, 470, 403, 485, 105, 53],⟨areaIndex (1,3,8),true,(64537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[423, 451, 465, 0, 469, 461, 22],⟨areaIndex (2,8,9),true,(24117/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[54, 444, 150, 466, 485, 477, 41],⟨areaIndex (0,5,8),true,(64967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 26, 459, 460, 50, 444, 36],⟨areaIndex (7,8,9),true,(123457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 26, 452, 455, 485, 45, 36],⟨areaIndex (0,2,7),true,(117603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[12, 27, 453, 456, 436, 480],⟨areaIndex (0,4,7),false,(6683/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[13, 28, 454, 457, 35, 22, 37],⟨areaIndex (0,7,9),true,(218637/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(218637/1000000)⟩, ⟨areaIndex (0,4,7),false,(6683/12500)⟩, ⟨areaIndex (0,2,7),true,(117603/500000)⟩,
   ⟨areaIndex (7,8,9),true,(123457/1000000)⟩, ⟨areaIndex (0,5,8),true,(64967/500000)⟩, ⟨areaIndex (2,8,9),true,(24117/250000)⟩,
   ⟨areaIndex (1,3,8),true,(64537/250000)⟩, ⟨areaIndex (1,2,8),true,(153979/1000000)⟩, ⟨areaIndex (0,1,7),false,(269963/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(355907/500000)⟩, ⟨areaIndex (2,4,5),false,(134139/200000)⟩, ⟨areaIndex (2,3,5),false,(69253/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[14, 29, 455, 458, 25, 45, 37],⟨areaIndex (1,2,7),true,(93191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[15, 30, 456, 459, 113, 474],⟨areaIndex (1,3,7),true,(51601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[16, 31, 457, 460, 431, 33],⟨areaIndex (1,4,7),false,(560193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[17, 32, 458, 461, 25, 471],⟨areaIndex (2,3,7),true,(66297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[18, 33, 459, 462, 15, 14],⟨areaIndex (2,5,7),false,(113437/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[19, 34, 460, 463, 24, 47],⟨areaIndex (3,7,9),true,(114013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[20, 35, 461, 464, 21, 22],⟨areaIndex (5,7,9),false,(47683/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[60, 456, 459, 465, 474, 35, 12],⟨areaIndex (2,7,9),true,(9613/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[23, 453, 20, 462, 22, 25],⟨areaIndex (3,4,8),false,(28717/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[24, 454, 21, 463, 24],⟨areaIndex (3,8,9),false,(386667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[25, 455, 22, 464, 30, 28],⟨areaIndex (4,5,8),true,(102203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[27, 456, 24, 0, 59, 50, 496],⟨areaIndex (0,2,8),true,(157031/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(157031/1000000)⟩, ⟨areaIndex (4,5,8),true,(102203/1000000)⟩, ⟨areaIndex (3,8,9),false,(386667/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(28717/62500)⟩, ⟨areaIndex (2,7,9),true,(9613/100000)⟩, ⟨areaIndex (5,7,9),false,(47683/100000)⟩,
   ⟨areaIndex (3,7,9),true,(114013/1000000)⟩, ⟨areaIndex (2,5,7),false,(113437/200000)⟩, ⟨areaIndex (2,3,7),true,(66297/500000)⟩,
   ⟨areaIndex (1,4,7),false,(560193/1000000)⟩, ⟨areaIndex (1,3,7),true,(51601/250000)⟩, ⟨areaIndex (1,2,7),true,(93191/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[5, 15, 457, 459, 28, 460],⟨areaIndex (4,8,9),false,(10497/31250)⟩⟩, .regular ⟨.polynomial 48,[1, 423, 477],⟨areaIndex (0,2,4),true,(14207/40000)⟩⟩,
   .regular ⟨.polynomial 28,[41, 18, 468],⟨areaIndex (0,3,5),true,(77751/200000)⟩⟩, .regular ⟨.polynomial 29,[19, 492, 462],⟨areaIndex (0,5,7),true,(157967/500000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 487, 480],⟨areaIndex (1,2,4),true,(339979/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 43, 475],⟨areaIndex (2,3,4),true,(329659/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[476, 12, 466],⟨areaIndex (3,4,9),true,(300013/1000000)⟩⟩, .regular ⟨.polynomial 32,[473, 31, 464],⟨areaIndex (3,5,9),true,(350913/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 33, 465],⟨areaIndex (4,5,9),true,(80487/250000)⟩⟩, .regular ⟨.polynomial 34,[468, 466, 24],⟨areaIndex (5,7,9),true,(309457/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[515, 7, 512, 510, 422],⟨areaIndex (0,2,5),true,(38853/200000)⟩⟩, .regular ⟨.polynomial 36,[513, 23, 512, 7, 31],⟨areaIndex (0,5,9),true,(36831/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(36831/200000)⟩, ⟨areaIndex (0,2,5),true,(38853/200000)⟩, ⟨areaIndex (5,7,9),true,(309457/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(80487/250000)⟩, ⟨areaIndex (3,5,9),true,(350913/1000000)⟩, ⟨areaIndex (3,4,9),true,(300013/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(329659/1000000)⟩, ⟨areaIndex (1,2,4),true,(339979/1000000)⟩, ⟨areaIndex (0,5,7),true,(157967/500000)⟩,
   ⟨areaIndex (0,3,5),true,(77751/200000)⟩, ⟨areaIndex (0,2,4),true,(14207/40000)⟩, ⟨areaIndex (4,8,9),false,(10497/31250)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 37,[517, 497, 514, 49, 424],⟨areaIndex (1,2,5),true,(187191/1000000)⟩⟩, .regular ⟨.polynomial 4,[513, 6, 509, 492, 34],⟨areaIndex (0,3,9),true,(196227/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[510, 481, 11, 484, 40],⟨areaIndex (0,3,7),true,(5937/31250)⟩⟩, .regular ⟨.polynomial 38,[52, 8, 139, 494, 36],⟨areaIndex (1,3,9),true,(30639/200000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 483, 496, 486, 42],⟨areaIndex (2,3,7),true,(8291/62500)⟩⟩, .regular ⟨.polynomial 39,[487, 9, 10, 484, 43],⟨areaIndex (3,7,9),true,(57107/500000)⟩⟩,
   .regular ⟨.polynomial 8,[521, 50, 512, 142, 468],⟨areaIndex (1,4,5),true,(57777/500000)⟩⟩, .regular ⟨.polynomial 40,[51, 476, 485, 10, 46],⟨areaIndex (4,5,8),true,(12777/125000)⟩⟩,
   .regular ⟨.polynomial 10,[437, 487, 16, 490, 421],⟨areaIndex (4,5,7),true,(60747/500000)⟩⟩, .regular ⟨.polynomial 50,[500, 46, 38, 14, 23],⟨areaIndex (2,4,9),true,(105333/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 505, 486, 525, 511, 146, 31],⟨areaIndex (0,3,8),true,(16617/100000)⟩⟩, .regular ⟨.polynomial 42,[503, 483, 497, 493, 502, 2, 50],⟨areaIndex (2,4,7),true,(4163/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(4163/40000)⟩, ⟨areaIndex (0,3,8),true,(16617/100000)⟩, ⟨areaIndex (2,4,9),true,(105333/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(60747/500000)⟩, ⟨areaIndex (4,5,8),true,(12777/125000)⟩, ⟨areaIndex (1,4,5),true,(57777/500000)⟩,
   ⟨areaIndex (3,7,9),true,(57107/500000)⟩, ⟨areaIndex (2,3,7),true,(8291/62500)⟩, ⟨areaIndex (1,3,9),true,(30639/200000)⟩,
   ⟨areaIndex (0,3,7),true,(5937/31250)⟩, ⟨areaIndex (0,3,9),true,(196227/1000000)⟩, ⟨areaIndex (1,2,5),true,(187191/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 43,[503, 507, 8, 500, 511, 493, 23],⟨areaIndex (1,2,3),true,(2272/15625)⟩⟩, .regular ⟨.polynomial 44,[14, 40, 21, 42, 39, 482, 32],⟨areaIndex (0,8,9),true,(26917/200000)⟩⟩,
   .regular ⟨.polynomial 45,[448, 0, 51],⟨areaIndex (0,4,9),true,(183237/500000)⟩⟩, .regular ⟨.polynomial 16,[10, 3, 497],⟨areaIndex (2,3,4),true,(329731/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[504, 503, 8],⟨areaIndex (2,4,5),true,(36027/125000)⟩⟩, .regular ⟨.polynomial 17,[499, 496, 8],⟨areaIndex (3,4,5),true,(153747/500000)⟩⟩,
   .regular ⟨.polynomial 18,[500, 12, 490],⟨areaIndex (3,4,9),true,(150107/500000)⟩⟩, .regular ⟨.polynomial 47,[11, 56, 488],⟨areaIndex (4,5,9),true,(321961/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(17443/31250)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(579923/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(572643/1000000)⟩⟩, .regular ⟨.polynomial 22,[27],⟨areaIndex (3,4,5),false,(66153/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(66153/125000)⟩, ⟨areaIndex (3,5,9),false,(572643/1000000)⟩, ⟨areaIndex (4,5,9),false,(579923/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(17443/31250)⟩, ⟨areaIndex (4,5,9),true,(321961/1000000)⟩, ⟨areaIndex (3,4,9),true,(150107/500000)⟩,
   ⟨areaIndex (3,4,5),true,(153747/500000)⟩, ⟨areaIndex (2,4,5),true,(36027/125000)⟩, ⟨areaIndex (2,3,4),true,(329731/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(183237/500000)⟩, ⟨areaIndex (0,8,9),true,(26917/200000)⟩, ⟨areaIndex (1,2,3),true,(2272/15625)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [505, 3] ⟨areaIndex (4,8,9),true,(12677/100000)⟩, .support 52 ⟨areaIndex (3,4,9), areaIndex (3,4,8), areaIndex (3,8,9), (1023/1000)⟩ [6, 40] ⟨areaIndex (3,8,9),true,(1323/8000)⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,5),false,(346253/500000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,4,5),false,(670269/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(88973/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[491, 511, 458, 26, 453, 133],⟨areaIndex (0,1,7),false,(53991/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[55, 503, 531, 464, 547, 37, 53],⟨areaIndex (1,2,8),true,(77163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[56, 504, 532, 465, 547, 167, 53],⟨areaIndex (1,3,8),true,(258409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[485, 513, 527, 0, 531, 523, 22],⟨areaIndex (2,8,9),true,(96563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[54, 506, 212, 528, 547, 539, 41],⟨areaIndex (0,5,8),true,(13001/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 26, 521, 522, 50, 506, 36],⟨areaIndex (7,8,9),true,(12351/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[11, 26, 514, 517, 547, 45, 36],⟨areaIndex (0,2,7),true,(235437/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(235437/1000000)⟩, ⟨areaIndex (7,8,9),true,(12351/100000)⟩, ⟨areaIndex (0,5,8),true,(13001/100000)⟩,
   ⟨areaIndex (2,8,9),true,(96563/1000000)⟩, ⟨areaIndex (1,3,8),true,(258409/1000000)⟩, ⟨areaIndex (1,2,8),true,(77163/500000)⟩,
   ⟨areaIndex (0,1,7),false,(53991/200000)⟩, ⟨areaIndex (2,3,4),false,(88973/125000)⟩, ⟨areaIndex (2,4,5),false,(670269/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(346253/500000)⟩, ⟨areaIndex (3,8,9),true,(1323/8000)⟩, ⟨areaIndex (4,8,9),true,(12677/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[12, 27, 515, 518, 498, 542],⟨areaIndex (0,4,7),false,(267083/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[13, 28, 516, 519, 498, 497],⟨areaIndex (0,5,7),false,(131489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[14, 29, 517, 520, 36, 23, 38],⟨areaIndex (0,7,9),true,(43793/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[15, 30, 518, 521, 26, 46, 38],⟨areaIndex (1,2,7),true,(93471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[16, 31, 519, 522, 176, 537],⟨areaIndex (1,3,7),true,(41343/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[17, 32, 520, 523, 494, 34],⟨areaIndex (1,4,7),false,(559689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[18, 33, 521, 524, 26, 534],⟨areaIndex (2,3,7),true,(132869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[19, 34, 522, 525, 16, 15],⟨areaIndex (2,5,7),false,(113381/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[20, 35, 523, 526, 25, 48],⟨areaIndex (3,7,9),true,(114421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[21, 36, 524, 527, 22, 23],⟨areaIndex (5,7,9),false,(476343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[61, 519, 522, 528, 537, 36, 13],⟨areaIndex (2,7,9),true,(96217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[24, 516, 21, 525, 563, 561, 560],⟨areaIndex (0,1,8),true,(20489/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(20489/200000)⟩, ⟨areaIndex (2,7,9),true,(96217/1000000)⟩, ⟨areaIndex (5,7,9),false,(476343/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(114421/1000000)⟩, ⟨areaIndex (2,5,7),false,(113381/200000)⟩, ⟨areaIndex (2,3,7),true,(132869/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(559689/1000000)⟩, ⟨areaIndex (1,3,7),true,(41343/200000)⟩, ⟨areaIndex (1,2,7),true,(93471/500000)⟩,
   ⟨areaIndex (0,7,9),true,(43793/200000)⟩, ⟨areaIndex (0,5,7),false,(131489/200000)⟩, ⟨areaIndex (0,4,7),false,(267083/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[25, 517, 22, 526, 24, 27],⟨areaIndex (3,4,8),false,(91833/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[26, 518, 23, 527, 26],⟨areaIndex (3,8,9),false,(386643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[27, 519, 24, 528, 32, 30],⟨areaIndex (4,5,8),true,(51113/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[29, 520, 26, 0, 61, 52, 560],⟨areaIndex (0,2,8),true,(7859/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[6, 17, 521, 523, 30, 524],⟨areaIndex (4,8,9),false,(335321/1000000)⟩⟩, .support 53 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [189, 32] ⟨areaIndex (1,4,9),true,(80043/200000)⟩,
   .regular ⟨.polynomial 48,[2, 488, 542],⟨areaIndex (0,2,4),true,(88831/250000)⟩⟩, .regular ⟨.polynomial 28,[44, 21, 533],⟨areaIndex (0,3,5),true,(19459/50000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 557, 527],⟨areaIndex (0,5,7),true,(31601/100000)⟩⟩, .regular ⟨.polynomial 30,[26, 552, 545],⟨areaIndex (1,2,4),true,(170163/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 46, 540],⟨areaIndex (2,3,4),true,(41243/125000)⟩⟩, .regular ⟨.polynomial 49,[541, 14, 531],⟨areaIndex (3,4,9),true,(300421/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(300421/1000000)⟩, ⟨areaIndex (2,3,4),true,(41243/125000)⟩, ⟨areaIndex (1,2,4),true,(170163/500000)⟩,
   ⟨areaIndex (0,5,7),true,(31601/100000)⟩, ⟨areaIndex (0,3,5),true,(19459/50000)⟩, ⟨areaIndex (0,2,4),true,(88831/250000)⟩,
   ⟨areaIndex (1,4,9),true,(80043/200000)⟩, ⟨areaIndex (4,8,9),false,(335321/1000000)⟩, ⟨areaIndex (0,2,8),true,(7859/50000)⟩,
   ⟨areaIndex (4,5,8),true,(51113/500000)⟩, ⟨areaIndex (3,8,9),false,(386643/1000000)⟩, ⟨areaIndex (3,4,8),false,(91833/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 32,[538, 34, 529],⟨areaIndex (3,5,9),true,(2811/8000)⟩⟩, .regular ⟨.polynomial 33,[10, 36, 530],⟨areaIndex (4,5,9),true,(80499/250000)⟩⟩,
   .regular ⟨.polynomial 34,[533, 531, 27],⟨areaIndex (5,7,9),true,(30951/100000)⟩⟩, .regular ⟨.polynomial 35,[580, 7, 577, 575, 487],⟨areaIndex (0,2,5),true,(97197/500000)⟩⟩,
   .regular ⟨.polynomial 36,[578, 25, 577, 7, 34],⟨areaIndex (0,5,9),true,(184299/1000000)⟩⟩, .regular ⟨.polynomial 37,[582, 562, 579, 52, 489],⟨areaIndex (1,2,5),true,(1171/6250)⟩⟩,
   .regular ⟨.polynomial 4,[578, 6, 574, 557, 37],⟨areaIndex (0,3,9),true,(196379/1000000)⟩⟩, .regular ⟨.polynomial 5,[575, 546, 11, 549, 43],⟨areaIndex (0,3,7),true,(95173/500000)⟩⟩,
   .regular ⟨.polynomial 38,[55, 8, 204, 559, 39],⟨areaIndex (1,3,9),true,(153519/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 548, 561, 551, 45],⟨areaIndex (2,3,7),true,(132907/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[552, 9, 10, 549, 46],⟨areaIndex (3,7,9),true,(114539/1000000)⟩⟩, .regular ⟨.polynomial 8,[586, 53, 577, 207, 533],⟨areaIndex (1,4,5),true,(115557/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(115557/1000000)⟩, ⟨areaIndex (3,7,9),true,(114539/1000000)⟩, ⟨areaIndex (2,3,7),true,(132907/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(153519/1000000)⟩, ⟨areaIndex (0,3,7),true,(95173/500000)⟩, ⟨areaIndex (0,3,9),true,(196379/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(1171/6250)⟩, ⟨areaIndex (0,5,9),true,(184299/1000000)⟩, ⟨areaIndex (0,2,5),true,(97197/500000)⟩,
   ⟨areaIndex (5,7,9),true,(30951/100000)⟩, ⟨areaIndex (4,5,9),true,(80499/250000)⟩, ⟨areaIndex (3,5,9),true,(2811/8000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 40,[54, 541, 550, 10, 49],⟨areaIndex (4,5,8),true,(12779/125000)⟩⟩, .regular ⟨.polynomial 10,[502, 552, 16, 555, 486],⟨areaIndex (4,5,7),true,(121509/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[565, 49, 41, 14, 24],⟨areaIndex (2,4,9),true,(105521/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 570, 551, 590, 576, 211, 33],⟨areaIndex (0,3,8),true,(166379/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[568, 548, 562, 558, 567, 2, 53],⟨areaIndex (2,4,7),true,(52041/500000)⟩⟩, .regular ⟨.polynomial 43,[568, 572, 8, 565, 576, 558, 24],⟨areaIndex (1,2,3),true,(583/4000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 43, 21, 45, 42, 547, 34],⟨areaIndex (0,8,9),true,(67401/500000)⟩⟩, .regular ⟨.polynomial 45,[513, 0, 54],⟨areaIndex (0,4,9),true,(91679/250000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 3, 562],⟨areaIndex (2,3,4),true,(329989/1000000)⟩⟩, .regular ⟨.polynomial 46,[569, 568, 8],⟨areaIndex (2,4,5),true,(36029/125000)⟩⟩,
   .regular ⟨.polynomial 17,[564, 561, 8],⟨areaIndex (3,4,5),true,(307509/1000000)⟩⟩, .regular ⟨.polynomial 18,[565, 12, 555],⟨areaIndex (3,4,9),true,(300539/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(300539/1000000)⟩, ⟨areaIndex (3,4,5),true,(307509/1000000)⟩, ⟨areaIndex (2,4,5),true,(36029/125000)⟩,
   ⟨areaIndex (2,3,4),true,(329989/1000000)⟩, ⟨areaIndex (0,4,9),true,(91679/250000)⟩, ⟨areaIndex (0,8,9),true,(67401/500000)⟩,
   ⟨areaIndex (1,2,3),true,(583/4000)⟩, ⟨areaIndex (2,4,7),true,(52041/500000)⟩, ⟨areaIndex (0,3,8),true,(166379/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(105521/1000000)⟩, ⟨areaIndex (4,5,7),true,(121509/1000000)⟩, ⟨areaIndex (4,5,8),true,(12779/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 47,[11, 59, 553],⟨areaIndex (4,5,9),true,(161001/500000)⟩⟩, .regular ⟨.polynomial 21,[0],⟨areaIndex (3,4,9),false,(111627/200000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(289799/500000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(143157/250000)⟩⟩,
   .regular ⟨.polynomial 22,[27],⟨areaIndex (3,4,5),false,(264381/500000)⟩⟩, .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [570, 3] ⟨areaIndex (4,8,9),true,(126781/1000000)⟩,
   .support 52 ⟨areaIndex (3,4,9), areaIndex (3,4,8), areaIndex (3,8,9), (1023/1000)⟩ [6, 41] ⟨areaIndex (3,8,9),true,(41411/250000)⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,3,5),false,(692491/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (2,4,5),false,(670011/1000000)⟩⟩, .regular ⟨.polynomial 26,[11],⟨areaIndex (2,3,4),false,(88971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[556, 576, 523, 26, 518, 198],⟨areaIndex (0,1,7),false,(5399/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[58, 568, 596, 529, 612, 37, 55],⟨areaIndex (1,2,8),true,(154551/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(154551/1000000)⟩, ⟨areaIndex (0,1,7),false,(5399/20000)⟩, ⟨areaIndex (2,3,4),false,(88971/125000)⟩,
   ⟨areaIndex (2,4,5),false,(670011/1000000)⟩, ⟨areaIndex (2,3,5),false,(692491/1000000)⟩, ⟨areaIndex (3,8,9),true,(41411/250000)⟩,
   ⟨areaIndex (4,8,9),true,(126781/1000000)⟩, ⟨areaIndex (3,4,5),false,(264381/500000)⟩, ⟨areaIndex (3,5,9),false,(143157/250000)⟩,
   ⟨areaIndex (4,5,9),false,(289799/500000)⟩, ⟨areaIndex (3,4,9),false,(111627/200000)⟩, ⟨areaIndex (4,5,9),true,(161001/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[59, 569, 597, 530, 612, 232, 55],⟨areaIndex (1,3,8),true,(51713/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[59, 568, 598, 63, 609, 589, 27],⟨areaIndex (2,3,8),true,(38209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[551, 579, 593, 1, 597, 589, 23],⟨areaIndex (2,8,9),true,(4831/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[57, 572, 278, 594, 613, 605, 42],⟨areaIndex (0,5,8),true,(16257/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[7, 27, 587, 588, 53, 572, 37],⟨areaIndex (7,8,9),true,(123543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[12, 27, 580, 583, 613, 46, 37],⟨areaIndex (0,2,7),true,(117789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[13, 28, 581, 584, 564, 608],⟨areaIndex (0,4,7),false,(533891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[14, 29, 582, 585, 564, 563],⟨areaIndex (0,5,7),false,(657251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[15, 30, 583, 586, 37, 24, 39],⟨areaIndex (0,7,9),true,(109579/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[16, 31, 584, 587, 27, 47, 39],⟨areaIndex (1,2,7),true,(18729/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[17, 32, 585, 588, 242, 603],⟨areaIndex (1,3,7),true,(41379/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[18, 33, 586, 589, 560, 35],⟨areaIndex (1,4,7),false,(139849/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(139849/250000)⟩, ⟨areaIndex (1,3,7),true,(41379/200000)⟩, ⟨areaIndex (1,2,7),true,(18729/100000)⟩,
   ⟨areaIndex (0,7,9),true,(109579/500000)⟩, ⟨areaIndex (0,5,7),false,(657251/1000000)⟩, ⟨areaIndex (0,4,7),false,(533891/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(117789/500000)⟩, ⟨areaIndex (7,8,9),true,(123543/1000000)⟩, ⟨areaIndex (0,5,8),true,(16257/125000)⟩,
   ⟨areaIndex (2,8,9),true,(4831/50000)⟩, ⟨areaIndex (2,3,8),true,(38209/200000)⟩, ⟨areaIndex (1,3,8),true,(51713/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[19, 34, 587, 590, 560, 558],⟨areaIndex (1,5,7),false,(740387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[20, 35, 588, 591, 40, 55, 603],⟨areaIndex (1,7,9),true,(20763/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[21, 36, 589, 592, 29, 602],⟨areaIndex (2,3,7),true,(133031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[22, 37, 590, 593, 19, 18],⟨areaIndex (2,5,7),false,(566741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[23, 38, 591, 594, 28, 51],⟨areaIndex (3,7,9),true,(5733/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[24, 39, 592, 595, 25, 26],⟨areaIndex (5,7,9),false,(59507/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[65, 587, 590, 596, 605, 39, 15],⟨areaIndex (2,7,9),true,(96269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[29, 587, 2, 597, 17, 603, 16],⟨areaIndex (2,7,8),true,(5497/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[28, 585, 25, 594, 613, 610],⟨areaIndex (1,5,8),true,(111339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[29, 586, 26, 595, 25, 608],⟨areaIndex (2,3,8),false,(226227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[30, 587, 27, 596, 29, 32],⟨areaIndex (3,4,8),false,(458993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[31, 588, 28, 597, 31],⟨areaIndex (3,8,9),false,(96657/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(96657/250000)⟩, ⟨areaIndex (3,4,8),false,(458993/1000000)⟩, ⟨areaIndex (2,3,8),false,(226227/500000)⟩,
   ⟨areaIndex (1,5,8),true,(111339/1000000)⟩, ⟨areaIndex (2,7,8),true,(5497/50000)⟩, ⟨areaIndex (2,7,9),true,(96269/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(59507/125000)⟩, ⟨areaIndex (3,7,9),true,(5733/50000)⟩, ⟨areaIndex (2,5,7),false,(566741/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(133031/1000000)⟩, ⟨areaIndex (1,7,9),true,(20763/100000)⟩, ⟨areaIndex (1,5,7),false,(740387/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[32, 589, 29, 598, 37, 35],⟨areaIndex (4,5,8),true,(51119/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[34, 590, 31, 0, 66, 57, 630],⟨areaIndex (0,2,8),true,(15727/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[8, 21, 591, 593, 35, 594],⟨areaIndex (4,8,9),false,(5234/15625)⟩⟩, .support 53 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [259, 37] ⟨areaIndex (1,4,9),true,(400237/1000000)⟩,
   .regular ⟨.polynomial 48,[2, 558, 612],⟨areaIndex (0,2,4),true,(177707/500000)⟩⟩, .regular ⟨.polynomial 28,[49, 25, 603],⟨areaIndex (0,3,5),true,(77887/200000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 627, 599],⟨areaIndex (0,4,8),false,(347891/1000000)⟩⟩, .regular ⟨.polynomial 29,[27, 628, 598],⟨areaIndex (0,5,7),true,(39507/125000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 629, 599],⟨areaIndex (0,5,8),false,(471251/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 624, 617],⟨areaIndex (1,2,4),true,(340551/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 309, 601],⟨areaIndex (1,5,7),true,(309749/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 54, 613],⟨areaIndex (2,3,4),true,(330113/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(330113/1000000)⟩, ⟨areaIndex (1,5,7),true,(309749/1000000)⟩, ⟨areaIndex (1,2,4),true,(340551/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(471251/1000000)⟩, ⟨areaIndex (0,5,7),true,(39507/125000)⟩, ⟨areaIndex (0,4,8),false,(347891/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(77887/200000)⟩, ⟨areaIndex (0,2,4),true,(177707/500000)⟩, ⟨areaIndex (1,4,9),true,(400237/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(5234/15625)⟩, ⟨areaIndex (0,2,8),true,(15727/100000)⟩, ⟨areaIndex (4,5,8),true,(51119/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 56,[619, 16, 603],⟨areaIndex (2,5,7),true,(14797/50000)⟩⟩, .regular ⟨.polynomial 56,[21, 17, 604],⟨areaIndex (2,5,8),false,(363801/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 610, 607],⟨areaIndex (3,4,7),false,(272993/1000000)⟩⟩, .regular ⟨.polynomial 49,[617, 22, 607],⟨areaIndex (3,4,9),true,(15033/50000)⟩⟩,
   .regular ⟨.polynomial 32,[614, 45, 605],⟨areaIndex (3,5,9),true,(87911/250000)⟩⟩, .regular ⟨.polynomial 33,[16, 47, 606],⟨areaIndex (4,5,9),true,(322019/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[609, 607, 37],⟨areaIndex (5,7,9),true,(309543/1000000)⟩⟩, .regular ⟨.polynomial 35,[656, 13, 653, 651, 563],⟨areaIndex (0,2,5),true,(194471/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[564, 599, 655, 73, 648],⟨areaIndex (0,1,9),false,(89541/250000)⟩⟩, .regular ⟨.polynomial 36,[655, 36, 654, 13, 46],⟨areaIndex (0,5,9),true,(36877/200000)⟩⟩,
   .regular ⟨.polynomial 37,[659, 639, 656, 64, 566],⟨areaIndex (1,2,5),true,(23433/125000)⟩⟩, .regular ⟨.polynomial 4,[655, 7, 651, 634, 49],⟨areaIndex (0,3,9),true,(196467/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(196467/1000000)⟩, ⟨areaIndex (1,2,5),true,(23433/125000)⟩, ⟨areaIndex (0,5,9),true,(36877/200000)⟩,
   ⟨areaIndex (0,1,9),false,(89541/250000)⟩, ⟨areaIndex (0,2,5),true,(194471/1000000)⟩, ⟨areaIndex (5,7,9),true,(309543/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(322019/1000000)⟩, ⟨areaIndex (3,5,9),true,(87911/250000)⟩, ⟨areaIndex (3,4,9),true,(15033/50000)⟩,
   ⟨areaIndex (3,4,7),false,(272993/1000000)⟩, ⟨areaIndex (2,5,8),false,(363801/1000000)⟩, ⟨areaIndex (2,5,7),true,(14797/50000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 5,[652, 623, 18, 626, 55],⟨areaIndex (0,3,7),true,(190557/1000000)⟩⟩, .regular ⟨.polynomial 38,[67, 9, 281, 636, 51],⟨areaIndex (1,3,9),true,(38429/250000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 625, 638, 628, 57],⟨areaIndex (2,3,7),true,(33263/250000)⟩⟩, .regular ⟨.polynomial 39,[629, 10, 11, 626, 58],⟨areaIndex (3,7,9),true,(14341/125000)⟩⟩,
   .regular ⟨.polynomial 8,[663, 65, 654, 284, 610],⟨areaIndex (1,4,5),true,(115559/1000000)⟩⟩, .regular ⟨.polynomial 40,[66, 618, 627, 11, 61],⟨areaIndex (4,5,8),true,(102241/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[579, 629, 22, 632, 563],⟨areaIndex (4,5,7),true,(121519/1000000)⟩⟩, .regular ⟨.polynomial 50,[642, 61, 52, 15, 31],⟨areaIndex (2,4,9),true,(3301/31250)⟩⟩,
   .regular ⟨.polynomial 41,[7, 647, 628, 667, 653, 288, 44],⟨areaIndex (0,3,8),true,(83251/500000)⟩⟩, .regular ⟨.polynomial 59,[612, 35, 17, 31, 9, 641, 661],⟨areaIndex (2,8,9),false,(95869/200000)⟩⟩,
   .regular ⟨.polynomial 42,[646, 626, 640, 636, 645, 3, 66],⟨areaIndex (2,4,7),true,(52043/500000)⟩⟩, .regular ⟨.polynomial 43,[646, 650, 9, 643, 654, 636, 32],⟨areaIndex (1,2,3),true,(29191/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(29191/200000)⟩, ⟨areaIndex (2,4,7),true,(52043/500000)⟩, ⟨areaIndex (2,8,9),false,(95869/200000)⟩,
   ⟨areaIndex (0,3,8),true,(83251/500000)⟩, ⟨areaIndex (2,4,9),true,(3301/31250)⟩, ⟨areaIndex (4,5,7),true,(121519/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102241/1000000)⟩, ⟨areaIndex (1,4,5),true,(115559/1000000)⟩, ⟨areaIndex (3,7,9),true,(14341/125000)⟩,
   ⟨areaIndex (2,3,7),true,(33263/250000)⟩, ⟨areaIndex (1,3,9),true,(38429/250000)⟩, ⟨areaIndex (0,3,7),true,(190557/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 44,[16, 55, 28, 57, 54, 625, 44],⟨areaIndex (0,8,9),true,(33733/250000)⟩⟩, .regular ⟨.polynomial 60,[665, 616, 71],⟨areaIndex (0,3,9),false,(46517/62500)⟩⟩,
   .regular ⟨.polynomial 61,[5, 58, 636],⟨areaIndex (0,3,5),true,(194779/500000)⟩⟩, .regular ⟨.polynomial 45,[593, 2, 69],⟨areaIndex (0,4,9),true,(366857/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 5, 642],⟨areaIndex (2,3,4),true,(165069/500000)⟩⟩, .regular ⟨.polynomial 46,[649, 648, 11],⟨areaIndex (2,4,5),true,(288241/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[644, 641, 11],⟨areaIndex (3,4,5),true,(307519/1000000)⟩⟩, .regular ⟨.polynomial 18,[645, 15, 635],⟨areaIndex (3,4,9),true,(37591/125000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 74, 633],⟨areaIndex (4,5,9),true,(161011/500000)⟩⟩, .regular ⟨.polynomial 62,[3],⟨areaIndex (2,4,9),false,(711759/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[1],⟨areaIndex (2,5,9),false,(338989/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (3,4,9),false,(111623/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(111623/200000)⟩, ⟨areaIndex (2,5,9),false,(338989/500000)⟩, ⟨areaIndex (2,4,9),false,(711759/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(161011/500000)⟩, ⟨areaIndex (3,4,9),true,(37591/125000)⟩, ⟨areaIndex (3,4,5),true,(307519/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(288241/1000000)⟩, ⟨areaIndex (2,3,4),true,(165069/500000)⟩, ⟨areaIndex (0,4,9),true,(366857/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(194779/500000)⟩, ⟨areaIndex (0,3,9),false,(46517/62500)⟩, ⟨areaIndex (0,8,9),true,(33733/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(579409/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(286309/500000)⟩⟩,
   .regular ⟨.polynomial 22,[33],⟨areaIndex (3,4,5),false,(528493/1000000)⟩⟩, .support 24 ⟨areaIndex (3,4,8), areaIndex (3,4,9), areaIndex (4,8,9), (1023/1000)⟩ [652, 3] ⟨areaIndex (4,8,9),true,(63393/500000)⟩,
   .support 52 ⟨areaIndex (3,4,9), areaIndex (3,4,8), areaIndex (3,8,9), (1023/1000)⟩ [8, 53] ⟨areaIndex (3,8,9),true,(165799/1000000)⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,3,5),false,(692481/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13],⟨areaIndex (2,4,5),false,(334931/500000)⟩⟩, .regular ⟨.polynomial 26,[13],⟨areaIndex (2,3,4),false,(711759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[638, 658, 605, 31, 600, 280],⟨areaIndex (0,1,7),false,(269947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[639, 659, 606, 32, 18, 6],⟨areaIndex (3,5,7),false,(246643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,8, false⟩,[640, 660, 607, 33, 25, 59],⟨areaIndex (3,7,8),false,(233033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[641, 660, 613, 26, 603, 283],⟨areaIndex (0,1,8),false,(40643/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(40643/200000)⟩, ⟨areaIndex (3,7,8),false,(233033/1000000)⟩, ⟨areaIndex (3,5,7),false,(246643/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(269947/1000000)⟩, ⟨areaIndex (2,3,4),false,(711759/1000000)⟩, ⟨areaIndex (2,4,5),false,(334931/500000)⟩,
   ⟨areaIndex (2,3,5),false,(692481/1000000)⟩, ⟨areaIndex (3,8,9),true,(165799/1000000)⟩, ⟨areaIndex (4,8,9),true,(63393/500000)⟩,
   ⟨areaIndex (3,4,5),false,(528493/1000000)⟩, ⟨areaIndex (3,5,9),false,(286309/500000)⟩, ⟨areaIndex (4,5,9),false,(579409/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[77, 653, 681, 614, 697, 50, 74],⟨areaIndex (1,2,8),true,(154691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[78, 654, 682, 615, 697, 317, 74],⟨areaIndex (1,3,8),true,(8083/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, false⟩,[79, 655, 683, 616, 697, 74],⟨areaIndex (1,4,8),false,(3461/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[80, 656, 684, 617, 696, 59, 73],⟨areaIndex (1,8,9),true,(169093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[80, 655, 685, 84, 698, 75],⟨areaIndex (1,5,8),false,(517701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[81, 656, 686, 85, 697, 677, 38],⟨areaIndex (2,3,8),true,(95583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[639, 667, 681, 4, 699, 28, 645],⟨areaIndex (0,8,9),false,(112483/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[640, 668, 682, 5, 686, 678, 35],⟨areaIndex (2,8,9),true,(96653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[80, 661, 367, 683, 702, 694, 60],⟨areaIndex (0,5,8),true,(130083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[13, 671, 34, 42, 655, 654],⟨areaIndex (0,2,7),false,(22863/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[14, 672, 35, 43, 647, 646],⟨areaIndex (1,2,7),false,(66253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[16, 41, 678, 679, 76, 663, 52],⟨areaIndex (7,8,9),true,(61781/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(61781/500000)⟩, ⟨areaIndex (1,2,7),false,(66253/100000)⟩, ⟨areaIndex (0,2,7),false,(22863/31250)⟩,
   ⟨areaIndex (0,5,8),true,(130083/1000000)⟩, ⟨areaIndex (2,8,9),true,(96653/1000000)⟩, ⟨areaIndex (0,8,9),false,(112483/200000)⟩,
   ⟨areaIndex (2,3,8),true,(95583/500000)⟩, ⟨areaIndex (1,5,8),false,(517701/1000000)⟩, ⟨areaIndex (1,8,9),true,(169093/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(3461/10000)⟩, ⟨areaIndex (1,3,8),true,(8083/31250)⟩, ⟨areaIndex (1,2,8),true,(154691/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[21, 41, 671, 674, 704, 67, 52],⟨areaIndex (0,2,7),true,(235661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[22, 42, 672, 675, 701, 34],⟨areaIndex (0,3,7),true,(7627/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[23, 43, 673, 676, 656, 700],⟨areaIndex (0,4,7),false,(533731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[24, 44, 674, 677, 656, 655],⟨areaIndex (0,5,7),false,(657137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[25, 45, 675, 678, 52, 36, 54],⟨areaIndex (0,7,9),true,(219273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[26, 46, 676, 679, 41, 67, 54],⟨areaIndex (1,2,7),true,(93751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[27, 47, 677, 680, 334, 695],⟨areaIndex (1,3,7),true,(207001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[28, 48, 678, 681, 652, 50],⟨areaIndex (1,4,7),false,(22369/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[29, 49, 679, 682, 652, 650],⟨areaIndex (1,5,7),false,(37013/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[30, 50, 680, 683, 55, 77, 695],⟨areaIndex (1,7,9),true,(207789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[31, 51, 681, 684, 41, 694],⟨areaIndex (2,3,7),true,(213/1600)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[32, 52, 682, 685, 29, 28],⟨areaIndex (2,5,7),false,(141661/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(141661/250000)⟩, ⟨areaIndex (2,3,7),true,(213/1600)⟩, ⟨areaIndex (1,7,9),true,(207789/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(37013/50000)⟩, ⟨areaIndex (1,4,7),false,(22369/40000)⟩, ⟨areaIndex (1,3,7),true,(207001/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93751/500000)⟩, ⟨areaIndex (0,7,9),true,(219273/1000000)⟩, ⟨areaIndex (0,5,7),false,(657137/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(533731/1000000)⟩, ⟨areaIndex (0,3,7),true,(7627/40000)⟩, ⟨areaIndex (0,2,7),true,(235661/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,3,9, true⟩,[33, 53, 683, 686, 40, 67],⟨areaIndex (3,7,9),true,(114799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,4,5, true⟩,[34, 54, 684, 687, 34],⟨areaIndex (4,5,7),false,(342493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,4,9, true⟩,[35, 55, 685, 688, 38, 41],⟨areaIndex (4,7,9),false,(305023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[36, 56, 686, 689, 37, 38],⟨areaIndex (5,7,9),false,(29743/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[89, 681, 684, 690, 724, 723, 160],⟨areaIndex (0,1,7),true,(112973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[90, 682, 685, 691, 615, 643],⟨areaIndex (0,7,8),false,(49101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,8, false⟩,[91, 683, 686, 692, 652, 705],⟨areaIndex (1,7,8),false,(145903/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,4, false⟩,[92, 684, 687, 693, 35, 699],⟨areaIndex (2,4,7),false,(202243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[93, 685, 688, 694, 703, 60, 24],⟨areaIndex (2,7,9),true,(96299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,9, true⟩,[45, 685, 8, 695, 55, 672],⟨areaIndex (0,7,9),false,(710839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,9, true⟩,[46, 686, 9, 696, 665, 663],⟨areaIndex (1,7,9),false,(142713/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,3, true⟩,[47, 687, 10, 697, 39, 706],⟨areaIndex (2,3,7),false,(459059/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(459059/1000000)⟩, ⟨areaIndex (1,7,9),false,(142713/200000)⟩, ⟨areaIndex (0,7,9),false,(710839/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(96299/1000000)⟩, ⟨areaIndex (2,4,7),false,(202243/500000)⟩, ⟨areaIndex (1,7,8),false,(145903/500000)⟩,
   ⟨areaIndex (0,7,8),false,(49101/200000)⟩, ⟨areaIndex (0,1,7),true,(112973/1000000)⟩, ⟨areaIndex (5,7,9),false,(29743/62500)⟩,
   ⟨areaIndex (4,7,9),false,(305023/1000000)⟩, ⟨areaIndex (4,5,7),false,(342493/1000000)⟩, ⟨areaIndex (3,7,9),true,(114799/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[48, 688, 11, 698, 30, 704, 28],⟨areaIndex (2,7,8),true,(54983/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,3,9, false⟩,[49, 689, 12, 699, 49],⟨areaIndex (3,7,9),false,(74423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[48, 687, 45, 696, 715, 712],⟨areaIndex (1,5,8),true,(111341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[49, 688, 46, 697, 45, 710],⟨areaIndex (2,3,8),false,(452443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[50, 689, 47, 698, 49, 52],⟨areaIndex (3,4,8),false,(229447/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[51, 690, 48, 699, 51],⟨areaIndex (3,8,9),false,(193309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[52, 691, 49, 700, 59, 57],⟨areaIndex (4,5,8),true,(25561/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,7, false⟩,[53, 692, 50, 701, 705, 17, 16],⟨areaIndex (4,7,8),false,(265679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[55, 693, 52, 1, 99, 84, 733],⟨areaIndex (0,2,8),true,(157323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[56, 694, 53, 2, 56],⟨areaIndex (4,5,8),false,(359623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,2,4, true⟩,[18, 34, 695, 697, 51, 71, 74],⟨areaIndex (2,4,8),false,(45883/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,7, true⟩,[19, 35, 696, 698, 23, 14],⟨areaIndex (2,7,8),false,(163177/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(163177/500000)⟩, ⟨areaIndex (2,4,8),false,(45883/125000)⟩, ⟨areaIndex (4,5,8),false,(359623/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(157323/1000000)⟩, ⟨areaIndex (4,7,8),false,(265679/1000000)⟩, ⟨areaIndex (4,5,8),true,(25561/250000)⟩,
   ⟨areaIndex (3,8,9),false,(193309/500000)⟩, ⟨areaIndex (3,4,8),false,(229447/500000)⟩, ⟨areaIndex (2,3,8),false,(452443/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(111341/1000000)⟩, ⟨areaIndex (3,7,9),false,(74423/200000)⟩, ⟨areaIndex (2,7,8),true,(54983/500000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, true⟩,[20, 36, 697, 699, 707, 58],⟨areaIndex (3,5,8),false,(293863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[21, 37, 698, 700, 60, 701],⟨areaIndex (4,8,9),false,(167387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,5,7, false⟩,[22, 38, 699, 701, 22],⟨areaIndex (5,7,8),false,(129663/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,5,9, true⟩,[23, 39, 700, 702, 23],⟨areaIndex (5,8,9),false,(129663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,7,9, false⟩,[24, 40, 701, 703, 24],⟨areaIndex (7,8,9),false,(9059/31250)⟩⟩, .support 53 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [369, 65] ⟨areaIndex (1,4,9),true,(50031/125000)⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(50031/125000)⟩, ⟨areaIndex (7,8,9),false,(9059/31250)⟩, ⟨areaIndex (5,8,9),false,(129663/500000)⟩,
   ⟨areaIndex (5,7,8),false,(129663/500000)⟩, ⟨areaIndex (4,8,9),false,(167387/500000)⟩, ⟨areaIndex (3,5,8),false,(293863/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(14737/50000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(328367672919/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(112973/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(269947/1000000)⟩, ⟨areaIndex (0,1,8),true,(20489/200000)⟩, ⟨areaIndex (0,1,8),false,(40643/200000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(89541/250000)⟩, ⟨areaIndex (0,2,3),true,(31305053597/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,2,4),true,(177707/500000)⟩, ⟨areaIndex (0,2,4),false,(13172688639/15625000000)⟩,
   ⟨areaIndex (0,2,5),true,(194471/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(235661/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(22863/31250)⟩, ⟨areaIndex (0,2,8),true,(157323/1000000)⟩, ⟨areaIndex (0,2,8),false,(550117/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(29292312393/50000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(194779/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(7627/40000)⟩, ⟨areaIndex (0,3,7),false,(464697/1000000)⟩, ⟨areaIndex (0,3,8),true,(83251/500000)⟩,
   ⟨areaIndex (0,3,8),false,(89719/200000)⟩, ⟨areaIndex (0,3,9),true,(196467/1000000)⟩, ⟨areaIndex (0,3,9),false,(46517/62500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(493025463153/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (0,4,7),false,(533731/1000000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (0,4,8),false,(347891/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(366857/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(39507/125000)⟩,
   ⟨areaIndex (0,5,7),false,(657137/1000000)⟩, ⟨areaIndex (0,5,8),true,(130083/1000000)⟩, ⟨areaIndex (0,5,8),false,(471251/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(36877/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(49101/200000)⟩, ⟨areaIndex (0,7,9),true,(219273/1000000)⟩, ⟨areaIndex (0,7,9),false,(710839/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(33733/250000)⟩, ⟨areaIndex (0,8,9),false,(112483/200000)⟩, ⟨areaIndex (1,2,3),true,(29191/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(340551/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(23433/125000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93751/500000)⟩,
   ⟨areaIndex (1,2,7),false,(66253/100000)⟩, ⟨areaIndex (1,2,8),true,(154691/1000000)⟩, ⟨areaIndex (1,2,8),false,(8208/15625)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(7579203317/15625000000)⟩, ⟨areaIndex (1,3,4),true,(35263/50000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(471070025787/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(207001/1000000)⟩, ⟨areaIndex (1,3,7),false,(101979/200000)⟩, ⟨areaIndex (1,3,8),true,(8083/31250)⟩,
   ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,9),true,(38429/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(115559/1000000)⟩, ⟨areaIndex (1,4,5),false,(560169/1000000)⟩, ⟨areaIndex (1,4,7),true,(29141/100000)⟩,
   ⟨areaIndex (1,4,7),false,(22369/40000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(3461/10000)⟩,
   ⟨areaIndex (1,4,9),true,(50031/125000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(309749/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(37013/50000)⟩, ⟨areaIndex (1,5,8),true,(111341/1000000)⟩, ⟨areaIndex (1,5,8),false,(517701/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(214477658913/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(6002398893/6250000000)⟩, ⟨areaIndex (1,7,8),true,(10541/100000)⟩,
   ⟨areaIndex (1,7,8),false,(145903/500000)⟩, ⟨areaIndex (1,7,9),true,(207789/1000000)⟩, ⟨areaIndex (1,7,9),false,(142713/200000)⟩,
   ⟨areaIndex (1,8,9),true,(169093/1000000)⟩, ⟨areaIndex (1,8,9),false,(595509/1000000)⟩, ⟨areaIndex (2,3,4),true,(165069/500000)⟩,
   ⟨areaIndex (2,3,4),false,(711759/1000000)⟩, ⟨areaIndex (2,3,5),true,(426374263277/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(692481/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(213/1600)⟩, ⟨areaIndex (2,3,7),false,(459059/1000000)⟩, ⟨areaIndex (2,3,8),true,(95583/500000)⟩,
   ⟨areaIndex (2,3,8),false,(452443/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(110004757161/250000000000)⟩,
   ⟨areaIndex (2,4,5),true,(288241/1000000)⟩, ⟨areaIndex (2,4,5),false,(334931/500000)⟩, ⟨areaIndex (2,4,7),true,(52043/500000)⟩,
   ⟨areaIndex (2,4,7),false,(202243/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(45883/125000)⟩,
   ⟨areaIndex (2,4,9),true,(3301/31250)⟩, ⟨areaIndex (2,4,9),false,(711759/1000000)⟩, ⟨areaIndex (2,5,7),true,(14797/50000)⟩,
   ⟨areaIndex (2,5,7),false,(141661/250000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(363801/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(338989/500000)⟩, ⟨areaIndex (2,7,8),true,(54983/500000)⟩,
   ⟨areaIndex (2,7,8),false,(163177/500000)⟩, ⟨areaIndex (2,7,9),true,(96299/1000000)⟩, ⟨areaIndex (2,7,9),false,(8224710253/15625000000)⟩,
   ⟨areaIndex (2,8,9),true,(96653/1000000)⟩, ⟨areaIndex (2,8,9),false,(95869/200000)⟩, ⟨areaIndex (3,4,5),true,(307519/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(528493/1000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(272993/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(229447/500000)⟩, ⟨areaIndex (3,4,9),true,(37591/125000)⟩,
   ⟨areaIndex (3,4,9),false,(111623/200000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(246643/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(293863/1000000)⟩, ⟨areaIndex (3,5,9),true,(87911/250000)⟩,
   ⟨areaIndex (3,5,9),false,(286309/500000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(233033/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(114799/1000000)⟩, ⟨areaIndex (3,7,9),false,(74423/200000)⟩, ⟨areaIndex (3,8,9),true,(165799/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(193309/500000)⟩, ⟨areaIndex (4,5,7),true,(121519/1000000)⟩, ⟨areaIndex (4,5,7),false,(342493/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25561/250000)⟩, ⟨areaIndex (4,5,8),false,(359623/1000000)⟩, ⟨areaIndex (4,5,9),true,(161011/500000)⟩,
   ⟨areaIndex (4,5,9),false,(579409/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(265679/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(305023/1000000)⟩, ⟨areaIndex (4,8,9),true,(63393/500000)⟩,
   ⟨areaIndex (4,8,9),false,(167387/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(129663/500000)⟩,
   ⟨areaIndex (5,7,9),true,(309543/1000000)⟩, ⟨areaIndex (5,7,9),false,(29743/62500)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(129663/500000)⟩, ⟨areaIndex (7,8,9),true,(61781/500000)⟩, ⟨areaIndex (7,8,9),false,(9059/31250)⟩]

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
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hsub : exported.all (state56.contains) = true := by decide +kernel
  intro e he
  exact hb57 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmmStage0
