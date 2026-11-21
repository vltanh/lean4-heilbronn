module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage0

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(545374294931/1000000000000)⟩,
   ⟨areaIndex (2,7,9),false,(8224710253/15625000000)⟩, ⟨areaIndex (2,3,9),false,(110004757161/250000000000)⟩, ⟨areaIndex (2,3,4),false,(863122751/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(6002398893/6250000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(560169/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(7579203317/15625000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(493025463153/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(29292312393/50000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(13172688639/15625000000)⟩, ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(426374263277/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(471070025787/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(31305053597/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (28417066191/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (426374263277/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (3,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 5 8 0 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 1 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 0 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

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

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation29 : Relation := .fan (0,4,7) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,3,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 4 0 3 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 8 0 3 4 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 1 8 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 3 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 1 3 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,2,3,8)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (1,5,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 5 1 3 8 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,3,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (2,4,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,3,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (0,2,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 5 0 3 4 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 8 1 3 4 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 2 3 5 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 7 0 3 4 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 7 8 0 2 3 4

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,4,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,3,5,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,5,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,3,5,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (1,4,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,5,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def terms72 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms73 : SignedPoly := [((-1),[(0,1,5),(0,5,8)]), ((-1023/1000),[(0,1,5)]), ((1023/1000),[(0,1,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms74 : SignedPoly := [((1),[(2,5,9),(2,5,7)]), ((1023/1000),[(2,5,9)]), ((-1023/1000),[(2,7,9)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 7) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   clause72_holds S hbox hs,
   clause73_holds S hs,
   clause74_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 59, 38],⟨areaIndex (0,3,7),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 39, 36],⟨areaIndex (4,5,7),false,(23/64)⟩⟩,
   .regular ⟨.polynomial 2,[56, 52, 55, 54, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 39, 65, 47, 8],⟨areaIndex (0,3,9),true,(15573/100000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 39, 65, 42, 6],⟨areaIndex (0,3,7),true,(1037/6250)⟩⟩, .regular ⟨.polynomial 5,[57, 40, 56, 43, 7],⟨areaIndex (1,3,7),true,(198673/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 41, 51, 44, 8],⟨areaIndex (2,3,7),true,(30071/250000)⟩⟩, .regular ⟨.polynomial 7,[74, 46, 67, 59, 28],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 45, 70, 57, 19],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 9,[68, 44, 67, 47, 8],⟨areaIndex (4,5,7),true,(27207/250000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 39, 50, 48, 54, 0, 10],⟨areaIndex (2,4,7),true,(9301/100000)⟩⟩, .regular ⟨.polynomial 11,[73, 38, 47, 68, 7, 42, 28],⟨areaIndex (3,5,8),true,(119267/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(119267/1000000)⟩, ⟨areaIndex (2,4,7),true,(9301/100000)⟩, ⟨areaIndex (4,5,7),true,(27207/250000)⟩,
   ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (2,3,7),true,(30071/250000)⟩,
   ⟨areaIndex (1,3,7),true,(198673/1000000)⟩, ⟨areaIndex (0,3,7),true,(1037/6250)⟩, ⟨areaIndex (0,3,9),true,(15573/100000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,5,7),false,(23/64)⟩, ⟨areaIndex (0,3,7),false,(476841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[80, 42, 64, 68, 79, 46, 33],⟨areaIndex (1,7,8),true,(6511/62500)⟩⟩, .regular ⟨.polynomial 13,[75, 40, 52, 68, 73, 45, 33],⟨areaIndex (4,8,9),true,(112639/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 9, 52],⟨areaIndex (0,4,7),false,(589921/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 71, 45],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 16,[27, 10, 54],⟨areaIndex (1,4,7),false,(75329/125000)⟩⟩, .regular ⟨.polynomial 17,[66, 64, 3],⟨areaIndex (1,4,9),true,(298639/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 7, 56],⟨areaIndex (2,3,4),true,(153147/500000)⟩⟩, .regular ⟨.polynomial 19,[57, 54, 9],⟨areaIndex (3,4,5),true,(73707/250000)⟩⟩,
   .regular ⟨.polynomial 20,[82],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[57],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(585309/1000000)⟩⟩, .support 23 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [19, 2] ⟨areaIndex (1,3,9),true,(27287/250000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(27287/250000)⟩, ⟨areaIndex (3,5,9),false,(585309/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(73707/250000)⟩, ⟨areaIndex (2,3,4),true,(153147/500000)⟩,
   ⟨areaIndex (1,4,9),true,(298639/1000000)⟩, ⟨areaIndex (1,4,7),false,(75329/125000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (0,4,7),false,(589921/1000000)⟩, ⟨areaIndex (4,8,9),true,(112639/1000000)⟩, ⟨areaIndex (1,7,8),true,(6511/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,5),false,(176293/250000)⟩⟩, .regular ⟨.polynomial 25,[68],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[47, 64, 10, 21, 47],⟨areaIndex (0,3,7),false,(464697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, false⟩,[48, 65, 11, 22, 47, 45],⟨areaIndex (0,5,7),false,(708041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[49, 66, 12, 23, 97, 25, 82],⟨areaIndex (1,2,7),true,(132163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[50, 67, 13, 24, 94, 5, 11],⟨areaIndex (1,7,9),true,(69367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[51, 68, 14, 25, 90, 10],⟨areaIndex (4,5,7),true,(6957/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[16, 61, 87, 22, 93, 26],⟨areaIndex (0,3,8),true,(6949/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[17, 62, 88, 23, 101, 86, 3],⟨areaIndex (1,2,8),true,(64651/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[18, 63, 89, 24, 101, 85, 27],⟨areaIndex (1,3,8),true,(49041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[19, 64, 90, 25, 99, 16, 4],⟨areaIndex (1,8,9),true,(133569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[20, 65, 91, 26, 31, 71, 68],⟨areaIndex (3,8,9),true,(132211/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(132211/1000000)⟩, ⟨areaIndex (1,8,9),true,(133569/1000000)⟩, ⟨areaIndex (1,3,8),true,(49041/200000)⟩,
   ⟨areaIndex (1,2,8),true,(64651/500000)⟩, ⟨areaIndex (0,3,8),true,(6949/50000)⟩, ⟨areaIndex (4,5,7),true,(6957/62500)⟩,
   ⟨areaIndex (1,7,9),true,(69367/500000)⟩, ⟨areaIndex (1,2,7),true,(132163/1000000)⟩, ⟨areaIndex (0,5,7),false,(708041/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(464697/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(176293/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[8, 64, 92, 93, 100, 81, 29],⟨areaIndex (2,3,8),true,(11099/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[53, 64, 92, 94, 99, 17, 73],⟨areaIndex (3,4,8),true,(324523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[54, 65, 93, 95, 22, 7, 67],⟨areaIndex (4,7,8),true,(115871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[50, 1, 88, 5, 108, 64, 63],⟨areaIndex (0,2,8),false,(502469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[51, 2, 89, 6, 107, 102],⟨areaIndex (0,4,8),true,(27631/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[51, 29, 89, 7, 94, 85, 81],⟨areaIndex (2,8,9),true,(6953/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[25, 3, 29, 91, 108, 102, 100],⟨areaIndex (0,5,8),true,(15213/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[49, 70, 8, 91, 37, 78, 76],⟨areaIndex (3,7,8),true,(1613/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 32, 85, 7, 113, 112, 110],⟨areaIndex (0,1,8),true,(10067/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[20, 33, 86, 8, 20],⟨areaIndex (2,3,8),false,(98581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[48, 15, 81, 84, 67, 106],⟨areaIndex (0,4,7),false,(108697/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[49, 16, 82, 85, 67, 65],⟨areaIndex (0,5,7),false,(16601/25000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(16601/25000)⟩, ⟨areaIndex (0,4,7),false,(108697/200000)⟩, ⟨areaIndex (2,3,8),false,(98581/200000)⟩,
   ⟨areaIndex (0,1,8),true,(10067/100000)⟩, ⟨areaIndex (3,7,8),true,(1613/15625)⟩, ⟨areaIndex (0,5,8),true,(15213/125000)⟩,
   ⟨areaIndex (2,8,9),true,(6953/50000)⟩, ⟨areaIndex (0,4,8),true,(27631/250000)⟩, ⟨areaIndex (0,2,8),false,(502469/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(115871/1000000)⟩, ⟨areaIndex (3,4,8),true,(324523/1000000)⟩, ⟨areaIndex (2,3,8),true,(11099/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[50, 17, 83, 86, 59, 40],⟨areaIndex (1,4,7),false,(570413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[51, 18, 84, 87, 59, 57],⟨areaIndex (1,5,7),false,(186999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[52, 19, 85, 88, 31, 95],⟨areaIndex (2,3,7),true,(62469/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[52, 80, 84, 89, 39, 82, 78],⟨areaIndex (5,7,8),true,(96519/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[108, 8],⟨areaIndex (0,3,4),true,(351541/500000)⟩⟩, .regular ⟨.polynomial 27,[40, 9],⟨areaIndex (1,3,4),true,(357129/500000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 11, 42],⟨areaIndex (0,3,5),true,(379951/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 111, 16],⟨areaIndex (0,4,7),true,(63879/200000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 112, 4],⟨areaIndex (0,5,7),true,(311223/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 106, 99],⟨areaIndex (1,2,4),true,(157651/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 47, 96],⟨areaIndex (2,3,4),true,(77737/250000)⟩⟩, .regular ⟨.polynomial 33,[100, 17, 86],⟨areaIndex (2,5,9),true,(16253/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(16253/50000)⟩, ⟨areaIndex (2,3,4),true,(77737/250000)⟩, ⟨areaIndex (1,2,4),true,(157651/500000)⟩,
   ⟨areaIndex (0,5,7),true,(311223/1000000)⟩, ⟨areaIndex (0,4,7),true,(63879/200000)⟩, ⟨areaIndex (0,3,5),true,(379951/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(357129/500000)⟩, ⟨areaIndex (0,3,4),true,(351541/500000)⟩, ⟨areaIndex (5,7,8),true,(96519/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(62469/500000)⟩, ⟨areaIndex (1,5,7),false,(186999/250000)⟩, ⟨areaIndex (1,4,7),false,(570413/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[98, 95, 29],⟨areaIndex (3,4,5),true,(9291/31250)⟩⟩, .regular ⟨.polynomial 34,[130, 6, 127, 125, 40],⟨areaIndex (0,2,5),true,(191589/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[131, 113, 128, 59, 41],⟨areaIndex (1,2,5),true,(1087/6250)⟩⟩, .regular ⟨.polynomial 2,[5, 39, 116, 9, 70],⟨areaIndex (1,2,3),true,(56379/500000)⟩⟩,
   .regular ⟨.polynomial 3,[128, 100, 11, 108, 38],⟨areaIndex (0,3,9),true,(187599/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 100, 10, 103, 67],⟨areaIndex (0,3,7),true,(46171/250000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 102, 12, 110, 40],⟨areaIndex (1,3,9),true,(135763/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 102, 118, 105, 69],⟨areaIndex (1,3,7),true,(12633/62500)⟩⟩,
   .regular ⟨.polynomial 6,[9, 103, 113, 106, 70],⟨areaIndex (2,3,7),true,(125731/1000000)⟩⟩, .regular ⟨.polynomial 37,[114, 105, 113, 8, 43],⟨areaIndex (3,5,9),true,(10167/50000)⟩⟩,
   .regular ⟨.polynomial 7,[137, 9, 130, 16, 91],⟨areaIndex (1,4,5),true,(4611/40000)⟩⟩, .regular ⟨.polynomial 8,[138, 33, 18, 120, 82],⟨areaIndex (0,4,8),true,(27867/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(27867/250000)⟩, ⟨areaIndex (1,4,5),true,(4611/40000)⟩, ⟨areaIndex (3,5,9),true,(10167/50000)⟩,
   ⟨areaIndex (2,3,7),true,(125731/1000000)⟩, ⟨areaIndex (1,3,7),true,(12633/62500)⟩, ⟨areaIndex (1,3,9),true,(135763/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(46171/250000)⟩, ⟨areaIndex (0,3,9),true,(187599/1000000)⟩, ⟨areaIndex (1,2,3),true,(56379/500000)⟩,
   ⟨areaIndex (1,2,5),true,(1087/6250)⟩, ⟨areaIndex (0,2,5),true,(191589/1000000)⟩, ⟨areaIndex (3,4,5),true,(9291/31250)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 38,[115, 2, 12, 11, 47],⟨areaIndex (4,5,9),true,(217501/1000000)⟩⟩, .regular ⟨.polynomial 9,[17, 108, 16, 111, 46],⟨areaIndex (4,5,7),true,(25241/200000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 123, 30, 141, 130, 20, 25],⟨areaIndex (0,3,8),true,(165691/1000000)⟩⟩, .regular ⟨.polynomial 40,[14, 30, 135, 41, 20, 124, 96],⟨areaIndex (1,5,8),true,(103753/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 43, 16, 42, 120, 0, 51],⟨areaIndex (1,8,9),true,(163999/1000000)⟩⟩, .regular ⟨.polynomial 42,[2, 17, 41, 15, 12, 118, 52],⟨areaIndex (0,8,9),true,(137039/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 18, 114, 15, 11, 121, 53],⟨areaIndex (1,4,9),true,(451773/1000000)⟩⟩, .regular ⟨.polynomial 10,[124, 108, 19, 117, 123, 5, 56],⟨areaIndex (2,4,7),true,(17431/125000)⟩⟩,
   .regular ⟨.polynomial 11,[27, 107, 116, 37, 15, 111, 97],⟨areaIndex (3,5,8),true,(132693/1000000)⟩⟩, .regular ⟨.polynomial 12,[149, 42, 27, 137, 148, 37, 102],⟨areaIndex (1,7,8),true,(111743/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 7, 36],⟨areaIndex (0,2,3),false,(829683/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 139, 44],⟨areaIndex (0,4,7),true,(320339/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(320339/1000000)⟩, ⟨areaIndex (0,2,3),false,(829683/1000000)⟩, ⟨areaIndex (1,7,8),true,(111743/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(132693/1000000)⟩, ⟨areaIndex (2,4,7),true,(17431/125000)⟩, ⟨areaIndex (1,4,9),true,(451773/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(137039/1000000)⟩, ⟨areaIndex (1,8,9),true,(163999/1000000)⟩, ⟨areaIndex (1,5,8),true,(103753/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(165691/1000000)⟩, ⟨areaIndex (4,5,7),true,(25241/200000)⟩, ⟨areaIndex (4,5,9),true,(217501/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 45,[8, 7, 111],⟨areaIndex (1,5,9),true,(22547/62500)⟩⟩, .regular ⟨.polynomial 18,[16, 5, 123],⟨areaIndex (2,3,4),true,(358179/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[124, 121, 12],⟨areaIndex (3,4,5),true,(62441/200000)⟩⟩, .regular ⟨.polynomial 20,[34],⟨areaIndex (0,1,3),false,(148459/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (3,4,9),false,(165659/250000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(141983/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(137559/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[112, 129, 7, 25, 112],⟨areaIndex (0,3,7),false,(217751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[113, 130, 8, 26, 161, 28, 34],⟨areaIndex (1,2,7),true,(148823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[114, 131, 9, 27, 158, 26, 14],⟨areaIndex (1,7,9),true,(187197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[115, 132, 10, 28, 154, 7],⟨areaIndex (4,5,7),true,(12801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[48, 56, 151, 23, 164, 37, 2],⟨areaIndex (1,2,8),true,(142489/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(142489/1000000)⟩, ⟨areaIndex (4,5,7),true,(12801/100000)⟩, ⟨areaIndex (1,7,9),true,(187197/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(148823/1000000)⟩, ⟨areaIndex (0,3,7),false,(217751/500000)⟩, ⟨areaIndex (2,3,5),false,(137559/200000)⟩,
   ⟨areaIndex (3,5,9),false,(141983/250000)⟩, ⟨areaIndex (3,4,9),false,(165659/250000)⟩, ⟨areaIndex (0,1,3),false,(148459/500000)⟩,
   ⟨areaIndex (3,4,5),true,(62441/200000)⟩, ⟨areaIndex (2,3,4),true,(358179/1000000)⟩, ⟨areaIndex (1,5,9),true,(22547/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[49, 57, 152, 24, 164, 42, 28],⟨areaIndex (1,3,8),true,(257969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[50, 58, 153, 25, 162, 18, 3],⟨areaIndex (1,8,9),true,(10857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[51, 59, 154, 26, 162, 12, 29],⟨areaIndex (2,3,8),true,(38419/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[52, 60, 155, 27, 34, 135, 132],⟨areaIndex (3,8,9),true,(36249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[116, 127, 22, 57, 47, 13, 136],⟨areaIndex (3,4,8),true,(16449/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[117, 128, 23, 58, 17, 6, 130],⟨areaIndex (4,7,8),true,(15309/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[113, 1, 151, 5, 171, 19, 126],⟨areaIndex (0,2,8),false,(19893/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[114, 2, 152, 6, 170, 50],⟨areaIndex (0,4,8),true,(22399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[115, 3, 153, 7, 119, 118],⟨areaIndex (1,2,8),false,(481951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[115, 24, 29, 8, 158, 149, 45],⟨areaIndex (2,8,9),true,(76729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[57, 4, 24, 155, 172, 166, 49],⟨areaIndex (0,5,8),true,(128579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[113, 134, 9, 31, 39, 142, 140],⟨areaIndex (3,7,8),true,(103567/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(103567/1000000)⟩, ⟨areaIndex (0,5,8),true,(128579/1000000)⟩, ⟨areaIndex (2,8,9),true,(76729/500000)⟩,
   ⟨areaIndex (1,2,8),false,(481951/1000000)⟩, ⟨areaIndex (0,4,8),true,(22399/200000)⟩, ⟨areaIndex (0,2,8),false,(19893/40000)⟩,
   ⟨areaIndex (4,7,8),true,(15309/125000)⟩, ⟨areaIndex (3,4,8),true,(16449/50000)⟩, ⟨areaIndex (3,8,9),true,(36249/250000)⟩,
   ⟨areaIndex (2,3,8),true,(38419/200000)⟩, ⟨areaIndex (1,8,9),true,(10857/62500)⟩, ⟨areaIndex (1,3,8),true,(257969/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 27, 149, 9, 177, 176, 174],⟨areaIndex (0,1,8),true,(1576/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[18, 28, 150, 10, 18],⟨areaIndex (2,3,8),false,(231051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[19, 29, 151, 11, 153, 23],⟨areaIndex (4,5,8),true,(2401/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[113, 16, 146, 149, 122, 40],⟨areaIndex (1,4,7),false,(113929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[114, 17, 147, 150, 45, 33, 27],⟨areaIndex (1,7,9),true,(14251/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[115, 18, 148, 151, 27, 158],⟨areaIndex (2,3,7),true,(66893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[25, 143, 147, 152, 33, 3, 141],⟨areaIndex (5,7,8),true,(98997/1000000)⟩⟩, .regular ⟨.polynomial 26,[171, 7],⟨areaIndex (0,3,4),true,(703417/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[34, 8],⟨areaIndex (1,3,4),true,(9027/12500)⟩⟩, .regular ⟨.polynomial 28,[42, 10, 36],⟨areaIndex (0,3,5),true,(426963/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 174, 16],⟨areaIndex (0,4,7),true,(327467/1000000)⟩⟩, .regular ⟨.polynomial 30,[12, 175, 4],⟨areaIndex (0,5,7),true,(5009/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(5009/15625)⟩, ⟨areaIndex (0,4,7),true,(327467/1000000)⟩, ⟨areaIndex (0,3,5),true,(426963/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(9027/12500)⟩, ⟨areaIndex (0,3,4),true,(703417/1000000)⟩, ⟨areaIndex (5,7,8),true,(98997/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(66893/500000)⟩, ⟨areaIndex (1,7,9),true,(14251/62500)⟩, ⟨areaIndex (1,4,7),false,(113929/200000)⟩,
   ⟨areaIndex (4,5,8),true,(2401/25000)⟩, ⟨areaIndex (2,3,8),false,(231051/500000)⟩, ⟨areaIndex (0,1,8),true,(1576/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[24, 169, 162],⟨areaIndex (1,2,4),true,(328489/1000000)⟩⟩, .regular ⟨.polynomial 46,[24, 45, 40],⟨areaIndex (1,3,5),true,(98883/200000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 42, 160],⟨areaIndex (2,3,4),true,(183117/500000)⟩⟩, .regular ⟨.polynomial 47,[165, 164, 12],⟨areaIndex (2,4,5),true,(7051/25000)⟩⟩,
   .regular ⟨.polynomial 33,[165, 18, 151],⟨areaIndex (2,5,9),true,(169729/500000)⟩⟩, .regular ⟨.polynomial 1,[163, 160, 30],⟨areaIndex (3,4,5),true,(31401/100000)⟩⟩,
   .regular ⟨.polynomial 34,[195, 8, 192, 190, 38],⟨areaIndex (0,2,5),true,(106087/500000)⟩⟩, .regular ⟨.polynomial 35,[196, 5, 193, 63, 39],⟨areaIndex (1,2,5),true,(190177/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 61, 181, 11, 135],⟨areaIndex (1,2,3),true,(24993/200000)⟩⟩, .regular ⟨.polynomial 3,[193, 165, 13, 173, 103],⟨areaIndex (0,3,9),true,(187643/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 165, 12, 168, 132],⟨areaIndex (0,3,7),true,(96379/500000)⟩⟩, .regular ⟨.polynomial 48,[13, 167, 1, 5, 152],⟨areaIndex (3,5,9),true,(839/4000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(839/4000)⟩, ⟨areaIndex (0,3,7),true,(96379/500000)⟩, ⟨areaIndex (0,3,9),true,(187643/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(24993/200000)⟩, ⟨areaIndex (1,2,5),true,(190177/1000000)⟩, ⟨areaIndex (0,2,5),true,(106087/500000)⟩,
   ⟨areaIndex (3,4,5),true,(31401/100000)⟩, ⟨areaIndex (2,5,9),true,(169729/500000)⟩, ⟨areaIndex (2,4,5),true,(7051/25000)⟩,
   ⟨areaIndex (2,3,4),true,(183117/500000)⟩, ⟨areaIndex (1,3,5),true,(98883/200000)⟩, ⟨areaIndex (1,2,4),true,(328489/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[3, 168, 15, 176, 106],⟨areaIndex (1,3,9),true,(70753/500000)⟩⟩, .regular ⟨.polynomial 5,[16, 168, 11, 171, 135],⟨areaIndex (1,3,7),true,(6483/31250)⟩⟩,
   .regular ⟨.polynomial 6,[11, 169, 179, 172, 136],⟨areaIndex (2,3,7),true,(135159/1000000)⟩⟩, .regular ⟨.polynomial 7,[202, 9, 195, 18, 156],⟨areaIndex (1,4,5),true,(5911/50000)⟩⟩,
   .regular ⟨.polynomial 8,[203, 35, 20, 185, 147],⟨areaIndex (0,4,8),true,(11203/100000)⟩⟩, .regular ⟨.polynomial 49,[13, 56, 178, 11, 46],⟨areaIndex (4,5,8),true,(96871/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 6, 13, 12, 47],⟨areaIndex (4,5,9),true,(240989/1000000)⟩⟩, .regular ⟨.polynomial 9,[20, 174, 19, 177, 47],⟨areaIndex (4,5,7),true,(138387/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 189, 32, 207, 196, 23, 28],⟨areaIndex (0,3,8),true,(33717/200000)⟩⟩, .regular ⟨.polynomial 40,[15, 32, 201, 44, 23, 190, 162],⟨areaIndex (1,5,8),true,(56177/500000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 17, 42, 15, 12, 183, 51],⟨areaIndex (0,8,9),true,(30661/200000)⟩⟩, .regular ⟨.polynomial 43,[26, 18, 179, 15, 10, 19, 52],⟨areaIndex (1,4,9),true,(491589/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(491589/1000000)⟩, ⟨areaIndex (0,8,9),true,(30661/200000)⟩, ⟨areaIndex (1,5,8),true,(56177/500000)⟩,
   ⟨areaIndex (0,3,8),true,(33717/200000)⟩, ⟨areaIndex (4,5,7),true,(138387/1000000)⟩, ⟨areaIndex (4,5,9),true,(240989/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(96871/1000000)⟩, ⟨areaIndex (0,4,8),true,(11203/100000)⟩, ⟨areaIndex (1,4,5),true,(5911/50000)⟩,
   ⟨areaIndex (2,3,7),true,(135159/1000000)⟩, ⟨areaIndex (1,3,7),true,(6483/31250)⟩, ⟨areaIndex (1,3,9),true,(70753/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[47, 19, 44, 16, 11, 185, 53],⟨areaIndex (1,8,9),true,(11659/62500)⟩⟩, .regular ⟨.polynomial 10,[190, 174, 20, 183, 189, 5, 55],⟨areaIndex (2,4,7),true,(148067/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[30, 173, 182, 39, 16, 8, 163],⟨areaIndex (3,5,8),true,(67869/500000)⟩⟩, .regular ⟨.polynomial 12,[215, 45, 30, 203, 214, 39, 168],⟨areaIndex (1,7,8),true,(56913/500000)⟩⟩,
   .regular ⟨.polynomial 44,[45, 7, 38],⟨areaIndex (0,2,3),false,(395421/500000)⟩⟩, .regular ⟨.polynomial 15,[12, 205, 47],⟨areaIndex (0,4,7),true,(163751/500000)⟩⟩,
   .regular ⟨.polynomial 51,[45, 53, 40],⟨areaIndex (1,2,3),false,(171521/250000)⟩⟩, .regular ⟨.polynomial 45,[9, 6, 178],⟨areaIndex (1,5,9),true,(195949/500000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 6, 190],⟨areaIndex (2,3,4),true,(188113/500000)⟩⟩, .regular ⟨.polynomial 52,[195, 194, 15],⟨areaIndex (2,4,5),true,(282871/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[192, 189, 14],⟨areaIndex (3,4,5),true,(324387/1000000)⟩⟩, .regular ⟨.polynomial 20,[39],⟨areaIndex (0,1,3),false,(296583/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(296583/1000000)⟩, ⟨areaIndex (3,4,5),true,(324387/1000000)⟩, ⟨areaIndex (2,4,5),true,(282871/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(188113/500000)⟩, ⟨areaIndex (1,5,9),true,(195949/500000)⟩, ⟨areaIndex (1,2,3),false,(171521/250000)⟩,
   ⟨areaIndex (0,4,7),true,(163751/500000)⟩, ⟨areaIndex (0,2,3),false,(395421/500000)⟩, ⟨areaIndex (1,7,8),true,(56913/500000)⟩,
   ⟨areaIndex (3,5,8),true,(67869/500000)⟩, ⟨areaIndex (2,4,7),true,(148067/1000000)⟩, ⟨areaIndex (1,8,9),true,(11659/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[17],⟨areaIndex (3,4,9),false,(159787/250000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(2223/4000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(675613/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(717129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[181, 198, 10, 29, 181],⟨areaIndex (0,3,7),false,(428339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[182, 199, 11, 30, 230, 32, 40],⟨areaIndex (1,2,7),true,(19851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[115, 60, 218, 25, 231, 41, 0],⟨areaIndex (1,2,8),true,(146861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[116, 61, 219, 26, 231, 46, 29],⟨areaIndex (1,3,8),true,(32559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[117, 62, 220, 27, 229, 20, 51],⟨areaIndex (1,8,9),true,(47259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[118, 63, 221, 28, 229, 12, 30],⟨areaIndex (2,3,8),true,(50597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[119, 64, 222, 29, 36, 202, 199],⟨areaIndex (3,8,9),true,(29231/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[183, 194, 24, 60, 51, 12, 203],⟨areaIndex (3,4,8),true,(331751/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(331751/1000000)⟩, ⟨areaIndex (3,8,9),true,(29231/200000)⟩, ⟨areaIndex (2,3,8),true,(50597/250000)⟩,
   ⟨areaIndex (1,8,9),true,(47259/250000)⟩, ⟨areaIndex (1,3,8),true,(32559/125000)⟩, ⟨areaIndex (1,2,8),true,(146861/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(19851/125000)⟩, ⟨areaIndex (0,3,7),false,(428339/1000000)⟩, ⟨areaIndex (2,3,4),false,(717129/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(675613/1000000)⟩, ⟨areaIndex (3,5,9),false,(2223/4000)⟩, ⟨areaIndex (3,4,9),false,(159787/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[184, 195, 25, 61, 18, 28, 197],⟨areaIndex (4,7,8),true,(31421/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[180, 1, 218, 5, 238, 20, 193],⟨areaIndex (0,2,8),false,(245193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[181, 2, 219, 6, 237, 54],⟨areaIndex (0,4,8),true,(112357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[182, 3, 220, 7, 20, 185],⟨areaIndex (1,2,8),false,(478723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[182, 25, 30, 8, 225, 216, 47],⟨areaIndex (2,8,9),true,(19729/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[61, 4, 25, 222, 239, 233, 53],⟨areaIndex (0,5,8),true,(130153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[180, 201, 9, 32, 40, 209, 207],⟨areaIndex (3,7,8),true,(104083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 28, 216, 9, 244, 243, 241],⟨areaIndex (0,1,8),true,(20201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 29, 217, 10, 17],⟨areaIndex (2,3,8),false,(143/320)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[18, 30, 218, 11, 23, 22],⟨areaIndex (4,5,8),true,(25371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[180, 38, 213, 216, 49, 57, 50],⟨areaIndex (1,2,7),true,(170791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[181, 39, 214, 217, 190, 43],⟨areaIndex (1,4,7),false,(569143/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(569143/1000000)⟩, ⟨areaIndex (1,2,7),true,(170791/1000000)⟩, ⟨areaIndex (4,5,8),true,(25371/250000)⟩,
   ⟨areaIndex (2,3,8),false,(143/320)⟩, ⟨areaIndex (0,1,8),true,(20201/200000)⟩, ⟨areaIndex (3,7,8),true,(104083/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(130153/1000000)⟩, ⟨areaIndex (2,8,9),true,(19729/125000)⟩, ⟨areaIndex (1,2,8),false,(478723/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(112357/1000000)⟩, ⟨areaIndex (0,2,8),false,(245193/500000)⟩, ⟨areaIndex (4,7,8),true,(31421/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[182, 40, 215, 218, 47, 36, 28],⟨areaIndex (1,7,9),true,(121951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[183, 41, 216, 219, 28, 226],⟨areaIndex (2,3,7),true,(136863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[25, 211, 215, 220, 35, 4, 209],⟨areaIndex (5,7,8),true,(100453/1000000)⟩⟩, .regular ⟨.polynomial 26,[239, 8],⟨areaIndex (0,3,4),true,(703933/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[36, 9],⟨areaIndex (1,3,4),true,(724759/1000000)⟩⟩, .regular ⟨.polynomial 28,[44, 11, 38],⟨areaIndex (0,3,5),true,(108619/250000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 242, 17],⟨areaIndex (0,4,7),true,(331041/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 243, 4],⟨areaIndex (0,5,7),true,(161803/500000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 237, 230],⟨areaIndex (1,2,4),true,(332861/1000000)⟩⟩, .regular ⟨.polynomial 46,[25, 47, 42],⟨areaIndex (1,3,5),true,(127141/250000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 44, 228],⟨areaIndex (2,3,4),true,(37793/100000)⟩⟩, .regular ⟨.polynomial 53,[25, 232, 44],⟨areaIndex (2,3,5),true,(215563/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(215563/500000)⟩, ⟨areaIndex (2,3,4),true,(37793/100000)⟩, ⟨areaIndex (1,3,5),true,(127141/250000)⟩,
   ⟨areaIndex (1,2,4),true,(332861/1000000)⟩, ⟨areaIndex (0,5,7),true,(161803/500000)⟩, ⟨areaIndex (0,4,7),true,(331041/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(108619/250000)⟩, ⟨areaIndex (1,3,4),true,(724759/1000000)⟩, ⟨areaIndex (0,3,4),true,(703933/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(100453/1000000)⟩, ⟨areaIndex (2,3,7),true,(136863/1000000)⟩, ⟨areaIndex (1,7,9),true,(121951/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 47,[234, 233, 14],⟨areaIndex (2,4,5),true,(71871/250000)⟩⟩, .regular ⟨.polynomial 33,[234, 20, 220],⟨areaIndex (2,5,9),true,(42979/125000)⟩⟩,
   .regular ⟨.polynomial 34,[263, 8, 260, 258, 38],⟨areaIndex (0,2,5),true,(21477/100000)⟩⟩, .regular ⟨.polynomial 35,[264, 5, 261, 66, 39],⟨areaIndex (1,2,5),true,(3104/15625)⟩⟩,
   .regular ⟨.polynomial 2,[7, 63, 249, 11, 203],⟨areaIndex (1,2,3),true,(128037/1000000)⟩⟩, .regular ⟨.polynomial 3,[261, 233, 13, 241, 37],⟨areaIndex (0,3,9),true,(94361/500000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 233, 12, 236, 200],⟨areaIndex (0,3,7),true,(194127/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 235, 1, 44, 220],⟨areaIndex (3,5,9),true,(8597/40000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 236, 15, 244, 40],⟨areaIndex (1,3,9),true,(71901/500000)⟩⟩, .regular ⟨.polynomial 5,[16, 236, 11, 239, 203],⟨areaIndex (1,3,7),true,(26289/125000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 237, 10, 240, 204],⟨areaIndex (2,3,7),true,(34491/250000)⟩⟩, .regular ⟨.polynomial 7,[270, 48, 263, 18, 224],⟨areaIndex (1,4,5),true,(119797/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(119797/1000000)⟩, ⟨areaIndex (2,3,7),true,(34491/250000)⟩, ⟨areaIndex (1,3,7),true,(26289/125000)⟩,
   ⟨areaIndex (1,3,9),true,(71901/500000)⟩, ⟨areaIndex (3,5,9),true,(8597/40000)⟩, ⟨areaIndex (0,3,7),true,(194127/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(94361/500000)⟩, ⟨areaIndex (1,2,3),true,(128037/1000000)⟩, ⟨areaIndex (1,2,5),true,(3104/15625)⟩,
   ⟨areaIndex (0,2,5),true,(21477/100000)⟩, ⟨areaIndex (2,5,9),true,(42979/125000)⟩, ⟨areaIndex (2,4,5),true,(71871/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 8,[271, 36, 20, 253, 215],⟨areaIndex (0,4,8),true,(112411/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 58, 246, 50, 46],⟨areaIndex (4,5,8),true,(102411/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 6, 12, 51, 47],⟨areaIndex (4,5,9),true,(12827/50000)⟩⟩, .regular ⟨.polynomial 9,[20, 242, 19, 245, 46],⟨areaIndex (4,5,7),true,(28427/200000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 257, 33, 275, 264, 23, 28],⟨areaIndex (0,3,8),true,(84739/500000)⟩⟩, .regular ⟨.polynomial 40,[54, 33, 269, 45, 23, 258, 230],⟨areaIndex (1,5,8),true,(57369/500000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 16, 43, 15, 12, 251, 51],⟨areaIndex (0,8,9),true,(158689/1000000)⟩⟩, .regular ⟨.polynomial 43,[26, 17, 247, 15, 10, 18, 52],⟨areaIndex (1,4,9),true,(512069/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 241, 18, 250, 256, 4, 54],⟨areaIndex (2,4,7),true,(153467/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 240, 249, 39, 15, 7, 230],⟨areaIndex (3,5,8),true,(68799/500000)⟩⟩,
   .regular ⟨.polynomial 12,[282, 45, 29, 270, 281, 39, 235],⟨areaIndex (1,7,8),true,(114747/1000000)⟩⟩, .regular ⟨.polynomial 44,[45, 6, 38],⟨areaIndex (0,2,3),false,(767783/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(767783/1000000)⟩, ⟨areaIndex (1,7,8),true,(114747/1000000)⟩, ⟨areaIndex (3,5,8),true,(68799/500000)⟩,
   ⟨areaIndex (2,4,7),true,(153467/1000000)⟩, ⟨areaIndex (1,4,9),true,(512069/1000000)⟩, ⟨areaIndex (0,8,9),true,(158689/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(57369/500000)⟩, ⟨areaIndex (0,3,8),true,(84739/500000)⟩, ⟨areaIndex (4,5,7),true,(28427/200000)⟩,
   ⟨areaIndex (4,5,9),true,(12827/50000)⟩, ⟨areaIndex (4,5,8),true,(102411/1000000)⟩, ⟨areaIndex (0,4,8),true,(112411/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[11, 272, 47],⟨areaIndex (0,4,7),true,(66219/200000)⟩⟩, .regular ⟨.polynomial 51,[45, 53, 40],⟨areaIndex (1,2,3),false,(332563/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 5, 256],⟨areaIndex (2,3,4),true,(384431/1000000)⟩⟩, .regular ⟨.polynomial 54,[53, 260, 5],⟨areaIndex (2,3,5),true,(216493/500000)⟩⟩,
   .regular ⟨.polynomial 52,[262, 261, 14],⟨areaIndex (2,4,5),true,(288411/1000000)⟩⟩, .regular ⟨.polynomial 19,[259, 256, 13],⟨areaIndex (3,4,5),true,(65627/200000)⟩⟩,
   .regular ⟨.polynomial 20,[38],⟨areaIndex (0,1,3),false,(296067/1000000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,9),false,(623597/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(276001/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(134373/200000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(711589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[248, 265, 10, 28, 248],⟨areaIndex (0,3,7),false,(212373/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(212373/500000)⟩, ⟨areaIndex (2,3,4),false,(711589/1000000)⟩, ⟨areaIndex (2,3,5),false,(134373/200000)⟩,
   ⟨areaIndex (3,5,9),false,(276001/500000)⟩, ⟨areaIndex (3,4,9),false,(623597/1000000)⟩, ⟨areaIndex (0,1,3),false,(296067/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(65627/200000)⟩, ⟨areaIndex (2,4,5),true,(288411/1000000)⟩, ⟨areaIndex (2,3,5),true,(216493/500000)⟩,
   ⟨areaIndex (2,3,4),true,(384431/1000000)⟩, ⟨areaIndex (1,2,3),false,(332563/500000)⟩, ⟨areaIndex (0,4,7),true,(66219/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[181, 59, 284, 23, 297, 39, 49],⟨areaIndex (1,2,8),true,(75067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[182, 60, 285, 24, 297, 44, 27],⟨areaIndex (1,3,8),true,(261547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[183, 61, 286, 25, 295, 18, 49],⟨areaIndex (1,8,9),true,(195921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[184, 62, 287, 26, 295, 12, 28],⟨areaIndex (2,3,8),true,(206149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[185, 63, 288, 27, 34, 268, 265],⟨areaIndex (3,8,9),true,(36741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[249, 260, 22, 59, 49, 11, 269],⟨areaIndex (3,4,8),true,(332759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[250, 261, 23, 60, 17, 26, 263],⟨areaIndex (4,7,8),true,(127017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[246, 1, 284, 5, 304, 19, 259],⟨areaIndex (0,2,8),false,(486933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[247, 2, 285, 6, 303, 52],⟨areaIndex (0,4,8),true,(11253/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[248, 3, 286, 7, 19, 251],⟨areaIndex (1,2,8),false,(475669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[248, 24, 28, 8, 291, 282, 44],⟨areaIndex (2,8,9),true,(31851/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[59, 4, 24, 288, 305, 299, 51],⟨areaIndex (0,5,8),true,(130681/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(130681/1000000)⟩, ⟨areaIndex (2,8,9),true,(31851/200000)⟩, ⟨areaIndex (1,2,8),false,(475669/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(11253/100000)⟩, ⟨areaIndex (0,2,8),false,(486933/1000000)⟩, ⟨areaIndex (4,7,8),true,(127017/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(332759/1000000)⟩, ⟨areaIndex (3,8,9),true,(36741/250000)⟩, ⟨areaIndex (2,3,8),true,(206149/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(195921/1000000)⟩, ⟨areaIndex (1,3,8),true,(261547/1000000)⟩, ⟨areaIndex (1,2,8),true,(75067/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[246, 267, 9, 30, 38, 275, 273],⟨areaIndex (3,7,8),true,(2609/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 27, 282, 9, 310, 309, 307],⟨areaIndex (0,1,8),true,(2021/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[16, 28, 283, 10, 16],⟨areaIndex (2,3,8),false,(441267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[17, 29, 284, 11, 22, 21],⟨areaIndex (4,5,8),true,(104487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[246, 36, 279, 282, 47, 55, 48],⟨areaIndex (1,2,7),true,(87503/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[247, 37, 280, 283, 256, 41],⟨areaIndex (1,4,7),false,(284437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[248, 38, 281, 284, 27, 26],⟨areaIndex (2,3,7),true,(13939/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[23, 276, 280, 285, 33, 3, 274],⟨areaIndex (5,7,8),true,(25341/250000)⟩⟩,
   .regular ⟨.polynomial 26,[304, 7],⟨areaIndex (0,3,4),true,(70421/100000)⟩⟩, .regular ⟨.polynomial 27,[34, 8],⟨areaIndex (1,3,4),true,(725957/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[41, 10, 36],⟨areaIndex (0,3,5),true,(437757/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 307, 16],⟨areaIndex (0,4,7),true,(332547/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(332547/1000000)⟩, ⟨areaIndex (0,3,5),true,(437757/1000000)⟩, ⟨areaIndex (1,3,4),true,(725957/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(70421/100000)⟩, ⟨areaIndex (5,7,8),true,(25341/250000)⟩, ⟨areaIndex (2,3,7),true,(13939/100000)⟩,
   ⟨areaIndex (1,4,7),false,(284437/500000)⟩, ⟨areaIndex (1,2,7),true,(87503/500000)⟩, ⟨areaIndex (4,5,8),true,(104487/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(441267/1000000)⟩, ⟨areaIndex (0,1,8),true,(2021/20000)⟩, ⟨areaIndex (3,7,8),true,(2609/25000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[12, 308, 4],⟨areaIndex (0,5,7),true,(65009/200000)⟩⟩, .regular ⟨.polynomial 31,[24, 302, 295],⟨areaIndex (1,2,4),true,(168067/500000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 44, 40],⟨areaIndex (1,3,5),true,(513883/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 42, 293],⟨areaIndex (2,3,4),true,(385857/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 297, 42],⟨areaIndex (2,3,5),true,(436747/1000000)⟩⟩, .regular ⟨.polynomial 47,[299, 298, 13],⟨areaIndex (2,4,5),true,(290487/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[299, 19, 285],⟨areaIndex (2,5,9),true,(69051/200000)⟩⟩, .regular ⟨.polynomial 34,[328, 8, 325, 323, 36],⟨areaIndex (0,2,5),true,(8647/40000)⟩⟩,
   .regular ⟨.polynomial 35,[329, 5, 326, 63, 37],⟨areaIndex (1,2,5),true,(100819/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 60, 314, 11, 268],⟨areaIndex (1,2,3),true,(64771/500000)⟩⟩,
   .regular ⟨.polynomial 3,[326, 298, 13, 306, 35],⟨areaIndex (0,3,9),true,(47557/250000)⟩⟩, .regular ⟨.polynomial 4,[14, 298, 12, 301, 265],⟨areaIndex (0,3,7),true,(97367/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(97367/500000)⟩, ⟨areaIndex (0,3,9),true,(47557/250000)⟩, ⟨areaIndex (1,2,3),true,(64771/500000)⟩,
   ⟨areaIndex (1,2,5),true,(100819/500000)⟩, ⟨areaIndex (0,2,5),true,(8647/40000)⟩, ⟨areaIndex (2,5,9),true,(69051/200000)⟩,
   ⟨areaIndex (2,4,5),true,(290487/1000000)⟩, ⟨areaIndex (2,3,5),true,(436747/1000000)⟩, ⟨areaIndex (2,3,4),true,(385857/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(513883/1000000)⟩, ⟨areaIndex (1,2,4),true,(168067/500000)⟩, ⟨areaIndex (0,5,7),true,(65009/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 48,[13, 300, 1, 42, 285],⟨areaIndex (3,5,9),true,(217419/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 301, 15, 309, 38],⟨areaIndex (1,3,9),true,(36417/250000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 301, 11, 304, 268],⟨areaIndex (1,3,7),true,(211423/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 302, 10, 305, 269],⟨areaIndex (2,3,7),true,(70137/500000)⟩⟩,
   .regular ⟨.polynomial 7,[335, 46, 328, 18, 289],⟨areaIndex (1,4,5),true,(24079/200000)⟩⟩, .regular ⟨.polynomial 8,[336, 35, 20, 318, 280],⟨areaIndex (0,4,8),true,(112559/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 56, 311, 48, 44],⟨areaIndex (4,5,8),true,(6557/62500)⟩⟩, .regular ⟨.polynomial 38,[13, 6, 12, 49, 45],⟨areaIndex (4,5,9),true,(262623/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 307, 19, 310, 44],⟨areaIndex (4,5,7),true,(71991/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 322, 32, 340, 329, 23, 27],⟨areaIndex (0,3,8),true,(33981/200000)⟩⟩,
   .regular ⟨.polynomial 40,[52, 32, 334, 44, 23, 323, 295],⟨areaIndex (1,5,8),true,(115679/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 46, 16, 45, 319, 0, 49],⟨areaIndex (1,8,9),true,(198999/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(198999/1000000)⟩, ⟨areaIndex (1,5,8),true,(115679/1000000)⟩, ⟨areaIndex (0,3,8),true,(33981/200000)⟩,
   ⟨areaIndex (4,5,7),true,(71991/500000)⟩, ⟨areaIndex (4,5,9),true,(262623/1000000)⟩, ⟨areaIndex (4,5,8),true,(6557/62500)⟩,
   ⟨areaIndex (0,4,8),true,(112559/1000000)⟩, ⟨areaIndex (1,4,5),true,(24079/200000)⟩, ⟨areaIndex (2,3,7),true,(70137/500000)⟩,
   ⟨areaIndex (1,3,7),true,(211423/1000000)⟩, ⟨areaIndex (1,3,9),true,(36417/250000)⟩, ⟨areaIndex (3,5,9),true,(217419/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[2, 17, 43, 16, 13, 317, 50],⟨areaIndex (0,8,9),true,(160927/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 306, 18, 315, 321, 4, 52],⟨areaIndex (2,4,7),true,(156007/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 305, 314, 38, 15, 7, 295],⟨areaIndex (3,5,8),true,(138511/1000000)⟩⟩, .regular ⟨.polynomial 12,[347, 44, 29, 335, 346, 38, 300],⟨areaIndex (1,7,8),true,(2303/20000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 6, 37],⟨areaIndex (0,2,3),false,(151659/200000)⟩⟩, .regular ⟨.polynomial 15,[11, 337, 46],⟨areaIndex (0,4,7),true,(10393/31250)⟩⟩,
   .regular ⟨.polynomial 51,[44, 52, 39],⟨areaIndex (1,2,3),false,(655389/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 5, 321],⟨areaIndex (2,3,4),true,(389281/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[52, 325, 5],⟨areaIndex (2,3,5),true,(21883/50000)⟩⟩, .regular ⟨.polynomial 52,[327, 326, 14],⟨areaIndex (2,4,5),true,(9091/31250)⟩⟩,
   .regular ⟨.polynomial 19,[324, 321, 13],⟨areaIndex (3,4,5),true,(164991/500000)⟩⟩, .regular ⟨.polynomial 20,[38],⟨areaIndex (0,1,3),false,(29579/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(29579/100000)⟩, ⟨areaIndex (3,4,5),true,(164991/500000)⟩, ⟨areaIndex (2,4,5),true,(9091/31250)⟩,
   ⟨areaIndex (2,3,5),true,(21883/50000)⟩, ⟨areaIndex (2,3,4),true,(389281/1000000)⟩, ⟨areaIndex (1,2,3),false,(655389/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(10393/31250)⟩, ⟨areaIndex (0,2,3),false,(151659/200000)⟩, ⟨areaIndex (1,7,8),true,(2303/20000)⟩,
   ⟨areaIndex (3,5,8),true,(138511/1000000)⟩, ⟨areaIndex (2,4,7),true,(156007/1000000)⟩, ⟨areaIndex (0,8,9),true,(160927/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,9),false,(308757/500000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(110031/200000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(335009/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(22159/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[313, 330, 10, 28, 313],⟨areaIndex (0,3,7),false,(84653/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[246, 58, 349, 23, 362, 39, 48],⟨areaIndex (1,2,8),true,(37897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[247, 59, 350, 24, 362, 44, 27],⟨areaIndex (1,3,8),true,(130999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[248, 60, 351, 25, 359, 11, 27],⟨areaIndex (2,3,8),true,(20863/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[249, 61, 352, 26, 33, 332, 329],⟨areaIndex (3,8,9),true,(2951/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[313, 324, 20, 57, 48, 10, 333],⟨areaIndex (3,4,8),true,(333251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[314, 325, 21, 58, 16, 25, 327],⟨areaIndex (4,7,8),true,(31909/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[310, 1, 348, 4, 368, 18, 323],⟨areaIndex (0,2,8),false,(485431/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(485431/1000000)⟩, ⟨areaIndex (4,7,8),true,(31909/250000)⟩, ⟨areaIndex (3,4,8),true,(333251/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(2951/20000)⟩, ⟨areaIndex (2,3,8),true,(20863/100000)⟩, ⟨areaIndex (1,3,8),true,(130999/500000)⟩,
   ⟨areaIndex (1,2,8),true,(37897/250000)⟩, ⟨areaIndex (0,3,7),false,(84653/200000)⟩, ⟨areaIndex (2,3,4),false,(22159/31250)⟩,
   ⟨areaIndex (2,3,5),false,(335009/500000)⟩, ⟨areaIndex (3,5,9),false,(110031/200000)⟩, ⟨areaIndex (3,4,9),false,(308757/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[311, 2, 349, 5, 367, 51],⟨areaIndex (0,4,8),true,(112617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[312, 3, 350, 6, 18, 315],⟨areaIndex (1,2,8),false,(47423/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[312, 23, 27, 7, 355, 346, 43],⟨areaIndex (2,8,9),true,(79873/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[57, 4, 23, 352, 369, 363, 50],⟨areaIndex (0,5,8),true,(65467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[310, 331, 28, 29, 37, 339, 337],⟨areaIndex (3,7,8),true,(104467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 26, 346, 9, 374, 373, 371],⟨areaIndex (0,1,8),true,(6317/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 27, 347, 10, 15],⟨areaIndex (2,3,8),false,(438507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 28, 348, 11, 21, 20],⟨areaIndex (4,5,8),true,(105941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[310, 35, 343, 346, 46, 54, 47],⟨areaIndex (1,2,7),true,(35413/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[311, 36, 344, 347, 320, 40],⟨areaIndex (1,4,7),false,(142193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[312, 37, 345, 348, 26, 25],⟨areaIndex (2,3,7),true,(70507/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[22, 340, 344, 349, 32, 3, 338],⟨areaIndex (5,7,8),true,(101803/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(101803/1000000)⟩, ⟨areaIndex (2,3,7),true,(70507/500000)⟩, ⟨areaIndex (1,4,7),false,(142193/250000)⟩,
   ⟨areaIndex (1,2,7),true,(35413/200000)⟩, ⟨areaIndex (4,5,8),true,(105941/1000000)⟩, ⟨areaIndex (2,3,8),false,(438507/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(6317/62500)⟩, ⟨areaIndex (3,7,8),true,(104467/1000000)⟩, ⟨areaIndex (0,5,8),true,(65467/500000)⟩,
   ⟨areaIndex (2,8,9),true,(79873/500000)⟩, ⟨areaIndex (1,2,8),false,(47423/100000)⟩, ⟨areaIndex (0,4,8),true,(112617/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[368, 7],⟨areaIndex (0,3,4),true,(704317/1000000)⟩⟩, .regular ⟨.polynomial 27,[33, 8],⟨areaIndex (1,3,4),true,(726467/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[40, 10, 35],⟨areaIndex (0,3,5),true,(8787/20000)⟩⟩, .regular ⟨.polynomial 29,[14, 371, 16],⟨areaIndex (0,4,7),true,(333253/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 372, 4],⟨areaIndex (0,5,7),true,(325737/1000000)⟩⟩, .regular ⟨.polynomial 31,[23, 366, 359],⟨areaIndex (1,2,4),true,(84397/250000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 43, 39],⟨areaIndex (1,3,5),true,(129047/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 41, 357],⟨areaIndex (2,3,4),true,(390021/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 361, 41],⟨areaIndex (2,3,5),true,(440141/1000000)⟩⟩, .regular ⟨.polynomial 47,[363, 362, 13],⟨areaIndex (2,4,5),true,(291941/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[363, 19, 349],⟨areaIndex (2,5,9),true,(172873/500000)⟩⟩, .regular ⟨.polynomial 34,[392, 8, 389, 387, 35],⟨areaIndex (0,2,5),true,(108439/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(108439/500000)⟩, ⟨areaIndex (2,5,9),true,(172873/500000)⟩, ⟨areaIndex (2,4,5),true,(291941/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(440141/1000000)⟩, ⟨areaIndex (2,3,4),true,(390021/1000000)⟩, ⟨areaIndex (1,3,5),true,(129047/250000)⟩,
   ⟨areaIndex (1,2,4),true,(84397/250000)⟩, ⟨areaIndex (0,5,7),true,(325737/1000000)⟩, ⟨areaIndex (0,4,7),true,(333253/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(8787/20000)⟩, ⟨areaIndex (1,3,4),true,(726467/1000000)⟩, ⟨areaIndex (0,3,4),true,(704317/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[393, 5, 390, 62, 36],⟨areaIndex (1,2,5),true,(8121/40000)⟩⟩, .regular ⟨.polynomial 2,[7, 59, 378, 11, 332],⟨areaIndex (1,2,3),true,(130533/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[390, 362, 13, 370, 34],⟨areaIndex (0,3,9),true,(190913/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 362, 12, 365, 329],⟨areaIndex (0,3,7),true,(195023/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 364, 1, 41, 349],⟨areaIndex (3,5,9),true,(218623/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 365, 15, 373, 37],⟨areaIndex (1,3,9),true,(146639/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 365, 11, 368, 332],⟨areaIndex (1,3,7),true,(211903/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 366, 10, 369, 333],⟨areaIndex (2,3,7),true,(141563/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[399, 45, 392, 18, 353],⟨areaIndex (1,4,5),true,(3017/25000)⟩⟩, .regular ⟨.polynomial 8,[400, 35, 20, 382, 344],⟨areaIndex (0,4,8),true,(28157/250000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 55, 375, 47, 43],⟨areaIndex (4,5,8),true,(53077/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 6, 12, 48, 44],⟨areaIndex (4,5,9),true,(265537/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(265537/1000000)⟩, ⟨areaIndex (4,5,8),true,(53077/500000)⟩, ⟨areaIndex (0,4,8),true,(28157/250000)⟩,
   ⟨areaIndex (1,4,5),true,(3017/25000)⟩, ⟨areaIndex (2,3,7),true,(141563/1000000)⟩, ⟨areaIndex (1,3,7),true,(211903/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(146639/1000000)⟩, ⟨areaIndex (3,5,9),true,(218623/1000000)⟩, ⟨areaIndex (0,3,7),true,(195023/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(190913/1000000)⟩, ⟨areaIndex (1,2,3),true,(130533/1000000)⟩, ⟨areaIndex (1,2,5),true,(8121/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 9,[20, 371, 19, 374, 43],⟨areaIndex (4,5,7),true,(144793/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 386, 32, 404, 393, 23, 27],⟨areaIndex (0,3,8),true,(85043/500000)⟩⟩,
   .regular ⟨.polynomial 40,[51, 32, 398, 43, 23, 387, 359],⟨areaIndex (1,5,8),true,(116131/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 45, 16, 44, 383, 0, 48],⟨areaIndex (1,8,9),true,(200779/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 17, 43, 16, 13, 381, 49],⟨areaIndex (0,8,9),true,(40507/250000)⟩⟩, .regular ⟨.polynomial 10,[20, 370, 18, 379, 385, 4, 51],⟨areaIndex (2,4,7),true,(6293/40000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 369, 378, 38, 15, 7, 359],⟨areaIndex (3,5,8),true,(138953/1000000)⟩⟩, .regular ⟨.polynomial 12,[411, 44, 29, 399, 410, 38, 364],⟨areaIndex (1,7,8),true,(115329/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 6, 37],⟨areaIndex (0,2,3),false,(188463/250000)⟩⟩, .regular ⟨.polynomial 15,[11, 401, 46],⟨areaIndex (0,4,7),true,(20829/62500)⟩⟩,
   .regular ⟨.polynomial 51,[44, 51, 39],⟨areaIndex (1,2,3),false,(650739/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 5, 385],⟨areaIndex (2,3,4),true,(24493/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(24493/62500)⟩, ⟨areaIndex (1,2,3),false,(650739/1000000)⟩, ⟨areaIndex (0,4,7),true,(20829/62500)⟩,
   ⟨areaIndex (0,2,3),false,(188463/250000)⟩, ⟨areaIndex (1,7,8),true,(115329/1000000)⟩, ⟨areaIndex (3,5,8),true,(138953/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(6293/40000)⟩, ⟨areaIndex (0,8,9),true,(40507/250000)⟩, ⟨areaIndex (1,8,9),true,(200779/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(116131/1000000)⟩, ⟨areaIndex (0,3,8),true,(85043/500000)⟩, ⟨areaIndex (4,5,7),true,(144793/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 54,[52, 389, 5],⟨areaIndex (2,3,5),true,(440583/1000000)⟩⟩, .regular ⟨.polynomial 52,[391, 390, 14],⟨areaIndex (2,4,5),true,(146077/500000)⟩⟩,
   .regular ⟨.polynomial 19,[388, 385, 13],⟨areaIndex (3,4,5),true,(330793/1000000)⟩⟩, .regular ⟨.polynomial 20,[38],⟨areaIndex (0,1,3),false,(295683/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,9),false,(3073/5000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(17167/31250)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(669207/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(353923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[377, 394, 10, 28, 377],⟨areaIndex (0,3,7),false,(422577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[310, 58, 413, 23, 426, 39, 48],⟨areaIndex (1,2,8),true,(76137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[311, 59, 414, 24, 426, 44, 27],⟨areaIndex (1,3,8),true,(16387/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[312, 60, 415, 25, 423, 11, 27],⟨areaIndex (2,3,8),true,(209967/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(209967/1000000)⟩, ⟨areaIndex (1,3,8),true,(16387/62500)⟩, ⟨areaIndex (1,2,8),true,(76137/500000)⟩,
   ⟨areaIndex (0,3,7),false,(422577/1000000)⟩, ⟨areaIndex (2,3,4),false,(353923/500000)⟩, ⟨areaIndex (2,3,5),false,(669207/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(17167/31250)⟩, ⟨areaIndex (3,4,9),false,(3073/5000)⟩, ⟨areaIndex (0,1,3),false,(295683/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(330793/1000000)⟩, ⟨areaIndex (2,4,5),true,(146077/500000)⟩, ⟨areaIndex (2,3,5),true,(440583/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[313, 61, 416, 26, 33, 396, 393],⟨areaIndex (3,8,9),true,(73911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[377, 388, 20, 57, 48, 10, 397],⟨areaIndex (3,4,8),true,(83369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[378, 389, 21, 58, 16, 25, 391],⟨areaIndex (4,7,8),true,(63961/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[374, 1, 412, 4, 432, 18, 387],⟨areaIndex (0,2,8),false,(242367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[375, 2, 413, 5, 431, 51],⟨areaIndex (0,4,8),true,(22531/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[376, 3, 414, 6, 18, 379],⟨areaIndex (1,2,8),false,(473551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[376, 23, 27, 7, 419, 410, 43],⟨areaIndex (2,8,9),true,(6397/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[57, 4, 23, 416, 433, 427, 50],⟨areaIndex (0,5,8),true,(65527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[374, 395, 28, 29, 37, 403, 401],⟨areaIndex (3,7,8),true,(52257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 26, 410, 9, 438, 437, 435],⟨areaIndex (0,1,8),true,(50541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 27, 411, 10, 15],⟨areaIndex (2,3,8),false,(218627/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 28, 412, 11, 21, 20],⟨areaIndex (4,5,8),true,(13329/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(13329/125000)⟩, ⟨areaIndex (2,3,8),false,(218627/500000)⟩, ⟨areaIndex (0,1,8),true,(50541/500000)⟩,
   ⟨areaIndex (3,7,8),true,(52257/500000)⟩, ⟨areaIndex (0,5,8),true,(65527/500000)⟩, ⟨areaIndex (2,8,9),true,(6397/40000)⟩,
   ⟨areaIndex (1,2,8),false,(473551/1000000)⟩, ⟨areaIndex (0,4,8),true,(22531/200000)⟩, ⟨areaIndex (0,2,8),false,(242367/500000)⟩,
   ⟨areaIndex (4,7,8),true,(63961/500000)⟩, ⟨areaIndex (3,4,8),true,(83369/250000)⟩, ⟨areaIndex (3,8,9),true,(73911/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[374, 35, 407, 410, 46, 54, 47],⟨areaIndex (1,2,7),true,(89101/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[375, 36, 408, 411, 384, 40],⟨areaIndex (1,4,7),false,(142181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[376, 37, 409, 412, 26, 25],⟨areaIndex (2,3,7),true,(141957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[22, 404, 408, 413, 32, 3, 402],⟨areaIndex (5,7,8),true,(1594/15625)⟩⟩,
   .regular ⟨.polynomial 26,[432, 7],⟨areaIndex (0,3,4),true,(176091/250000)⟩⟩, .regular ⟨.polynomial 27,[33, 8],⟨areaIndex (1,3,4),true,(726693/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[40, 10, 35],⟨areaIndex (0,3,5),true,(440093/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 435, 16],⟨areaIndex (0,4,7),true,(333577/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 436, 4],⟨areaIndex (0,5,7),true,(32607/100000)⟩⟩, .regular ⟨.polynomial 31,[23, 430, 423],⟨areaIndex (1,2,4),true,(169137/500000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 43, 39],⟨areaIndex (1,3,5),true,(129319/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 41, 421],⟨areaIndex (2,3,4),true,(196141/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(196141/500000)⟩, ⟨areaIndex (1,3,5),true,(129319/250000)⟩, ⟨areaIndex (1,2,4),true,(169137/500000)⟩,
   ⟨areaIndex (0,5,7),true,(32607/100000)⟩, ⟨areaIndex (0,4,7),true,(333577/1000000)⟩, ⟨areaIndex (0,3,5),true,(440093/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(726693/1000000)⟩, ⟨areaIndex (0,3,4),true,(176091/250000)⟩, ⟨areaIndex (5,7,8),true,(1594/15625)⟩,
   ⟨areaIndex (2,3,7),true,(141957/1000000)⟩, ⟨areaIndex (1,4,7),false,(142181/250000)⟩, ⟨areaIndex (1,2,7),true,(89101/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 53,[24, 425, 41],⟨areaIndex (2,3,5),true,(1381/3125)⟩⟩, .regular ⟨.polynomial 47,[427, 426, 13],⟨areaIndex (2,4,5),true,(36579/125000)⟩⟩,
   .regular ⟨.polynomial 33,[427, 19, 413],⟨areaIndex (2,5,9),true,(13837/40000)⟩⟩, .regular ⟨.polynomial 34,[456, 8, 453, 451, 35],⟨areaIndex (0,2,5),true,(21719/100000)⟩⟩,
   .regular ⟨.polynomial 35,[457, 5, 454, 62, 36],⟨areaIndex (1,2,5),true,(25469/125000)⟩⟩, .regular ⟨.polynomial 2,[7, 59, 442, 11, 396],⟨areaIndex (1,2,3),true,(32759/250000)⟩⟩,
   .regular ⟨.polynomial 3,[454, 426, 13, 434, 34],⟨areaIndex (0,3,9),true,(95627/500000)⟩⟩, .regular ⟨.polynomial 4,[14, 426, 12, 429, 393],⟨areaIndex (0,3,7),true,(97579/500000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 428, 1, 41, 413],⟨areaIndex (3,5,9),true,(219183/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 429, 15, 437, 37],⟨areaIndex (1,3,9),true,(36781/250000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 429, 11, 432, 396],⟨areaIndex (1,3,7),true,(212127/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 430, 10, 433, 397],⟨areaIndex (2,3,7),true,(35563/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(35563/250000)⟩, ⟨areaIndex (1,3,7),true,(212127/1000000)⟩, ⟨areaIndex (1,3,9),true,(36781/250000)⟩,
   ⟨areaIndex (3,5,9),true,(219183/1000000)⟩, ⟨areaIndex (0,3,7),true,(97579/500000)⟩, ⟨areaIndex (0,3,9),true,(95627/500000)⟩,
   ⟨areaIndex (1,2,3),true,(32759/250000)⟩, ⟨areaIndex (1,2,5),true,(25469/125000)⟩, ⟨areaIndex (0,2,5),true,(21719/100000)⟩,
   ⟨areaIndex (2,5,9),true,(13837/40000)⟩, ⟨areaIndex (2,4,5),true,(36579/125000)⟩, ⟨areaIndex (2,3,5),true,(1381/3125)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 7,[463, 45, 456, 18, 417],⟨areaIndex (1,4,5),true,(60403/500000)⟩⟩, .regular ⟨.polynomial 8,[464, 35, 20, 446, 408],⟨areaIndex (0,4,8),true,(5633/50000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 55, 439, 47, 43],⟨areaIndex (4,5,8),true,(26683/250000)⟩⟩, .regular ⟨.polynomial 38,[13, 6, 12, 48, 44],⟨areaIndex (4,5,9),true,(266837/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 435, 19, 438, 43],⟨areaIndex (4,5,7),true,(145173/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 450, 32, 468, 457, 23, 27],⟨areaIndex (0,3,8),true,(21271/125000)⟩⟩,
   .regular ⟨.polynomial 40,[51, 32, 462, 43, 23, 451, 423],⟨areaIndex (1,5,8),true,(58167/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 45, 16, 44, 447, 0, 48],⟨areaIndex (1,8,9),true,(50393/250000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 17, 43, 16, 13, 445, 49],⟨areaIndex (0,8,9),true,(40629/250000)⟩⟩, .regular ⟨.polynomial 10,[20, 434, 18, 443, 449, 4, 51],⟨areaIndex (2,4,7),true,(157953/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 433, 442, 38, 15, 7, 423],⟨areaIndex (3,5,8),true,(139163/1000000)⟩⟩, .regular ⟨.polynomial 12,[475, 44, 29, 463, 474, 38, 428],⟨areaIndex (1,7,8),true,(115411/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(115411/1000000)⟩, ⟨areaIndex (3,5,8),true,(139163/1000000)⟩, ⟨areaIndex (2,4,7),true,(157953/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(40629/250000)⟩, ⟨areaIndex (1,8,9),true,(50393/250000)⟩, ⟨areaIndex (1,5,8),true,(58167/500000)⟩,
   ⟨areaIndex (0,3,8),true,(21271/125000)⟩, ⟨areaIndex (4,5,7),true,(145173/1000000)⟩, ⟨areaIndex (4,5,9),true,(266837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(26683/250000)⟩, ⟨areaIndex (0,4,8),true,(5633/50000)⟩, ⟨areaIndex (1,4,5),true,(60403/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 44,[44, 6, 37],⟨areaIndex (0,2,3),false,(37591/50000)⟩⟩, .regular ⟨.polynomial 15,[11, 465, 46],⟨areaIndex (0,4,7),true,(166791/500000)⟩⟩,
   .regular ⟨.polynomial 51,[44, 51, 39],⟨areaIndex (1,2,3),false,(648613/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 5, 449],⟨areaIndex (2,3,4),true,(78641/200000)⟩⟩,
   .regular ⟨.polynomial 54,[52, 453, 5],⟨areaIndex (2,3,5),true,(44213/100000)⟩⟩, .regular ⟨.polynomial 52,[455, 454, 14],⟨areaIndex (2,4,5),true,(73183/250000)⟩⟩,
   .regular ⟨.polynomial 19,[452, 449, 13],⟨areaIndex (3,4,5),true,(331173/1000000)⟩⟩, .regular ⟨.polynomial 20,[38],⟨areaIndex (0,1,3),false,(73909/250000)⟩⟩,
   .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,9),false,(6133/10000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(137241/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(668827/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(176817/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(176817/250000)⟩, ⟨areaIndex (2,3,5),false,(668827/1000000)⟩, ⟨areaIndex (3,5,9),false,(137241/250000)⟩,
   ⟨areaIndex (3,4,9),false,(6133/10000)⟩, ⟨areaIndex (0,1,3),false,(73909/250000)⟩, ⟨areaIndex (3,4,5),true,(331173/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(73183/250000)⟩, ⟨areaIndex (2,3,5),true,(44213/100000)⟩, ⟨areaIndex (2,3,4),true,(78641/200000)⟩,
   ⟨areaIndex (1,2,3),false,(648613/1000000)⟩, ⟨areaIndex (0,4,7),true,(166791/500000)⟩, ⟨areaIndex (0,2,3),false,(37591/50000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[441, 458, 10, 28, 441],⟨areaIndex (0,3,7),false,(422259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[374, 58, 477, 23, 490, 39, 48],⟨areaIndex (1,2,8),true,(19079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[375, 59, 478, 24, 490, 44, 27],⟨areaIndex (1,3,8),true,(262281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[376, 60, 479, 25, 487, 11, 27],⟨areaIndex (2,3,8),true,(210659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[377, 61, 480, 26, 33, 460, 457],⟨areaIndex (3,8,9),true,(73977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[441, 452, 20, 57, 48, 10, 461],⟨areaIndex (3,4,8),true,(333579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[442, 453, 21, 58, 16, 25, 455],⟨areaIndex (4,7,8),true,(64027/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[438, 1, 476, 4, 496, 18, 451],⟨areaIndex (0,2,8),false,(242207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[439, 2, 477, 5, 495, 51],⟨areaIndex (0,4,8),true,(3521/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[440, 3, 478, 6, 18, 443],⟨areaIndex (1,2,8),false,(473241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[440, 23, 27, 7, 483, 474, 43],⟨areaIndex (2,8,9),true,(31999/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[57, 4, 23, 480, 497, 491, 50],⟨areaIndex (0,5,8),true,(16389/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(16389/125000)⟩, ⟨areaIndex (2,8,9),true,(31999/200000)⟩, ⟨areaIndex (1,2,8),false,(473241/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3521/31250)⟩, ⟨areaIndex (0,2,8),false,(242207/500000)⟩, ⟨areaIndex (4,7,8),true,(64027/500000)⟩,
   ⟨areaIndex (3,4,8),true,(333579/1000000)⟩, ⟨areaIndex (3,8,9),true,(73977/500000)⟩, ⟨areaIndex (2,3,8),true,(210659/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(262281/1000000)⟩, ⟨areaIndex (1,2,8),true,(19079/125000)⟩, ⟨areaIndex (0,3,7),false,(422259/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[438, 459, 28, 29, 37, 467, 465],⟨areaIndex (3,7,8),true,(20907/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 26, 474, 9, 502, 501, 499],⟨areaIndex (0,1,8),true,(101087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 27, 475, 10, 15],⟨areaIndex (2,3,8),false,(54583/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 28, 476, 11, 21, 20],⟨areaIndex (4,5,8),true,(53479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[438, 35, 471, 474, 46, 54, 47],⟨areaIndex (1,2,7),true,(7151/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[439, 36, 472, 475, 448, 40],⟨areaIndex (1,4,7),false,(284351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[440, 37, 473, 476, 26, 25],⟨areaIndex (2,3,7),true,(28489/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[22, 468, 472, 477, 32, 3, 466],⟨areaIndex (5,7,8),true,(25529/250000)⟩⟩,
   .regular ⟨.polynomial 26,[496, 7],⟨areaIndex (0,3,4),true,(140877/200000)⟩⟩, .regular ⟨.polynomial 27,[33, 8],⟨areaIndex (1,3,4),true,(181699/250000)⟩⟩,
   .regular ⟨.polynomial 28,[40, 10, 35],⟨areaIndex (0,3,5),true,(440443/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 499, 16],⟨areaIndex (0,4,7),true,(166863/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(166863/500000)⟩, ⟨areaIndex (0,3,5),true,(440443/1000000)⟩, ⟨areaIndex (1,3,4),true,(181699/250000)⟩,
   ⟨areaIndex (0,3,4),true,(140877/200000)⟩, ⟨areaIndex (5,7,8),true,(25529/250000)⟩, ⟨areaIndex (2,3,7),true,(28489/200000)⟩,
   ⟨areaIndex (1,4,7),false,(284351/500000)⟩, ⟨areaIndex (1,2,7),true,(7151/40000)⟩, ⟨areaIndex (4,5,8),true,(53479/500000)⟩,
   ⟨areaIndex (2,3,8),false,(54583/125000)⟩, ⟨areaIndex (0,1,8),true,(101087/1000000)⟩, ⟨areaIndex (3,7,8),true,(20907/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 30,[12, 500, 4],⟨areaIndex (0,5,7),true,(81557/250000)⟩⟩, .regular ⟨.polynomial 31,[23, 494, 487],⟨areaIndex (1,2,4),true,(42329/125000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 43, 39],⟨areaIndex (1,3,5),true,(258889/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 41, 485],⟨areaIndex (2,3,4),true,(196699/500000)⟩⟩,
   .regular ⟨.polynomial 53,[24, 489, 41],⟨areaIndex (2,3,5),true,(221411/500000)⟩⟩, .regular ⟨.polynomial 47,[491, 490, 13],⟨areaIndex (2,4,5),true,(146479/500000)⟩⟩,
   .regular ⟨.polynomial 33,[491, 19, 477],⟨areaIndex (2,5,9),true,(69199/200000)⟩⟩, .regular ⟨.polynomial 34,[520, 8, 517, 515, 35],⟨areaIndex (0,2,5),true,(43467/200000)⟩⟩,
   .regular ⟨.polynomial 35,[521, 5, 518, 62, 36],⟨areaIndex (1,2,5),true,(204101/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 59, 506, 11, 460],⟨areaIndex (1,2,3),true,(131289/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[518, 490, 13, 498, 34],⟨areaIndex (0,3,9),true,(191413/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 490, 12, 493, 457],⟨areaIndex (0,3,7),true,(195221/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(195221/1000000)⟩, ⟨areaIndex (0,3,9),true,(191413/1000000)⟩, ⟨areaIndex (1,2,3),true,(131289/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(204101/1000000)⟩, ⟨areaIndex (0,2,5),true,(43467/200000)⟩, ⟨areaIndex (2,5,9),true,(69199/200000)⟩,
   ⟨areaIndex (2,4,5),true,(146479/500000)⟩, ⟨areaIndex (2,3,5),true,(221411/500000)⟩, ⟨areaIndex (2,3,4),true,(196699/500000)⟩,
   ⟨areaIndex (1,3,5),true,(258889/500000)⟩, ⟨areaIndex (1,2,4),true,(42329/125000)⟩, ⟨areaIndex (0,5,7),true,(81557/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 48,[13, 492, 1, 41, 477],⟨areaIndex (3,5,9),true,(43889/200000)⟩⟩, .regular ⟨.polynomial 36,[3, 493, 15, 501, 37],⟨areaIndex (1,3,9),true,(73679/500000)⟩⟩,
   .regular ⟨.polynomial 5,[16, 493, 11, 496, 460],⟨areaIndex (1,3,7),true,(212231/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 494, 10, 497, 461],⟨areaIndex (2,3,7),true,(35649/250000)⟩⟩,
   .regular ⟨.polynomial 7,[527, 45, 520, 18, 481],⟨areaIndex (1,4,5),true,(24173/200000)⟩⟩, .regular ⟨.polynomial 8,[528, 35, 20, 510, 472],⟨areaIndex (0,4,8),true,(56337/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 55, 503, 47, 43],⟨areaIndex (4,5,8),true,(21401/200000)⟩⟩, .regular ⟨.polynomial 38,[13, 6, 12, 48, 44],⟨areaIndex (4,5,9),true,(267441/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 499, 19, 502, 43],⟨areaIndex (4,5,7),true,(2907/20000)⟩⟩, .regular ⟨.polynomial 39,[9, 514, 32, 532, 521, 23, 27],⟨areaIndex (0,3,8),true,(34041/200000)⟩⟩,
   .regular ⟨.polynomial 40,[51, 32, 526, 43, 23, 515, 487],⟨areaIndex (1,5,8),true,(11643/100000)⟩⟩, .regular ⟨.polynomial 41,[10, 45, 16, 44, 511, 0, 48],⟨areaIndex (1,8,9),true,(4039/20000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(4039/20000)⟩, ⟨areaIndex (1,5,8),true,(11643/100000)⟩, ⟨areaIndex (0,3,8),true,(34041/200000)⟩,
   ⟨areaIndex (4,5,7),true,(2907/20000)⟩, ⟨areaIndex (4,5,9),true,(267441/1000000)⟩, ⟨areaIndex (4,5,8),true,(21401/200000)⟩,
   ⟨areaIndex (0,4,8),true,(56337/500000)⟩, ⟨areaIndex (1,4,5),true,(24173/200000)⟩, ⟨areaIndex (2,3,7),true,(35649/250000)⟩,
   ⟨areaIndex (1,3,7),true,(212231/1000000)⟩, ⟨areaIndex (1,3,9),true,(73679/500000)⟩, ⟨areaIndex (3,5,9),true,(43889/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 42,[2, 17, 43, 16, 13, 509, 49],⟨areaIndex (0,8,9),true,(162743/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 498, 18, 507, 513, 4, 51],⟨areaIndex (2,4,7),true,(158257/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 497, 506, 38, 15, 7, 487],⟨areaIndex (3,5,8),true,(69631/500000)⟩⟩, .regular ⟨.polynomial 12,[539, 44, 29, 527, 538, 38, 492],⟨areaIndex (1,7,8),true,(14431/125000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 6, 37],⟨areaIndex (0,2,3),false,(750873/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 529, 46],⟨areaIndex (0,4,7),true,(10429/31250)⟩⟩,
   .regular ⟨.polynomial 51,[44, 51, 39],⟨areaIndex (1,2,3),false,(80953/125000)⟩⟩, .regular ⟨.polynomial 18,[15, 5, 513],⟨areaIndex (2,3,4),true,(393853/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[52, 517, 5],⟨areaIndex (2,3,5),true,(442921/1000000)⟩⟩, .regular ⟨.polynomial 52,[519, 518, 14],⟨areaIndex (2,4,5),true,(58601/200000)⟩⟩,
   .regular ⟨.polynomial 19,[516, 513, 13],⟨areaIndex (3,4,5),true,(6627/20000)⟩⟩, .regular ⟨.polynomial 20,[38],⟨areaIndex (0,1,3),false,(59123/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(59123/200000)⟩, ⟨areaIndex (3,4,5),true,(6627/20000)⟩, ⟨areaIndex (2,4,5),true,(58601/200000)⟩,
   ⟨areaIndex (2,3,5),true,(442921/1000000)⟩, ⟨areaIndex (2,3,4),true,(393853/1000000)⟩, ⟨areaIndex (1,2,3),false,(80953/125000)⟩,
   ⟨areaIndex (0,4,7),true,(10429/31250)⟩, ⟨areaIndex (0,2,3),false,(750873/1000000)⟩, ⟨areaIndex (1,7,8),true,(14431/125000)⟩,
   ⟨areaIndex (3,5,8),true,(69631/500000)⟩, ⟨areaIndex (2,4,7),true,(158257/1000000)⟩, ⟨areaIndex (0,8,9),true,(162743/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,9),false,(76587/125000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (3,5,9),false,(548787/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(13373/20000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(141399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[505, 522, 10, 28, 505],⟨areaIndex (0,3,7),false,(422113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[438, 58, 541, 23, 554, 39, 48],⟨areaIndex (1,2,8),true,(76407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[439, 59, 542, 24, 554, 44, 27],⟨areaIndex (1,3,8),true,(131161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[440, 60, 543, 25, 551, 11, 27],⟨areaIndex (2,3,8),true,(211/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[441, 61, 544, 26, 33, 524, 521],⟨areaIndex (3,8,9),true,(29603/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[505, 516, 20, 57, 48, 10, 525],⟨areaIndex (3,4,8),true,(83407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[506, 517, 21, 58, 16, 25, 519],⟨areaIndex (4,7,8),true,(32029/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[502, 1, 540, 4, 560, 18, 515],⟨areaIndex (0,2,8),false,(96853/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(96853/200000)⟩, ⟨areaIndex (4,7,8),true,(32029/250000)⟩, ⟨areaIndex (3,4,8),true,(83407/250000)⟩,
   ⟨areaIndex (3,8,9),true,(29603/200000)⟩, ⟨areaIndex (2,3,8),true,(211/1000)⟩, ⟨areaIndex (1,3,8),true,(131161/500000)⟩,
   ⟨areaIndex (1,2,8),true,(76407/500000)⟩, ⟨areaIndex (0,3,7),false,(422113/1000000)⟩, ⟨areaIndex (2,3,4),false,(141399/200000)⟩,
   ⟨areaIndex (2,3,5),false,(13373/20000)⟩, ⟨areaIndex (3,5,9),false,(548787/1000000)⟩, ⟨areaIndex (3,4,9),false,(76587/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[503, 2, 541, 5, 559, 51],⟨areaIndex (0,4,8),true,(2817/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[504, 3, 542, 6, 558, 512, 510],⟨areaIndex (0,8,9),false,(507429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[505, 4, 543, 7, 19, 508],⟨areaIndex (1,2,8),false,(94619/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[505, 24, 28, 8, 548, 539, 44],⟨areaIndex (2,8,9),true,(20003/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[58, 5, 24, 545, 562, 556, 51],⟨areaIndex (0,5,8),true,(131139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[503, 524, 29, 30, 38, 532, 530],⟨areaIndex (3,7,8),true,(20909/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 27, 539, 10, 567, 566, 564],⟨areaIndex (0,1,8),true,(101089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[16, 28, 540, 11, 16],⟨areaIndex (2,3,8),false,(109097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[17, 29, 541, 12, 504, 18],⟨areaIndex (3,8,9),false,(89961/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[18, 30, 542, 13, 23, 22],⟨areaIndex (4,5,8),true,(107111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[504, 37, 537, 540, 48, 56, 49],⟨areaIndex (1,2,7),true,(89531/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[505, 38, 538, 541, 514, 42],⟨areaIndex (1,4,7),false,(142173/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(142173/250000)⟩, ⟨areaIndex (1,2,7),true,(89531/500000)⟩, ⟨areaIndex (4,5,8),true,(107111/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(89961/200000)⟩, ⟨areaIndex (2,3,8),false,(109097/250000)⟩, ⟨areaIndex (0,1,8),true,(101089/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20909/200000)⟩, ⟨areaIndex (0,5,8),true,(131139/1000000)⟩, ⟨areaIndex (2,8,9),true,(20003/125000)⟩,
   ⟨areaIndex (1,2,8),false,(94619/200000)⟩, ⟨areaIndex (0,8,9),false,(507429/1000000)⟩, ⟨areaIndex (0,4,8),true,(2817/25000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[506, 39, 539, 542, 28, 27],⟨areaIndex (2,3,7),true,(14269/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[24, 534, 538, 543, 34, 3, 532],⟨areaIndex (5,7,8),true,(102163/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[562, 8],⟨areaIndex (0,3,4),true,(140879/200000)⟩⟩, .regular ⟨.polynomial 27,[35, 9],⟨areaIndex (1,3,4),true,(726843/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[42, 11, 37],⟨areaIndex (0,3,5),true,(220303/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 565, 18],⟨areaIndex (0,4,7),true,(83449/250000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 566, 4],⟨areaIndex (0,5,7),true,(163151/500000)⟩⟩, .regular ⟨.polynomial 31,[25, 560, 553],⟨areaIndex (1,2,4),true,(169407/500000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 45, 41],⟨areaIndex (1,3,5),true,(259007/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 43, 551],⟨areaIndex (2,3,4),true,(393947/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 555, 43],⟨areaIndex (2,3,5),true,(221631/500000)⟩⟩, .regular ⟨.polynomial 47,[557, 556, 13],⟨areaIndex (2,4,5),true,(293111/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(293111/1000000)⟩, ⟨areaIndex (2,3,5),true,(221631/500000)⟩, ⟨areaIndex (2,3,4),true,(393947/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(259007/500000)⟩, ⟨areaIndex (1,2,4),true,(169407/500000)⟩, ⟨areaIndex (0,5,7),true,(163151/500000)⟩,
   ⟨areaIndex (0,4,7),true,(83449/250000)⟩, ⟨areaIndex (0,3,5),true,(220303/500000)⟩, ⟨areaIndex (1,3,4),true,(726843/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(140879/200000)⟩, ⟨areaIndex (5,7,8),true,(102163/1000000)⟩, ⟨areaIndex (2,3,7),true,(14269/100000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 33,[557, 20, 543],⟨areaIndex (2,5,9),true,(43253/125000)⟩⟩, .regular ⟨.polynomial 34,[586, 8, 583, 581, 37],⟨areaIndex (0,2,5),true,(108701/500000)⟩⟩,
   .regular ⟨.polynomial 55,[587, 52, 19, 582, 38],⟨areaIndex (0,2,8),true,(139187/1000000)⟩⟩, .regular ⟨.polynomial 35,[588, 6, 585, 65, 39],⟨areaIndex (1,2,5),true,(204269/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 62, 573, 12, 527],⟨areaIndex (1,2,3),true,(131413/1000000)⟩⟩, .regular ⟨.polynomial 3,[585, 557, 14, 565, 37],⟨areaIndex (0,3,9),true,(2992/15625)⟩⟩,
   .regular ⟨.polynomial 4,[15, 557, 13, 560, 524],⟨areaIndex (0,3,7),true,(195251/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 559, 1, 44, 544],⟨areaIndex (3,5,9),true,(13723/62500)⟩⟩,
   .regular ⟨.polynomial 36,[3, 560, 16, 568, 40],⟨areaIndex (1,3,9),true,(14747/100000)⟩⟩, .regular ⟨.polynomial 5,[17, 560, 12, 563, 527],⟨areaIndex (1,3,7),true,(212279/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 561, 11, 564, 528],⟨areaIndex (2,3,7),true,(28553/200000)⟩⟩, .regular ⟨.polynomial 7,[594, 48, 587, 19, 548],⟨areaIndex (1,4,5),true,(30223/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(30223/250000)⟩, ⟨areaIndex (2,3,7),true,(28553/200000)⟩, ⟨areaIndex (1,3,7),true,(212279/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(14747/100000)⟩, ⟨areaIndex (3,5,9),true,(13723/62500)⟩, ⟨areaIndex (0,3,7),true,(195251/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(2992/15625)⟩, ⟨areaIndex (1,2,3),true,(131413/1000000)⟩, ⟨areaIndex (1,2,5),true,(204269/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(139187/1000000)⟩, ⟨areaIndex (0,2,5),true,(108701/500000)⟩, ⟨areaIndex (2,5,9),true,(43253/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 8,[595, 38, 21, 577, 539],⟨areaIndex (0,4,8),true,(112681/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 58, 570, 50, 46],⟨areaIndex (4,5,8),true,(107133/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 6, 13, 51, 47],⟨areaIndex (4,5,9),true,(133861/500000)⟩⟩, .regular ⟨.polynomial 9,[21, 566, 20, 569, 46],⟨areaIndex (4,5,7),true,(18179/125000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 581, 34, 599, 588, 24, 28],⟨areaIndex (0,3,8),true,(170223/1000000)⟩⟩, .regular ⟨.polynomial 40,[54, 34, 593, 46, 24, 582, 554],⟨areaIndex (1,5,8),true,(58237/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 48, 17, 47, 578, 0, 51],⟨areaIndex (1,8,9),true,(20213/100000)⟩⟩, .regular ⟨.polynomial 42,[2, 18, 46, 17, 13, 576, 52],⟨areaIndex (0,8,9),true,(5089/31250)⟩⟩,
   .regular ⟨.polynomial 10,[21, 565, 19, 574, 580, 4, 54],⟨areaIndex (2,4,7),true,(158401/1000000)⟩⟩, .regular ⟨.polynomial 11,[30, 564, 573, 40, 15, 7, 554],⟨areaIndex (3,5,8),true,(139309/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[606, 47, 30, 594, 605, 40, 559],⟨areaIndex (1,7,8),true,(57733/500000)⟩⟩, .regular ⟨.polynomial 44,[47, 6, 39],⟨areaIndex (0,2,3),false,(75043/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(75043/100000)⟩, ⟨areaIndex (1,7,8),true,(57733/500000)⟩, ⟨areaIndex (3,5,8),true,(139309/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(158401/1000000)⟩, ⟨areaIndex (0,8,9),true,(5089/31250)⟩, ⟨areaIndex (1,8,9),true,(20213/100000)⟩,
   ⟨areaIndex (1,5,8),true,(58237/500000)⟩, ⟨areaIndex (0,3,8),true,(170223/1000000)⟩, ⟨areaIndex (4,5,7),true,(18179/125000)⟩,
   ⟨areaIndex (4,5,9),true,(133861/500000)⟩, ⟨areaIndex (4,5,8),true,(107133/1000000)⟩, ⟨areaIndex (0,4,8),true,(112681/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 56,[7, 46, 39],⟨areaIndex (0,3,9),false,(787011/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 597, 50],⟨areaIndex (0,4,7),true,(333797/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[47, 55, 42],⟨areaIndex (1,2,3),false,(647161/1000000)⟩⟩, .regular ⟨.polynomial 18,[16, 6, 581],⟨areaIndex (2,3,4),true,(197083/500000)⟩⟩,
   .regular ⟨.polynomial 54,[56, 585, 6],⟨areaIndex (2,3,5),true,(443309/1000000)⟩⟩, .regular ⟨.polynomial 52,[587, 586, 15],⟨areaIndex (2,4,5),true,(293133/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[584, 581, 14],⟨areaIndex (3,4,5),true,(41429/125000)⟩⟩, .regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,3),false,(59121/200000)⟩⟩,
   .regular ⟨.polynomial 57,[40],⟨areaIndex (0,1,4),false,(273157/1000000)⟩⟩, .regular ⟨.polynomial 21,[18],⟨areaIndex (3,4,9),false,(122483/200000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (3,5,9),false,(109741/200000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,5),false,(83571/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(83571/125000)⟩, ⟨areaIndex (3,5,9),false,(109741/200000)⟩, ⟨areaIndex (3,4,9),false,(122483/200000)⟩,
   ⟨areaIndex (0,1,4),false,(273157/1000000)⟩, ⟨areaIndex (0,1,3),false,(59121/200000)⟩, ⟨areaIndex (3,4,5),true,(41429/125000)⟩,
   ⟨areaIndex (2,4,5),true,(293133/1000000)⟩, ⟨areaIndex (2,3,5),true,(443309/1000000)⟩, ⟨areaIndex (2,3,4),true,(197083/500000)⟩,
   ⟨areaIndex (1,2,3),false,(647161/1000000)⟩, ⟨areaIndex (0,4,7),true,(333797/1000000)⟩, ⟨areaIndex (0,3,9),false,(787011/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(302917/500000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,3,4),false,(706867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[575, 592, 12, 31, 575],⟨areaIndex (0,3,7),false,(105511/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[576, 65, 26, 22, 7, 6],⟨areaIndex (0,1,8),false,(174919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, false⟩,[577, 66, 27, 23, 576, 574],⟨areaIndex (0,5,8),false,(456579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[510, 66, 613, 28, 626, 45, 54],⟨areaIndex (1,2,8),true,(76453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[511, 67, 614, 29, 626, 50, 32],⟨areaIndex (1,3,8),true,(262341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[512, 68, 615, 30, 623, 15, 32],⟨areaIndex (2,3,8),true,(105583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[513, 69, 616, 31, 38, 596, 593],⟨areaIndex (3,8,9),true,(37011/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[577, 588, 25, 64, 54, 14, 597],⟨areaIndex (3,4,8),true,(6673/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[578, 589, 26, 65, 20, 30, 591],⟨areaIndex (4,7,8),true,(25629/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[574, 1, 612, 4, 632, 23, 587],⟨areaIndex (0,2,8),false,(121049/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(121049/250000)⟩, ⟨areaIndex (4,7,8),true,(25629/200000)⟩, ⟨areaIndex (3,4,8),true,(6673/20000)⟩,
   ⟨areaIndex (3,8,9),true,(37011/250000)⟩, ⟨areaIndex (2,3,8),true,(105583/500000)⟩, ⟨areaIndex (1,3,8),true,(262341/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(76453/500000)⟩, ⟨areaIndex (0,5,8),false,(456579/1000000)⟩, ⟨areaIndex (0,1,8),false,(174919/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(105511/250000)⟩, ⟨areaIndex (2,3,4),false,(706867/1000000)⟩, ⟨areaIndex (2,4,5),false,(302917/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[575, 2, 613, 5, 631, 57],⟨areaIndex (0,4,8),true,(28171/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[576, 3, 614, 6, 630, 24, 582],⟨areaIndex (0,8,9),false,(7928/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[577, 4, 615, 7, 23, 580],⟨areaIndex (1,2,8),false,(118257/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[577, 29, 33, 8, 620, 611, 50],⟨areaIndex (2,8,9),true,(160037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[64, 5, 29, 617, 634, 628, 57],⟨areaIndex (0,5,8),true,(8197/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[575, 596, 34, 35, 43, 604, 602],⟨areaIndex (3,7,8),true,(2091/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 32, 611, 10, 639, 638, 636],⟨areaIndex (0,1,8),true,(10109/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[19, 33, 612, 11, 19],⟨areaIndex (2,3,8),false,(436259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[20, 34, 613, 12, 576, 21],⟨areaIndex (3,8,9),false,(112433/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[21, 35, 614, 13, 27, 26],⟨areaIndex (4,5,8),true,(107183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[576, 42, 609, 612, 53, 62, 54],⟨areaIndex (1,2,7),true,(179203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[577, 43, 610, 613, 586, 47],⟨areaIndex (1,4,7),false,(35543/62500)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(35543/62500)⟩, ⟨areaIndex (1,2,7),true,(179203/1000000)⟩, ⟨areaIndex (4,5,8),true,(107183/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(112433/250000)⟩, ⟨areaIndex (2,3,8),false,(436259/1000000)⟩, ⟨areaIndex (0,1,8),true,(10109/100000)⟩,
   ⟨areaIndex (3,7,8),true,(2091/20000)⟩, ⟨areaIndex (0,5,8),true,(8197/62500)⟩, ⟨areaIndex (2,8,9),true,(160037/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(118257/250000)⟩, ⟨areaIndex (0,8,9),false,(7928/15625)⟩, ⟨areaIndex (0,4,8),true,(28171/250000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[578, 44, 611, 614, 32, 31],⟨areaIndex (2,3,7),true,(14281/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[579, 45, 612, 615, 23, 31],⟨areaIndex (2,4,7),false,(103951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[580, 46, 613, 616, 26, 25],⟨areaIndex (2,5,7),false,(543863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[29, 608, 612, 617, 41, 5, 606],⟨areaIndex (5,7,8),true,(51093/500000)⟩⟩,
   .regular ⟨.polynomial 26,[636, 10],⟨areaIndex (0,3,4),true,(1761/2500)⟩⟩, .regular ⟨.polynomial 27,[42, 11],⟨areaIndex (1,3,4),true,(363433/500000)⟩⟩,
   .regular ⟨.polynomial 58,[63, 17, 624],⟨areaIndex (0,2,4),true,(344871/1000000)⟩⟩, .regular ⟨.polynomial 28,[50, 14, 45],⟨areaIndex (0,3,5),true,(110171/250000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 640, 21],⟨areaIndex (0,4,7),true,(333829/1000000)⟩⟩, .regular ⟨.polynomial 29,[538, 641, 22],⟨areaIndex (0,4,8),false,(16117/50000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 642, 6],⟨areaIndex (0,5,7),true,(163169/500000)⟩⟩, .regular ⟨.polynomial 31,[29, 636, 629],⟨areaIndex (1,2,4),true,(169453/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(169453/500000)⟩, ⟨areaIndex (0,5,7),true,(163169/500000)⟩, ⟨areaIndex (0,4,8),false,(16117/50000)⟩,
   ⟨areaIndex (0,4,7),true,(333829/1000000)⟩, ⟨areaIndex (0,3,5),true,(110171/250000)⟩, ⟨areaIndex (0,2,4),true,(344871/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(363433/500000)⟩, ⟨areaIndex (0,3,4),true,(1761/2500)⟩, ⟨areaIndex (5,7,8),true,(51093/500000)⟩,
   ⟨areaIndex (2,5,7),false,(543863/1000000)⟩, ⟨areaIndex (2,4,7),false,(103951/250000)⟩, ⟨areaIndex (2,3,7),true,(14281/100000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 46,[29, 54, 50],⟨areaIndex (1,3,5),true,(129531/250000)⟩⟩, .regular ⟨.polynomial 32,[12, 52, 627],⟨areaIndex (2,3,4),true,(394211/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[30, 631, 52],⟨areaIndex (2,3,5),true,(17739/40000)⟩⟩, .regular ⟨.polynomial 47,[633, 632, 17],⟨areaIndex (2,4,5),true,(293183/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[633, 24, 619],⟨areaIndex (2,5,9),true,(346037/1000000)⟩⟩, .regular ⟨.polynomial 34,[662, 9, 659, 657, 45],⟨areaIndex (0,2,5),true,(217433/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[663, 61, 23, 658, 46],⟨areaIndex (0,2,8),true,(69599/500000)⟩⟩, .regular ⟨.polynomial 59,[47, 612, 662, 73, 14],⟨areaIndex (0,1,9),false,(170311/500000)⟩⟩,
   .regular ⟨.polynomial 35,[665, 7, 662, 75, 48],⟨areaIndex (1,2,5),true,(4087/20000)⟩⟩, .regular ⟨.polynomial 2,[9, 72, 650, 15, 604],⟨areaIndex (1,2,3),true,(131473/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 5, 642, 6, 46],⟨areaIndex (2,4,9),true,(122409/500000)⟩⟩, .regular ⟨.polynomial 3,[663, 635, 18, 643, 45],⟨areaIndex (0,3,9),true,(47881/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(47881/250000)⟩, ⟨areaIndex (2,4,9),true,(122409/500000)⟩, ⟨areaIndex (1,2,3),true,(131473/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(4087/20000)⟩, ⟨areaIndex (0,1,9),false,(170311/500000)⟩, ⟨areaIndex (0,2,8),true,(69599/500000)⟩,
   ⟨areaIndex (0,2,5),true,(217433/1000000)⟩, ⟨areaIndex (2,5,9),true,(346037/1000000)⟩, ⟨areaIndex (2,4,5),true,(293183/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(17739/40000)⟩, ⟨areaIndex (2,3,4),true,(394211/1000000)⟩, ⟨areaIndex (1,3,5),true,(129531/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 4,[19, 635, 16, 638, 602],⟨areaIndex (0,3,7),true,(39053/200000)⟩⟩, .regular ⟨.polynomial 48,[17, 637, 1, 54, 622],⟨areaIndex (3,5,9),true,(109813/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 638, 20, 646, 48],⟨areaIndex (1,3,9),true,(147523/1000000)⟩⟩, .regular ⟨.polynomial 5,[21, 638, 14, 641, 605],⟨areaIndex (1,3,7),true,(106151/500000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 639, 13, 642, 606],⟨areaIndex (2,3,7),true,(71423/500000)⟩⟩, .regular ⟨.polynomial 7,[672, 58, 665, 23, 626],⟨areaIndex (1,4,5),true,(24181/200000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 68, 647, 59, 54],⟨areaIndex (4,5,8),true,(107193/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 5, 14, 60, 55],⟨areaIndex (4,5,9),true,(267853/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[23, 643, 21, 646, 53],⟨areaIndex (4,5,7),true,(145471/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 658, 39, 676, 665, 27, 33],⟨areaIndex (0,3,8),true,(170231/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[63, 39, 670, 51, 26, 659, 631],⟨areaIndex (1,5,8),true,(23299/200000)⟩⟩, .regular ⟨.polynomial 41,[9, 53, 18, 52, 655, 0, 59],⟨areaIndex (1,8,9),true,(202217/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(202217/1000000)⟩, ⟨areaIndex (1,5,8),true,(23299/200000)⟩, ⟨areaIndex (0,3,8),true,(170231/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(145471/1000000)⟩, ⟨areaIndex (4,5,9),true,(267853/1000000)⟩, ⟨areaIndex (4,5,8),true,(107193/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(24181/200000)⟩, ⟨areaIndex (2,3,7),true,(71423/500000)⟩, ⟨areaIndex (1,3,7),true,(106151/500000)⟩,
   ⟨areaIndex (1,3,9),true,(147523/1000000)⟩, ⟨areaIndex (3,5,9),true,(109813/500000)⟩, ⟨areaIndex (0,3,7),true,(39053/200000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 61,[629, 60, 648, 18, 12, 20, 31],⟨areaIndex (2,5,9),false,(669529/1000000)⟩⟩, .regular ⟨.polynomial 61,[32, 20, 649, 19, 13, 21, 61],⟨areaIndex (0,4,9),true,(539307/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 21, 53, 20, 14, 655, 62],⟨areaIndex (0,8,9),true,(10181/62500)⟩⟩, .regular ⟨.polynomial 43,[33, 22, 651, 18, 12, 23, 63],⟨areaIndex (1,4,9),true,(26309/50000)⟩⟩,
   .regular ⟨.polynomial 62,[623, 44, 652, 58, 13, 658, 34],⟨areaIndex (2,8,9),false,(459189/1000000)⟩⟩, .regular ⟨.polynomial 10,[26, 646, 24, 655, 661, 8, 66],⟨areaIndex (2,4,7),true,(15847/100000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 660, 25, 56, 662, 11, 66],⟨areaIndex (4,8,9),true,(218151/1000000)⟩⟩, .regular ⟨.polynomial 64,[655, 32, 5, 654, 19, 10, 640],⟨areaIndex (5,7,9),true,(199171/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[39, 647, 656, 51, 20, 13, 637],⟨areaIndex (3,5,8),true,(139331/1000000)⟩⟩, .regular ⟨.polynomial 12,[689, 58, 39, 677, 688, 51, 642],⟨areaIndex (1,7,8),true,(57737/500000)⟩⟩,
   .regular ⟨.polynomial 65,[686, 59, 32, 678, 39, 52, 643],⟨areaIndex (2,7,8),true,(61737/500000)⟩⟩, .regular ⟨.polynomial 44,[59, 13, 51],⟨areaIndex (0,2,3),false,(46889/62500)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(46889/62500)⟩, ⟨areaIndex (2,7,8),true,(61737/500000)⟩, ⟨areaIndex (1,7,8),true,(57737/500000)⟩,
   ⟨areaIndex (3,5,8),true,(139331/1000000)⟩, ⟨areaIndex (5,7,9),true,(199171/1000000)⟩, ⟨areaIndex (4,8,9),true,(218151/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(15847/100000)⟩, ⟨areaIndex (2,8,9),false,(459189/1000000)⟩, ⟨areaIndex (1,4,9),true,(26309/50000)⟩,
   ⟨areaIndex (0,8,9),true,(10181/62500)⟩, ⟨areaIndex (0,4,9),true,(539307/1000000)⟩, ⟨areaIndex (2,5,9),false,(669529/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 66,[29, 59, 666],⟨areaIndex (0,2,4),true,(172441/500000)⟩⟩, .regular ⟨.polynomial 14,[646, 40, 663],⟨areaIndex (0,3,7),false,(105503/250000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 57, 5],⟨areaIndex (0,3,5),true,(220357/500000)⟩⟩, .regular ⟨.polynomial 56,[17, 61, 54],⟨areaIndex (0,3,9),false,(786893/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[59, 13, 655],⟨areaIndex (0,5,9),true,(48381/125000)⟩⟩, .regular ⟨.polynomial 51,[62, 70, 57],⟨areaIndex (1,2,3),false,(323473/500000)⟩⟩,
   .regular ⟨.polynomial 69,[71, 19, 9],⟨areaIndex (1,3,5),true,(518167/1000000)⟩⟩, .regular ⟨.polynomial 70,[680, 9, 68],⟨areaIndex (1,4,7),true,(336619/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 10, 52],⟨areaIndex (1,5,7),true,(66831/200000)⟩⟩, .regular ⟨.polynomial 45,[22, 21, 660],⟨areaIndex (1,5,9),true,(6433/15625)⟩⟩,
   .regular ⟨.polynomial 18,[29, 16, 672],⟨areaIndex (2,3,4),true,(98579/250000)⟩⟩, .regular ⟨.polynomial 54,[75, 676, 14],⟨areaIndex (2,3,5),true,(443497/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(443497/1000000)⟩, ⟨areaIndex (2,3,4),true,(98579/250000)⟩, ⟨areaIndex (1,5,9),true,(6433/15625)⟩,
   ⟨areaIndex (1,5,7),true,(66831/200000)⟩, ⟨areaIndex (1,4,7),true,(336619/1000000)⟩, ⟨areaIndex (1,3,5),true,(518167/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(323473/500000)⟩, ⟨areaIndex (0,5,9),true,(48381/125000)⟩, ⟨areaIndex (0,3,9),false,(786893/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(220357/500000)⟩, ⟨areaIndex (0,3,7),false,(105503/250000)⟩, ⟨areaIndex (0,2,4),true,(172441/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 52,[678, 677, 29],⟨areaIndex (2,4,5),true,(293193/1000000)⟩⟩, .regular ⟨.polynomial 19,[675, 672, 28],⟨areaIndex (3,4,5),true,(331471/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[57],⟨areaIndex (0,1,3),false,(739/2500)⟩⟩, .regular ⟨.polynomial 57,[57],⟨areaIndex (0,1,4),false,(136567/500000)⟩⟩,
   .regular ⟨.polynomial 72,[3],⟨areaIndex (2,4,9),false,(706807/1000000)⟩⟩, .regular ⟨.polynomial 21,[33],⟨areaIndex (3,4,9),false,(153071/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (3,5,9),false,(274333/500000)⟩⟩, .support 73 ⟨areaIndex (0,1,5), areaIndex (0,5,8), areaIndex (0,1,8), (1023/1000)⟩ [87, 86] ⟨areaIndex (0,1,5),false,(157959/500000)⟩,
   .support 74 ⟨areaIndex (2,5,9), areaIndex (2,5,7), areaIndex (2,7,9), (1023/1000)⟩ [51, 65] ⟨areaIndex (2,7,9),true,(162071/1000000)⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,3,5),false,(668529/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11],⟨areaIndex (2,4,5),false,(151421/250000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,3,4),false,(706807/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(706807/1000000)⟩, ⟨areaIndex (2,4,5),false,(151421/250000)⟩, ⟨areaIndex (2,3,5),false,(668529/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(162071/1000000)⟩, ⟨areaIndex (0,1,5),false,(157959/500000)⟩, ⟨areaIndex (3,5,9),false,(274333/500000)⟩,
   ⟨areaIndex (3,4,9),false,(153071/250000)⟩, ⟨areaIndex (2,4,9),false,(706807/1000000)⟩, ⟨areaIndex (0,1,4),false,(136567/500000)⟩,
   ⟨areaIndex (0,1,3),false,(739/2500)⟩, ⟨areaIndex (3,4,5),true,(331471/1000000)⟩, ⟨areaIndex (2,4,5),true,(293193/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[669, 686, 63, 47, 9, 8],⟨areaIndex (0,1,7),false,(129023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[670, 687, 64, 48, 22, 651],⟨areaIndex (3,5,7),false,(44571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,4,9, true⟩,[671, 688, 65, 49, 36, 8],⟨areaIndex (4,7,9),false,(345267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[672, 89, 86, 41, 12, 11],⟨areaIndex (0,1,8),false,(34981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,5, false⟩,[673, 90, 87, 42, 672, 670],⟨areaIndex (0,5,8),false,(456553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,5, false⟩,[674, 91, 88, 43, 719, 663, 661],⟨areaIndex (1,5,8),false,(478179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[675, 92, 89, 44, 60, 8, 7],⟨areaIndex (2,5,8),false,(61537/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[608, 92, 711, 90, 724, 67, 80],⟨areaIndex (1,2,8),true,(152951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[609, 93, 712, 91, 724, 74, 52],⟨areaIndex (1,3,8),true,(5247/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[610, 94, 713, 92, 721, 22, 52],⟨areaIndex (2,3,8),true,(105623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,7, true⟩,[611, 95, 714, 93, 32, 696],⟨areaIndex (3,7,8),false,(123193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[612, 96, 715, 94, 59, 695, 692],⟨areaIndex (3,8,9),true,(74029/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(74029/500000)⟩, ⟨areaIndex (3,7,8),false,(123193/500000)⟩, ⟨areaIndex (2,3,8),true,(105623/500000)⟩,
   ⟨areaIndex (1,3,8),true,(5247/20000)⟩, ⟨areaIndex (1,2,8),true,(152951/1000000)⟩, ⟨areaIndex (2,5,8),false,(61537/200000)⟩,
   ⟨areaIndex (1,5,8),false,(478179/1000000)⟩, ⟨areaIndex (0,5,8),false,(456553/1000000)⟩, ⟨areaIndex (0,1,8),false,(34981/200000)⟩,
   ⟨areaIndex (4,7,9),false,(345267/1000000)⟩, ⟨areaIndex (3,5,7),false,(44571/200000)⟩, ⟨areaIndex (0,1,7),false,(129023/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,5, true⟩,[613, 97, 716, 95, 678, 658],⟨areaIndex (4,5,8),false,(7619/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[677, 688, 46, 92, 80, 23, 697],⟨areaIndex (3,4,8),true,(333661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[678, 689, 47, 93, 77, 53, 691],⟨areaIndex (4,7,8),true,(64079/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,2, true⟩,[674, 701, 31, 59, 732, 39, 687],⟨areaIndex (0,2,7),false,(71077/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[675, 702, 32, 60, 675],⟨areaIndex (1,3,7),false,(232343/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[676, 703, 33, 61, 35, 17],⟨areaIndex (2,3,7),false,(217269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,9, false⟩,[677, 704, 34, 62, 675, 24],⟨areaIndex (3,7,9),false,(417217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[678, 5, 716, 10, 736, 43, 691],⟨areaIndex (0,2,8),false,(484163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[679, 6, 717, 11, 736, 689],⟨areaIndex (0,3,8),false,(193737/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[680, 7, 718, 12, 736, 88],⟨areaIndex (0,4,8),true,(22537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[681, 8, 719, 13, 735, 42, 687],⟨areaIndex (0,8,9),false,(63421/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[682, 9, 720, 14, 41, 685],⟨areaIndex (1,2,8),false,(118249/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(118249/250000)⟩, ⟨areaIndex (0,8,9),false,(63421/125000)⟩, ⟨areaIndex (0,4,8),true,(22537/200000)⟩,
   ⟨areaIndex (0,3,8),false,(193737/500000)⟩, ⟨areaIndex (0,2,8),false,(484163/1000000)⟩, ⟨areaIndex (3,7,9),false,(417217/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(217269/500000)⟩, ⟨areaIndex (1,3,7),false,(232343/500000)⟩, ⟨areaIndex (0,2,7),false,(71077/100000)⟩,
   ⟨areaIndex (4,7,8),true,(64079/500000)⟩, ⟨areaIndex (3,4,8),true,(333661/1000000)⟩, ⟨areaIndex (4,5,8),false,(7619/20000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[683, 10, 721, 15, 683],⟨areaIndex (1,3,8),false,(116911/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[684, 11, 722, 16, 684],⟨areaIndex (1,4,8),false,(149147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[685, 12, 723, 17, 683, 681],⟨areaIndex (1,8,9),false,(33803/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[686, 13, 724, 18, 686],⟨areaIndex (3,4,8),false,(107791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[687, 14, 725, 19, 683, 712],⟨areaIndex (4,8,9),false,(254971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[687, 56, 66, 20, 730, 721, 84],⟨areaIndex (2,8,9),true,(160043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[102, 15, 56, 727, 744, 738, 91],⟨areaIndex (0,5,8),true,(65579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[685, 706, 67, 68, 75, 714, 712],⟨areaIndex (3,7,8),true,(13069/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[32, 718, 62, 75, 743, 52, 697],⟨areaIndex (0,7,9),false,(731189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[33, 719, 63, 76, 51, 695],⟨areaIndex (1,2,7),false,(322443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[34, 720, 64, 77, 735, 691, 689],⟨areaIndex (1,7,9),false,(721717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, true⟩,[35, 721, 65, 78, 90, 40, 661],⟨areaIndex (5,7,9),false,(232373/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(232373/500000)⟩, ⟨areaIndex (1,7,9),false,(721717/1000000)⟩, ⟨areaIndex (1,2,7),false,(322443/500000)⟩,
   ⟨areaIndex (0,7,9),false,(731189/1000000)⟩, ⟨areaIndex (3,7,8),true,(13069/125000)⟩, ⟨areaIndex (0,5,8),true,(65579/500000)⟩,
   ⟨areaIndex (2,8,9),true,(160043/1000000)⟩, ⟨areaIndex (4,8,9),false,(254971/500000)⟩, ⟨areaIndex (3,4,8),false,(107791/200000)⟩,
   ⟨areaIndex (1,8,9),false,(33803/62500)⟩, ⟨areaIndex (1,4,8),false,(149147/500000)⟩, ⟨areaIndex (1,3,8),false,(116911/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[38, 63, 725, 26, 38],⟨areaIndex (2,3,8),false,(218099/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[39, 64, 726, 27, 50, 38],⟨areaIndex (2,4,8),false,(17017/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[40, 65, 727, 28, 40],⟨areaIndex (3,5,8),false,(364283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[41, 66, 728, 29, 691, 44],⟨areaIndex (3,8,9),false,(449697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[42, 67, 729, 30, 51, 50],⟨areaIndex (4,5,8),true,(107217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[43, 68, 730, 31, 111, 727, 687],⟨areaIndex (4,7,8),false,(327193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[44, 69, 731, 32, 77, 88],⟨areaIndex (5,8,9),false,(83569/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[693, 82, 726, 729, 755, 66, 97],⟨areaIndex (0,2,7),true,(24797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[694, 83, 727, 730, 111, 65],⟨areaIndex (0,3,7),true,(19527/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,8, false⟩,[695, 84, 728, 731, 24, 23, 14],⟨areaIndex (0,7,8),false,(42749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[696, 85, 729, 732, 94, 80, 65],⟨areaIndex (0,7,9),true,(284171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[697, 86, 730, 733, 97, 107, 98],⟨areaIndex (1,2,7),true,(22409/125000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(22409/125000)⟩, ⟨areaIndex (0,7,9),true,(284171/1000000)⟩, ⟨areaIndex (0,7,8),false,(42749/200000)⟩,
   ⟨areaIndex (0,3,7),true,(19527/100000)⟩, ⟨areaIndex (0,2,7),true,(24797/100000)⟩, ⟨areaIndex (5,8,9),false,(83569/250000)⟩,
   ⟨areaIndex (4,7,8),false,(327193/1000000)⟩, ⟨areaIndex (4,5,8),true,(107217/1000000)⟩, ⟨areaIndex (3,8,9),false,(449697/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(364283/1000000)⟩, ⟨areaIndex (2,4,8),false,(17017/50000)⟩, ⟨areaIndex (2,3,8),false,(218099/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[698, 87, 731, 734, 114, 65],⟨areaIndex (1,3,7),true,(212309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[699, 88, 732, 735, 708, 91],⟨areaIndex (1,4,7),false,(113737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,8, false⟩,[700, 89, 733, 736, 25, 747, 87],⟨areaIndex (1,7,8),false,(27243/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[701, 90, 734, 737, 96, 83, 65],⟨areaIndex (1,7,9),true,(32143/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[702, 91, 735, 738, 65, 64],⟨areaIndex (2,3,7),true,(35717/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[703, 92, 736, 739, 53, 64],⟨areaIndex (2,4,7),false,(207877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[704, 93, 737, 740, 56, 55],⟨areaIndex (2,5,7),false,(135953/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,8, false⟩,[705, 94, 738, 741, 18, 17, 744],⟨areaIndex (2,7,8),false,(329611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[706, 95, 739, 742, 44, 85, 731],⟨areaIndex (7,8,9),true,(129027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[29, 42, 25, 743, 773, 772, 134],⟨areaIndex (0,1,7),true,(113889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[30, 43, 26, 744, 30],⟨areaIndex (3,4,7),false,(61249/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[31, 44, 27, 745, 20, 46],⟨areaIndex (5,7,8),false,(77813/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(77813/250000)⟩, ⟨areaIndex (3,4,7),false,(61249/200000)⟩, ⟨areaIndex (0,1,7),true,(113889/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129027/1000000)⟩, ⟨areaIndex (2,7,8),false,(329611/1000000)⟩, ⟨areaIndex (2,5,7),false,(135953/250000)⟩,
   ⟨areaIndex (2,4,7),false,(207877/500000)⟩, ⟨areaIndex (2,3,7),true,(35717/250000)⟩, ⟨areaIndex (1,7,9),true,(32143/125000)⟩,
   ⟨areaIndex (1,7,8),false,(27243/100000)⟩, ⟨areaIndex (1,4,7),false,(113737/200000)⟩, ⟨areaIndex (1,3,7),true,(212309/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[32, 45, 28, 746, 20, 31],⟨areaIndex (7,8,9),false,(407623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[67, 738, 742, 747, 73, 72, 116],⟨areaIndex (2,5,7),true,(324049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[68, 739, 743, 748, 89, 21, 737],⟨areaIndex (5,7,8),true,(25549/250000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25549/250000)⟩, ⟨areaIndex (2,5,7),true,(324049/1000000)⟩, ⟨areaIndex (7,8,9),false,(407623/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(739/2500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(136567/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(157959/500000)⟩, ⟨areaIndex (0,1,7),true,(113889/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(129023/500000)⟩, ⟨areaIndex (0,1,8),true,(10109/100000)⟩, ⟨areaIndex (0,1,8),false,(34981/200000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(170311/500000)⟩, ⟨areaIndex (0,2,3),true,(31305053597/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(46889/62500)⟩, ⟨areaIndex (0,2,4),true,(172441/500000)⟩, ⟨areaIndex (0,2,4),false,(13172688639/15625000000)⟩,
   ⟨areaIndex (0,2,5),true,(217433/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(24797/100000)⟩,
   ⟨areaIndex (0,2,7),false,(71077/100000)⟩, ⟨areaIndex (0,2,8),true,(69599/500000)⟩, ⟨areaIndex (0,2,8),false,(484163/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(29292312393/50000000000)⟩, ⟨areaIndex (0,3,4),true,(1761/2500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(220357/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(19527/100000)⟩, ⟨areaIndex (0,3,7),false,(105503/250000)⟩, ⟨areaIndex (0,3,8),true,(170231/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(193737/500000)⟩, ⟨areaIndex (0,3,9),true,(47881/250000)⟩, ⟨areaIndex (0,3,9),false,(786893/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(493025463153/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(333829/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(108697/200000)⟩, ⟨areaIndex (0,4,8),true,(22537/200000)⟩, ⟨areaIndex (0,4,8),false,(16117/50000)⟩,
   ⟨areaIndex (0,4,9),true,(539307/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(163169/500000)⟩,
   ⟨areaIndex (0,5,7),false,(16601/25000)⟩, ⟨areaIndex (0,5,8),true,(65579/500000)⟩, ⟨areaIndex (0,5,8),false,(456553/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(48381/125000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(42749/200000)⟩, ⟨areaIndex (0,7,9),true,(284171/1000000)⟩, ⟨areaIndex (0,7,9),false,(731189/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(10181/62500)⟩, ⟨areaIndex (0,8,9),false,(63421/125000)⟩, ⟨areaIndex (1,2,3),true,(131473/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(323473/500000)⟩, ⟨areaIndex (1,2,4),true,(169453/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4087/20000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(22409/125000)⟩,
   ⟨areaIndex (1,2,7),false,(322443/500000)⟩, ⟨areaIndex (1,2,8),true,(152951/1000000)⟩, ⟨areaIndex (1,2,8),false,(118249/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(7579203317/15625000000)⟩, ⟨areaIndex (1,3,4),true,(363433/500000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(518167/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(212309/1000000)⟩, ⟨areaIndex (1,3,7),false,(232343/500000)⟩, ⟨areaIndex (1,3,8),true,(5247/20000)⟩,
   ⟨areaIndex (1,3,8),false,(116911/250000)⟩, ⟨areaIndex (1,3,9),true,(147523/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(24181/200000)⟩, ⟨areaIndex (1,4,5),false,(560169/1000000)⟩, ⟨areaIndex (1,4,7),true,(336619/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(113737/200000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(149147/500000)⟩,
   ⟨areaIndex (1,4,9),true,(26309/50000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(66831/200000)⟩,
   ⟨areaIndex (1,5,7),false,(186999/250000)⟩, ⟨areaIndex (1,5,8),true,(23299/200000)⟩, ⟨areaIndex (1,5,8),false,(478179/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(6433/15625)⟩, ⟨areaIndex (1,5,9),false,(6002398893/6250000000)⟩, ⟨areaIndex (1,7,8),true,(57737/500000)⟩,
   ⟨areaIndex (1,7,8),false,(27243/100000)⟩, ⟨areaIndex (1,7,9),true,(32143/125000)⟩, ⟨areaIndex (1,7,9),false,(721717/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(202217/1000000)⟩, ⟨areaIndex (1,8,9),false,(33803/62500)⟩, ⟨areaIndex (2,3,4),true,(98579/250000)⟩,
   ⟨areaIndex (2,3,4),false,(706807/1000000)⟩, ⟨areaIndex (2,3,5),true,(443497/1000000)⟩, ⟨areaIndex (2,3,5),false,(668529/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(35717/250000)⟩, ⟨areaIndex (2,3,7),false,(217269/500000)⟩, ⟨areaIndex (2,3,8),true,(105623/500000)⟩,
   ⟨areaIndex (2,3,8),false,(218099/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(110004757161/250000000000)⟩,
   ⟨areaIndex (2,4,5),true,(293193/1000000)⟩, ⟨areaIndex (2,4,5),false,(151421/250000)⟩, ⟨areaIndex (2,4,7),true,(15847/100000)⟩,
   ⟨areaIndex (2,4,7),false,(207877/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(17017/50000)⟩,
   ⟨areaIndex (2,4,9),true,(122409/500000)⟩, ⟨areaIndex (2,4,9),false,(706807/1000000)⟩, ⟨areaIndex (2,5,7),true,(324049/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(135953/250000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(61537/200000)⟩,
   ⟨areaIndex (2,5,9),true,(346037/1000000)⟩, ⟨areaIndex (2,5,9),false,(669529/1000000)⟩, ⟨areaIndex (2,7,8),true,(61737/500000)⟩,
   ⟨areaIndex (2,7,8),false,(329611/1000000)⟩, ⟨areaIndex (2,7,9),true,(162071/1000000)⟩, ⟨areaIndex (2,7,9),false,(8224710253/15625000000)⟩,
   ⟨areaIndex (2,8,9),true,(160043/1000000)⟩, ⟨areaIndex (2,8,9),false,(459189/1000000)⟩, ⟨areaIndex (3,4,5),true,(331471/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(545374294931/1000000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(61249/200000)⟩,
   ⟨areaIndex (3,4,8),true,(333661/1000000)⟩, ⟨areaIndex (3,4,8),false,(107791/200000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(153071/250000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(44571/200000)⟩,
   ⟨areaIndex (3,5,8),true,(139331/1000000)⟩, ⟨areaIndex (3,5,8),false,(364283/1000000)⟩, ⟨areaIndex (3,5,9),true,(109813/500000)⟩,
   ⟨areaIndex (3,5,9),false,(274333/500000)⟩, ⟨areaIndex (3,7,8),true,(13069/125000)⟩, ⟨areaIndex (3,7,8),false,(123193/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(417217/1000000)⟩, ⟨areaIndex (3,8,9),true,(74029/500000)⟩,
   ⟨areaIndex (3,8,9),false,(449697/1000000)⟩, ⟨areaIndex (4,5,7),true,(145471/1000000)⟩, ⟨areaIndex (4,5,7),false,(23/64)⟩,
   ⟨areaIndex (4,5,8),true,(107217/1000000)⟩, ⟨areaIndex (4,5,8),false,(7619/20000)⟩, ⟨areaIndex (4,5,9),true,(267853/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (4,7,8),true,(64079/500000)⟩, ⟨areaIndex (4,7,8),false,(327193/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(345267/1000000)⟩, ⟨areaIndex (4,8,9),true,(218151/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(254971/500000)⟩, ⟨areaIndex (5,7,8),true,(25549/250000)⟩, ⟨areaIndex (5,7,8),false,(77813/250000)⟩,
   ⟨areaIndex (5,7,9),true,(199171/1000000)⟩, ⟨areaIndex (5,7,9),false,(232373/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(83569/250000)⟩, ⟨areaIndex (7,8,9),true,(129027/1000000)⟩, ⟨areaIndex (7,8,9),false,(407623/1000000)⟩]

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
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hsub : exported.all (state59.contains) = true := by decide +kernel
  intro e he
  exact hb60 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmmpStage0
