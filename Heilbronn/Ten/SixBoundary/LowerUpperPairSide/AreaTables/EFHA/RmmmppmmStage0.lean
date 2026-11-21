module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(143553/500000)), ((21139/200000),(351161/1000000)), ((438199/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((18329/125000),(554637/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((42617/100000),(907/1000)), ((404669/1000000),(867367/1000000)), ((213451/1000000),(670687/1000000)), ((90147/250000),(87491/125000)), ((71/100),(1)), ((119863/1000000),(741461/1000000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(285527539/500000000)⟩, ⟨areaIndex (3,7,9),false,(45168282471/100000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,8),false,(67429946577/125000000000)⟩, ⟨areaIndex (2,7,9),false,(15506458823/31250000000)⟩, ⟨areaIndex (2,4,5),false,(30774631539/50000000000)⟩,
   ⟨areaIndex (2,3,9),false,(442214353737/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(959247493/1000000000)⟩, ⟨areaIndex (2,3,4),false,(826252269/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(194534744079/200000000000)⟩, ⟨areaIndex (1,4,9),false,(889398168369/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(175455328159/200000000000)⟩, ⟨areaIndex (1,2,9),false,(287643121801/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(52294935721/62500000000)⟩, ⟨areaIndex (0,2,9),false,(137530983567/200000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(42119449539/50000000000)⟩, ⟨areaIndex (0,2,3),false,(416795146419/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(309069789057/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(55690094373/250000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(83534249/250000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(139012109631/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(37399747/100000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(230824390643/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(177244182449/500000000000)⟩, ⟨areaIndex (0,2,3),true,(124807300149/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(110601831631/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (285527539/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (45168282471/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (67429946577/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (15506458823/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (30774631539/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (442214353737/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959247493/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (826252269/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (194534744079/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (889398168369/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (175455328159/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (287643121801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (52294935721/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (137530983567/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (42119449539/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (416795146419/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (309069789057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (55690094373/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (83534249/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (139012109631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5, 12]), ((1),[0, 12])] (37399747/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 5]), ((1),[0, 2])] (230824390643/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (177244182449/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (124807300149/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (110601831631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 1 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,3,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,2,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 0 3 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 7 2 3 5 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def terms44 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .six 7 9 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,5,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .six 2 8 3 4 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 0 2 3 4

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,4,5)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,3,4,5)

def clause52 : Clause := [(relation52.index facts false).getD []]

def terms53 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (2,3,4) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 8 1 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 8 0 1 3 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,4,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   clause44_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   clause53_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 35],⟨areaIndex (0,7,8),false,(236869/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 55],⟨areaIndex (3,7,8),false,(236869/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 37],⟨areaIndex (1,7,8),false,(277427/1000000)⟩⟩, .regular ⟨.polynomial 2,[25, 61, 43],⟨areaIndex (0,4,7),false,(650719/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[17, 52, 43],⟨areaIndex (1,3,8),false,(505277/1000000)⟩⟩, .regular ⟨.polynomial 4,[65, 59, 63, 61, 1],⟨areaIndex (0,3,8),true,(112477/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[59, 56, 58, 57, 16],⟨areaIndex (1,2,3),true,(101741/1000000)⟩⟩, .regular ⟨.polynomial 6,[75, 46, 1, 58, 29],⟨areaIndex (1,3,8),true,(28739/200000)⟩⟩,
   .regular ⟨.polynomial 7,[72, 46, 68, 53, 16],⟨areaIndex (0,3,9),true,(162401/1000000)⟩⟩, .regular ⟨.polynomial 8,[69, 44, 3, 49, 12],⟨areaIndex (0,3,7),true,(139037/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[61, 45, 2, 50, 13],⟨areaIndex (1,3,7),true,(144419/1000000)⟩⟩, .regular ⟨.polynomial 10,[78, 50, 71, 59, 24],⟨areaIndex (0,4,8),true,(21749/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(21749/200000)⟩, ⟨areaIndex (1,3,7),true,(144419/1000000)⟩, ⟨areaIndex (0,3,7),true,(139037/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(162401/1000000)⟩, ⟨areaIndex (1,3,8),true,(28739/200000)⟩, ⟨areaIndex (1,2,3),true,(101741/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(112477/1000000)⟩, ⟨areaIndex (1,3,8),false,(505277/1000000)⟩, ⟨areaIndex (0,4,7),false,(650719/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(277427/1000000)⟩, ⟨areaIndex (3,7,8),false,(236869/1000000)⟩, ⟨areaIndex (0,7,8),false,(236869/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[74, 48, 71, 54, 19],⟨areaIndex (0,5,8),true,(134419/1000000)⟩⟩, .regular ⟨.polynomial 12,[81, 45, 64, 67, 80, 48, 35],⟨areaIndex (1,7,8),true,(106231/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[78, 43, 60, 68, 76, 49, 35],⟨areaIndex (2,7,8),true,(124097/1000000)⟩⟩, .regular ⟨.polynomial 14,[36, 5, 52],⟨areaIndex (0,5,7),false,(6481/10000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 70, 48],⟨areaIndex (0,4,7),true,(58949/200000)⟩⟩, .regular ⟨.polynomial 16,[4, 71, 46],⟨areaIndex (0,5,7),true,(320419/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[78],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[60],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 19 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [11, 1] ⟨areaIndex (1,3,9),true,(113823/1000000)⟩, .regular ⟨.polynomial 20,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[66],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[45, 63, 6, 13, 92, 16, 76],⟨areaIndex (1,2,7),true,(63493/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(63493/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,3,9),true,(113823/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (0,5,7),true,(320419/1000000)⟩, ⟨areaIndex (0,4,7),true,(58949/200000)⟩, ⟨areaIndex (0,5,7),false,(6481/10000)⟩,
   ⟨areaIndex (2,7,8),true,(124097/1000000)⟩, ⟨areaIndex (1,7,8),true,(106231/1000000)⟩, ⟨areaIndex (0,5,8),true,(134419/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[45, 61, 6, 14, 46, 81],⟨areaIndex (0,4,7),false,(300719/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[46, 62, 7, 15, 89, 71],⟨areaIndex (2,3,7),true,(17001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[47, 63, 8, 16, 88, 4],⟨areaIndex (2,5,7),false,(643491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[2, 59, 81, 15, 87, 17],⟨areaIndex (0,3,8),true,(132451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 60, 82, 16, 97, 81, 4],⟨areaIndex (1,2,8),true,(63953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[4, 61, 83, 17, 97, 80, 18],⟨areaIndex (1,3,8),true,(115221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 59, 84, 17, 94, 76, 4],⟨areaIndex (2,3,8),true,(232379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[44, 70, 79, 1, 100, 57, 56],⟨areaIndex (0,2,8),false,(21759/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[45, 71, 80, 2, 100, 54],⟨areaIndex (0,3,8),false,(108461/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[46, 72, 81, 3, 99, 92, 90],⟨areaIndex (0,5,8),true,(156711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[47, 73, 82, 4, 99, 54, 53],⟨areaIndex (0,8,9),false,(70099/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[48, 74, 83, 5, 52, 51],⟨areaIndex (1,2,8),false,(520449/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(520449/1000000)⟩, ⟨areaIndex (0,8,9),false,(70099/125000)⟩, ⟨areaIndex (0,5,8),true,(156711/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(108461/250000)⟩, ⟨areaIndex (0,2,8),false,(21759/40000)⟩, ⟨areaIndex (2,3,8),true,(232379/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(115221/500000)⟩, ⟨areaIndex (1,2,8),true,(63953/500000)⟩, ⟨areaIndex (0,3,8),true,(132451/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(643491/1000000)⟩, ⟨areaIndex (2,3,7),true,(17001/125000)⟩, ⟨areaIndex (0,4,7),false,(300719/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[49, 75, 84, 6, 47, 46],⟨areaIndex (1,8,9),false,(586883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 73, 79, 6, 106, 105, 103],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[16, 74, 80, 7, 16],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[17, 75, 81, 8, 17],⟨areaIndex (3,5,8),false,(581621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[43, 72, 75, 80, 100, 12],⟨areaIndex (0,3,7),true,(142481/1000000)⟩⟩, .regular ⟨.polynomial 1,[27, 76],⟨areaIndex (1,3,4),true,(706081/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[27, 77],⟨areaIndex (2,3,5),true,(723947/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 78],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 23,[65, 3, 81],⟨areaIndex (0,5,7),false,(40291/62500)⟩⟩, .regular ⟨.polynomial 24,[16, 93, 88],⟨areaIndex (1,2,4),true,(156953/500000)⟩⟩,
   .regular ⟨.polynomial 25,[115, 105, 112, 110, 27],⟨areaIndex (0,2,5),true,(4481/15625)⟩⟩, .regular ⟨.polynomial 26,[106, 101, 6, 13, 2],⟨areaIndex (0,3,8),true,(67377/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(67377/500000)⟩, ⟨areaIndex (0,2,5),true,(4481/15625)⟩, ⟨areaIndex (1,2,4),true,(156953/500000)⟩,
   ⟨areaIndex (0,5,7),false,(40291/62500)⟩, ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(723947/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(706081/1000000)⟩, ⟨areaIndex (0,3,7),true,(142481/1000000)⟩, ⟨areaIndex (3,5,8),false,(581621/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (1,8,9),false,(586883/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[2, 27, 100, 6, 58],⟨areaIndex (1,2,3),true,(28501/250000)⟩⟩, .regular ⟨.polynomial 8,[109, 84, 1, 89, 52],⟨areaIndex (0,3,7),true,(71439/500000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 88, 8, 95, 27],⟨areaIndex (1,3,9),true,(13519/100000)⟩⟩, .regular ⟨.polynomial 9,[9, 86, 21, 91, 54],⟨areaIndex (1,3,7),true,(161457/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 87, 21, 89, 12],⟨areaIndex (2,3,7),true,(76457/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 89, 112, 95, 31],⟨areaIndex (0,5,8),true,(9961/62500)⟩⟩,
   .regular ⟨.polynomial 29,[0, 89, 108, 90, 21],⟨areaIndex (5,7,8),true,(93971/1000000)⟩⟩, .regular ⟨.polynomial 30,[98, 91, 97, 94, 16],⟨areaIndex (4,5,8),true,(48499/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 98, 91, 9, 110, 13, 29],⟨areaIndex (0,3,8),true,(41681/250000)⟩⟩, .regular ⟨.polynomial 12,[125, 89, 15, 111, 124, 92, 79],⟨areaIndex (1,7,8),true,(53787/500000)⟩⟩,
   .regular ⟨.polynomial 13,[122, 3, 15, 112, 11, 93, 79],⟨areaIndex (2,7,8),true,(2669/20000)⟩⟩, .regular ⟨.polynomial 14,[80, 9, 96],⟨areaIndex (0,5,7),false,(644259/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(644259/1000000)⟩, ⟨areaIndex (2,7,8),true,(2669/20000)⟩, ⟨areaIndex (1,7,8),true,(53787/500000)⟩,
   ⟨areaIndex (0,3,8),true,(41681/250000)⟩, ⟨areaIndex (4,5,8),true,(48499/500000)⟩, ⟨areaIndex (5,7,8),true,(93971/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9961/62500)⟩, ⟨areaIndex (2,3,7),true,(76457/500000)⟩, ⟨areaIndex (1,3,7),true,(161457/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(13519/100000)⟩, ⟨areaIndex (0,3,7),true,(71439/500000)⟩, ⟨areaIndex (1,2,3),true,(28501/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 16,[6, 114, 5],⟨areaIndex (0,5,7),true,(346347/1000000)⟩⟩, .regular ⟨.polynomial 32,[104, 103, 5],⟨areaIndex (2,4,5),true,(141499/500000)⟩⟩,
   .regular ⟨.polynomial 33,[99, 97, 7],⟨areaIndex (3,5,8),true,(279971/1000000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (3,4,5),false,(276053/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(358501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[87, 104, 53, 8, 134, 16, 19],⟨areaIndex (1,2,8),true,(139747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[87, 103, 5, 16, 88, 123],⟨areaIndex (0,4,7),false,(29869/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[88, 104, 6, 17, 20, 45],⟨areaIndex (2,5,7),false,(31681/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 100, 122, 56, 136, 26, 16],⟨areaIndex (1,3,8),true,(3741/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[9, 14, 123, 15, 133, 26, 16],⟨areaIndex (2,3,8),true,(31181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[48, 7, 112, 0, 23, 129],⟨areaIndex (0,5,8),true,(159683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[49, 8, 113, 1, 49],⟨areaIndex (2,3,8),false,(534029/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(534029/1000000)⟩, ⟨areaIndex (0,5,8),true,(159683/1000000)⟩, ⟨areaIndex (2,3,8),true,(31181/125000)⟩,
   ⟨areaIndex (1,3,8),true,(3741/15625)⟩, ⟨areaIndex (2,5,7),false,(31681/50000)⟩, ⟨areaIndex (0,4,7),false,(29869/50000)⟩,
   ⟨areaIndex (1,2,8),true,(139747/1000000)⟩, ⟨areaIndex (2,3,4),false,(358501/500000)⟩, ⟨areaIndex (3,4,5),false,(276053/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(279971/1000000)⟩, ⟨areaIndex (2,4,5),true,(141499/500000)⟩, ⟨areaIndex (0,5,7),true,(346347/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[50, 9, 114, 2, 7, 8],⟨areaIndex (3,4,8),false,(130553/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 105, 108, 113, 133, 16],⟨areaIndex (0,3,7),true,(30657/200000)⟩⟩,
   .regular ⟨.polynomial 1,[16, 109],⟨areaIndex (1,3,4),true,(22107/31250)⟩⟩, .regular ⟨.polynomial 22,[16, 110],⟨areaIndex (2,3,5),true,(7333/10000)⟩⟩,
   .regular ⟨.polynomial 23,[97, 2, 113],⟨areaIndex (0,5,7),false,(158463/250000)⟩⟩, .regular ⟨.polynomial 34,[98, 20, 6],⟨areaIndex (3,5,8),false,(55373/100000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 126, 121],⟨areaIndex (1,2,4),true,(325747/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 28, 131, 4, 89],⟨areaIndex (1,2,3),true,(24697/200000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 118, 5, 125, 15],⟨areaIndex (1,3,9),true,(4369/31250)⟩⟩, .regular ⟨.polynomial 9,[6, 116, 12, 121, 8],⟨areaIndex (1,3,7),true,(84311/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 117, 12, 119, 4],⟨areaIndex (2,3,7),true,(82527/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 118, 137, 20, 50],⟨areaIndex (5,7,8),true,(18849/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(18849/200000)⟩, ⟨areaIndex (2,3,7),true,(82527/500000)⟩, ⟨areaIndex (1,3,7),true,(84311/500000)⟩,
   ⟨areaIndex (1,3,9),true,(4369/31250)⟩, ⟨areaIndex (1,2,3),true,(24697/200000)⟩, ⟨areaIndex (1,2,4),true,(325747/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(55373/100000)⟩, ⟨areaIndex (0,5,7),false,(158463/250000)⟩, ⟨areaIndex (2,3,5),true,(7333/10000)⟩,
   ⟨areaIndex (1,3,4),true,(22107/31250)⟩, ⟨areaIndex (0,3,7),true,(30657/200000)⟩, ⟨areaIndex (3,4,8),false,(130553/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[127, 21, 126, 123, 12],⟨areaIndex (4,5,8),true,(97343/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 127, 120, 38, 139, 9, 17],⟨areaIndex (0,3,8),true,(86111/500000)⟩⟩,
   .regular ⟨.polynomial 12,[154, 118, 11, 140, 153, 121, 108],⟨areaIndex (1,7,8),true,(107723/1000000)⟩⟩, .regular ⟨.polynomial 13,[151, 3, 11, 141, 40, 122, 108],⟨areaIndex (2,7,8),true,(33629/250000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 142, 4],⟨areaIndex (0,5,7),true,(21683/62500)⟩⟩, .regular ⟨.polynomial 32,[132, 131, 4],⟨areaIndex (2,4,5),true,(283343/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[127, 125, 6],⟨areaIndex (3,5,8),true,(56049/200000)⟩⟩, .regular ⟨.polynomial 20,[15],⟨areaIndex (3,4,5),false,(2667/10000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(716657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[115, 132, 81, 7, 162, 13, 14],⟨areaIndex (1,2,8),true,(36217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[115, 131, 5, 20, 116, 151],⟨areaIndex (0,4,7),false,(586387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[116, 132, 6, 21, 48, 73],⟨areaIndex (2,5,7),false,(124579/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(124579/200000)⟩, ⟨areaIndex (0,4,7),false,(586387/1000000)⟩, ⟨areaIndex (1,2,8),true,(36217/250000)⟩,
   ⟨areaIndex (2,3,4),false,(716657/1000000)⟩, ⟨areaIndex (3,4,5),false,(2667/10000)⟩, ⟨areaIndex (3,5,8),true,(56049/200000)⟩,
   ⟨areaIndex (2,4,5),true,(283343/1000000)⟩, ⟨areaIndex (0,5,7),true,(21683/62500)⟩, ⟨areaIndex (2,7,8),true,(33629/250000)⟩,
   ⟨areaIndex (1,7,8),true,(107723/1000000)⟩, ⟨areaIndex (0,3,8),true,(86111/500000)⟩, ⟨areaIndex (4,5,8),true,(97343/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[117, 5, 25, 10, 161, 15, 143],⟨areaIndex (1,8,9),true,(148677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[2, 129, 151, 85, 165, 22, 15],⟨areaIndex (1,3,8),true,(12131/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[21, 14, 152, 27, 162, 22, 15],⟨areaIndex (2,3,8),true,(261001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[77, 8, 141, 0, 52, 158],⟨areaIndex (0,5,8),true,(15977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[78, 9, 142, 1, 78],⟨areaIndex (2,3,8),false,(106751/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[79, 10, 143, 2, 8, 9],⟨areaIndex (3,4,8),false,(256847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 134, 137, 142, 162, 16],⟨areaIndex (0,3,7),true,(78411/500000)⟩⟩, .regular ⟨.polynomial 1,[16, 138],⟨areaIndex (1,3,4),true,(707573/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 139],⟨areaIndex (2,3,5),true,(367183/500000)⟩⟩, .regular ⟨.polynomial 23,[126, 2, 142],⟨areaIndex (0,5,7),false,(126063/200000)⟩⟩,
   .regular ⟨.polynomial 34,[127, 20, 6],⟨areaIndex (3,5,8),false,(109629/200000)⟩⟩, .regular ⟨.polynomial 24,[13, 155, 150],⟨areaIndex (1,2,4),true,(82717/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(82717/250000)⟩, ⟨areaIndex (3,5,8),false,(109629/200000)⟩, ⟨areaIndex (0,5,7),false,(126063/200000)⟩,
   ⟨areaIndex (2,3,5),true,(367183/500000)⟩, ⟨areaIndex (1,3,4),true,(707573/1000000)⟩, ⟨areaIndex (0,3,7),true,(78411/500000)⟩,
   ⟨areaIndex (3,4,8),false,(256847/500000)⟩, ⟨areaIndex (2,3,8),false,(106751/200000)⟩, ⟨areaIndex (0,5,8),true,(15977/100000)⟩,
   ⟨areaIndex (2,3,8),true,(261001/1000000)⟩, ⟨areaIndex (1,3,8),true,(12131/50000)⟩, ⟨areaIndex (1,8,9),true,(148677/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[156, 11, 138],⟨areaIndex (1,4,9),true,(334677/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 28, 161, 5, 119],⟨areaIndex (1,2,3),true,(125997/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 148, 6, 155, 17],⟨areaIndex (1,3,9),true,(17609/125000)⟩⟩, .regular ⟨.polynomial 9,[7, 146, 13, 151, 9],⟨areaIndex (1,3,7),true,(21503/125000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 147, 13, 149, 5],⟨areaIndex (2,3,7),true,(168877/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 148, 167, 22, 80],⟨areaIndex (5,7,8),true,(47161/500000)⟩⟩,
   .regular ⟨.polynomial 30,[157, 23, 156, 153, 13],⟨areaIndex (4,5,8),true,(97441/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 157, 150, 68, 169, 10, 19],⟨areaIndex (0,3,8),true,(87937/500000)⟩⟩,
   .regular ⟨.polynomial 12,[184, 148, 12, 170, 183, 151, 138],⟨areaIndex (1,7,8),true,(107739/1000000)⟩⟩, .regular ⟨.polynomial 13,[181, 3, 12, 171, 70, 152, 138],⟨areaIndex (2,7,8),true,(2693/20000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 172, 4],⟨areaIndex (0,5,7),true,(86773/250000)⟩⟩, .regular ⟨.polynomial 32,[162, 161, 4],⟨areaIndex (2,4,5),true,(283441/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(283441/1000000)⟩, ⟨areaIndex (0,5,7),true,(86773/250000)⟩, ⟨areaIndex (2,7,8),true,(2693/20000)⟩,
   ⟨areaIndex (1,7,8),true,(107739/1000000)⟩, ⟨areaIndex (0,3,8),true,(87937/500000)⟩, ⟨areaIndex (4,5,8),true,(97441/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(47161/500000)⟩, ⟨areaIndex (2,3,7),true,(168877/1000000)⟩, ⟨areaIndex (1,3,7),true,(21503/125000)⟩,
   ⟨areaIndex (1,3,9),true,(17609/125000)⟩, ⟨areaIndex (1,2,3),true,(125997/1000000)⟩, ⟨areaIndex (1,4,9),true,(334677/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[157, 155, 6],⟨areaIndex (3,5,8),true,(140161/500000)⟩⟩, .regular ⟨.polynomial 20,[16],⟨areaIndex (3,4,5),false,(132817/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(716559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[145, 162, 111, 7, 192, 13, 15],⟨areaIndex (1,2,8),true,(147287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[146, 163, 112, 8, 189, 13, 15],⟨areaIndex (1,8,9),true,(7501/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[146, 162, 6, 22, 147, 182],⟨areaIndex (0,4,7),false,(582651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[147, 163, 7, 23, 79, 104],⟨areaIndex (2,5,7),false,(2477/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 159, 181, 115, 195, 23, 15],⟨areaIndex (1,3,8),true,(48773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[22, 14, 182, 28, 192, 23, 15],⟨areaIndex (2,3,8),true,(132197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[107, 8, 171, 0, 82, 188],⟨areaIndex (0,5,8),true,(79897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[108, 9, 172, 1, 108],⟨areaIndex (2,3,8),false,(266839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[109, 10, 173, 2, 8, 9],⟨areaIndex (3,4,8),false,(12791/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(12791/25000)⟩, ⟨areaIndex (2,3,8),false,(266839/500000)⟩, ⟨areaIndex (0,5,8),true,(79897/500000)⟩,
   ⟨areaIndex (2,3,8),true,(132197/500000)⟩, ⟨areaIndex (1,3,8),true,(48773/200000)⟩, ⟨areaIndex (2,5,7),false,(2477/4000)⟩,
   ⟨areaIndex (0,4,7),false,(582651/1000000)⟩, ⟨areaIndex (1,8,9),true,(7501/50000)⟩, ⟨areaIndex (1,2,8),true,(147287/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(716559/1000000)⟩, ⟨areaIndex (3,4,5),false,(132817/500000)⟩, ⟨areaIndex (3,5,8),true,(140161/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 164, 167, 172, 192, 16],⟨areaIndex (0,3,7),true,(31623/200000)⟩⟩, .regular ⟨.polynomial 1,[16, 168],⟨areaIndex (1,3,4),true,(707589/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 169],⟨areaIndex (2,3,5),true,(1469/2000)⟩⟩, .regular ⟨.polynomial 23,[156, 2, 172],⟨areaIndex (0,5,7),false,(314511/500000)⟩⟩,
   .regular ⟨.polynomial 34,[157, 20, 6],⟨areaIndex (3,5,8),false,(544469/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 185, 180],⟨areaIndex (1,2,4),true,(333287/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[186, 13, 168],⟨areaIndex (1,4,9),true,(16801/50000)⟩⟩, .regular ⟨.polynomial 5,[1, 28, 191, 5, 149],⟨areaIndex (1,2,3),true,(63389/500000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 178, 6, 185, 17],⟨areaIndex (1,3,9),true,(70599/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 176, 13, 181, 9],⟨areaIndex (1,3,7),true,(10809/62500)⟩⟩,
   .regular ⟨.polynomial 28,[7, 177, 13, 179, 5],⟨areaIndex (2,3,7),true,(170619/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 178, 197, 22, 110],⟨areaIndex (5,7,8),true,(11793/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(11793/125000)⟩, ⟨areaIndex (2,3,7),true,(170619/1000000)⟩, ⟨areaIndex (1,3,7),true,(10809/62500)⟩,
   ⟨areaIndex (1,3,9),true,(70599/500000)⟩, ⟨areaIndex (1,2,3),true,(63389/500000)⟩, ⟨areaIndex (1,4,9),true,(16801/50000)⟩,
   ⟨areaIndex (1,2,4),true,(333287/1000000)⟩, ⟨areaIndex (3,5,8),false,(544469/1000000)⟩, ⟨areaIndex (0,5,7),false,(314511/500000)⟩,
   ⟨areaIndex (2,3,5),true,(1469/2000)⟩, ⟨areaIndex (1,3,4),true,(707589/1000000)⟩, ⟨areaIndex (0,3,7),true,(31623/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[187, 23, 186, 183, 13],⟨areaIndex (4,5,8),true,(24367/250000)⟩⟩, .regular ⟨.polynomial 31,[12, 187, 180, 98, 199, 10, 18],⟨areaIndex (0,3,8),true,(44281/250000)⟩⟩,
   .regular ⟨.polynomial 12,[214, 178, 12, 200, 213, 181, 168],⟨areaIndex (1,7,8),true,(107741/1000000)⟩⟩, .regular ⟨.polynomial 13,[211, 3, 12, 201, 100, 182, 168],⟨areaIndex (2,7,8),true,(134671/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 202, 4],⟨areaIndex (0,5,7),true,(173569/500000)⟩⟩, .regular ⟨.polynomial 36,[197, 2, 181],⟨areaIndex (1,4,7),true,(293741/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[193, 192, 5],⟨areaIndex (2,4,5),true,(70867/250000)⟩⟩, .regular ⟨.polynomial 33,[188, 186, 7],⟨areaIndex (3,5,8),true,(35043/125000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (3,4,5),false,(531/2000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(179133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[176, 193, 142, 8, 223, 14, 16],⟨areaIndex (1,2,8),true,(4633/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[177, 194, 143, 9, 220, 14, 16],⟨areaIndex (1,8,9),true,(37677/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(37677/250000)⟩, ⟨areaIndex (1,2,8),true,(4633/31250)⟩, ⟨areaIndex (2,3,4),false,(179133/250000)⟩,
   ⟨areaIndex (3,4,5),false,(531/2000)⟩, ⟨areaIndex (3,5,8),true,(35043/125000)⟩, ⟨areaIndex (2,4,5),true,(70867/250000)⟩,
   ⟨areaIndex (1,4,7),true,(293741/1000000)⟩, ⟨areaIndex (0,5,7),true,(173569/500000)⟩, ⟨areaIndex (2,7,8),true,(134671/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(107741/1000000)⟩, ⟨areaIndex (0,3,8),true,(44281/250000)⟩, ⟨areaIndex (4,5,8),true,(24367/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[177, 193, 7, 23, 178, 213],⟨areaIndex (0,4,7),false,(116257/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[178, 194, 8, 24, 110, 135],⟨areaIndex (2,5,7),false,(308959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 190, 212, 146, 226, 24, 16],⟨areaIndex (1,3,8),true,(122129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[23, 15, 213, 29, 223, 24, 16],⟨areaIndex (2,3,8),true,(66459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[173, 200, 10, 18, 173],⟨areaIndex (1,3,7),false,(61317/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[139, 9, 203, 1, 114, 220],⟨areaIndex (0,5,8),true,(159801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[140, 10, 204, 2, 140],⟨areaIndex (2,3,8),false,(66707/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[141, 11, 205, 3, 9, 10],⟨areaIndex (3,4,8),false,(127717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 196, 199, 204, 224, 18],⟨areaIndex (0,3,7),true,(79291/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 197, 200, 205, 31, 6],⟨areaIndex (1,3,7),true,(173277/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[19, 201],⟨areaIndex (1,3,4),true,(707591/1000000)⟩⟩, .regular ⟨.polynomial 37,[20, 202],⟨areaIndex (1,3,5),true,(707591/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(707591/1000000)⟩, ⟨areaIndex (1,3,4),true,(707591/1000000)⟩, ⟨areaIndex (1,3,7),true,(173277/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(79291/500000)⟩, ⟨areaIndex (3,4,8),false,(127717/250000)⟩, ⟨areaIndex (2,3,8),false,(66707/125000)⟩,
   ⟨areaIndex (0,5,8),true,(159801/1000000)⟩, ⟨areaIndex (1,3,7),false,(61317/125000)⟩, ⟨areaIndex (2,3,8),true,(66459/250000)⟩,
   ⟨areaIndex (1,3,8),true,(122129/500000)⟩, ⟨areaIndex (2,5,7),false,(308959/500000)⟩, ⟨areaIndex (0,4,7),false,(116257/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 22,[20, 203],⟨areaIndex (2,3,5),true,(734521/1000000)⟩⟩, .regular ⟨.polynomial 23,[190, 4, 206],⟨areaIndex (0,5,7),false,(125711/200000)⟩⟩,
   .regular ⟨.polynomial 34,[191, 24, 8],⟨areaIndex (3,5,8),false,(135803/250000)⟩⟩, .regular ⟨.polynomial 24,[16, 219, 214],⟨areaIndex (1,2,4),true,(20891/62500)⟩⟩,
   .regular ⟨.polynomial 35,[220, 16, 202],⟨areaIndex (1,4,9),true,(84177/250000)⟩⟩, .regular ⟨.polynomial 38,[242, 5, 239, 33, 154],⟨areaIndex (1,2,5),true,(126791/500000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 33, 226, 7, 184],⟨areaIndex (1,2,3),true,(63527/500000)⟩⟩, .regular ⟨.polynomial 39,[1, 220, 227, 6, 192],⟨areaIndex (2,5,9),true,(132411/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 214, 9, 221, 22],⟨areaIndex (1,3,9),true,(141311/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 212, 17, 214, 6],⟨areaIndex (2,3,7),true,(2676/15625)⟩⟩,
   .regular ⟨.polynomial 40,[4, 26, 10, 220, 156],⟨areaIndex (1,5,8),true,(37733/250000)⟩⟩, .regular ⟨.polynomial 29,[17, 214, 233, 27, 146],⟨areaIndex (5,7,8),true,(1887/20000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(1887/20000)⟩, ⟨areaIndex (1,5,8),true,(37733/250000)⟩, ⟨areaIndex (2,3,7),true,(2676/15625)⟩,
   ⟨areaIndex (1,3,9),true,(141311/1000000)⟩, ⟨areaIndex (2,5,9),true,(132411/1000000)⟩, ⟨areaIndex (1,2,3),true,(63527/500000)⟩,
   ⟨areaIndex (1,2,5),true,(126791/500000)⟩, ⟨areaIndex (1,4,9),true,(84177/250000)⟩, ⟨areaIndex (1,2,4),true,(20891/62500)⟩,
   ⟨areaIndex (3,5,8),false,(135803/250000)⟩, ⟨areaIndex (0,5,7),false,(125711/200000)⟩, ⟨areaIndex (2,3,5),true,(734521/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[223, 28, 222, 219, 17],⟨areaIndex (4,5,8),true,(24369/250000)⟩⟩, .regular ⟨.polynomial 31,[16, 223, 216, 134, 235, 12, 23],⟨areaIndex (0,3,8),true,(177579/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 213, 6, 222, 227, 215, 162],⟨areaIndex (2,4,7),true,(22683/200000)⟩⟩, .regular ⟨.polynomial 13,[247, 3, 14, 237, 136, 218, 204],⟨areaIndex (2,7,8),true,(5387/40000)⟩⟩,
   .regular ⟨.polynomial 42,[205, 2, 22],⟨areaIndex (3,5,8),false,(542757/1000000)⟩⟩, .regular ⟨.polynomial 16,[23, 239, 5],⟨areaIndex (0,5,7),true,(347151/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[229, 228, 5],⟨areaIndex (2,4,5),true,(70869/250000)⟩⟩, .regular ⟨.polynomial 43,[229, 3, 7],⟨areaIndex (2,5,7),true,(12881/40000)⟩⟩,
   .regular ⟨.polynomial 33,[225, 223, 8],⟨areaIndex (3,5,8),true,(5607/20000)⟩⟩, .regular ⟨.polynomial 44,[22],⟨areaIndex (0,1,4),false,(292409/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (3,4,5),false,(265479/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(179131/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(179131/250000)⟩, ⟨areaIndex (3,4,5),false,(265479/1000000)⟩, ⟨areaIndex (0,1,4),false,(292409/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(5607/20000)⟩, ⟨areaIndex (2,5,7),true,(12881/40000)⟩, ⟨areaIndex (2,4,5),true,(70869/250000)⟩,
   ⟨areaIndex (0,5,7),true,(347151/1000000)⟩, ⟨areaIndex (3,5,8),false,(542757/1000000)⟩, ⟨areaIndex (2,7,8),true,(5387/40000)⟩,
   ⟨areaIndex (2,4,7),true,(22683/200000)⟩, ⟨areaIndex (0,3,8),true,(177579/1000000)⟩, ⟨areaIndex (4,5,8),true,(24369/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[214, 231, 180, 10, 261, 17, 20],⟨areaIndex (1,2,8),true,(37157/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[215, 232, 181, 11, 258, 16, 20],⟨areaIndex (1,8,9),true,(151001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[215, 231, 8, 29, 216, 251],⟨areaIndex (0,4,7),false,(72599/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[216, 232, 9, 30, 148, 173],⟨areaIndex (2,5,7),false,(617437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 228, 250, 184, 264, 29, 30],⟨areaIndex (1,3,8),true,(244399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[27, 17, 251, 35, 261, 28, 19],⟨areaIndex (2,3,8),true,(266363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[210, 9, 19, 1, 250, 243, 22],⟨areaIndex (2,8,9),true,(102727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[7, 239, 16, 21, 225, 224],⟨areaIndex (0,2,7),false,(36583/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[178, 237, 12, 22, 269, 268, 266],⟨areaIndex (0,1,7),true,(113649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[179, 12, 243, 3, 154, 260],⟨areaIndex (0,5,8),true,(159803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[180, 13, 244, 4, 180],⟨areaIndex (2,3,8),false,(10673/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[181, 14, 245, 5, 11, 12],⟨areaIndex (3,4,8),false,(102119/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(102119/200000)⟩, ⟨areaIndex (2,3,8),false,(10673/20000)⟩, ⟨areaIndex (0,5,8),true,(159803/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(113649/1000000)⟩, ⟨areaIndex (0,2,7),false,(36583/50000)⟩, ⟨areaIndex (2,8,9),true,(102727/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(266363/1000000)⟩, ⟨areaIndex (1,3,8),true,(244399/1000000)⟩, ⟨areaIndex (2,5,7),false,(617437/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(72599/125000)⟩, ⟨areaIndex (1,8,9),true,(151001/1000000)⟩, ⟨areaIndex (1,2,8),true,(37157/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 236, 239, 244, 264, 22],⟨areaIndex (0,3,7),true,(158749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 237, 240, 245, 38, 8],⟨areaIndex (1,3,7),true,(34679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 26, 241, 243, 251, 30, 7],⟨areaIndex (2,7,9),true,(101419/1000000)⟩⟩, .regular ⟨.polynomial 22,[23, 242],⟨areaIndex (2,3,5),true,(29381/40000)⟩⟩,
   .regular ⟨.polynomial 23,[229, 3, 245],⟨areaIndex (0,5,7),false,(157097/250000)⟩⟩, .regular ⟨.polynomial 34,[230, 27, 7],⟨areaIndex (3,5,8),false,(108551/200000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 258, 253],⟨areaIndex (1,2,4),true,(83657/250000)⟩⟩, .regular ⟨.polynomial 35,[259, 17, 241],⟨areaIndex (1,4,9),true,(337001/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[281, 44, 278, 37, 193],⟨areaIndex (1,2,5),true,(126833/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 36, 265, 46, 223],⟨areaIndex (1,2,3),true,(31789/250000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 259, 266, 6, 231],⟨areaIndex (2,5,9),true,(132423/1000000)⟩⟩, .regular ⟨.polynomial 7,[279, 253, 275, 260, 23],⟨areaIndex (0,3,9),true,(187271/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(187271/1000000)⟩, ⟨areaIndex (2,5,9),true,(132423/1000000)⟩, ⟨areaIndex (1,2,3),true,(31789/250000)⟩,
   ⟨areaIndex (1,2,5),true,(126833/500000)⟩, ⟨areaIndex (1,4,9),true,(337001/1000000)⟩, ⟨areaIndex (1,2,4),true,(83657/250000)⟩,
   ⟨areaIndex (3,5,8),false,(108551/200000)⟩, ⟨areaIndex (0,5,7),false,(157097/250000)⟩, ⟨areaIndex (2,3,5),true,(29381/40000)⟩,
   ⟨areaIndex (2,7,9),true,(101419/1000000)⟩, ⟨areaIndex (1,3,7),true,(34679/200000)⟩, ⟨areaIndex (0,3,7),true,(158749/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[2, 254, 49, 261, 24],⟨areaIndex (1,3,9),true,(17669/125000)⟩⟩, .regular ⟨.polynomial 28,[9, 252, 19, 254, 7],⟨areaIndex (2,3,7),true,(343/2000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 29, 50, 260, 196],⟨areaIndex (1,5,8),true,(1887/12500)⟩⟩, .regular ⟨.polynomial 29,[17, 254, 273, 30, 186],⟨areaIndex (5,7,8),true,(5897/62500)⟩⟩,
   .regular ⟨.polynomial 30,[263, 31, 262, 259, 17],⟨areaIndex (4,5,8),true,(48739/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 263, 256, 174, 275, 13, 25],⟨areaIndex (0,3,8),true,(177743/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 253, 7, 262, 267, 255, 202],⟨areaIndex (2,4,7),true,(113417/1000000)⟩⟩, .regular ⟨.polynomial 13,[287, 3, 15, 277, 176, 258, 244],⟨areaIndex (2,7,8),true,(33669/250000)⟩⟩,
   .regular ⟨.polynomial 45,[265, 17, 37, 258, 16, 255, 32],⟨areaIndex (5,7,9),true,(145293/1000000)⟩⟩, .regular ⟨.polynomial 42,[246, 3, 23],⟨areaIndex (3,5,8),false,(542591/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 280, 6],⟨areaIndex (0,5,7),true,(69431/200000)⟩⟩, .regular ⟨.polynomial 32,[270, 269, 6],⟨areaIndex (2,4,5),true,(141739/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(141739/500000)⟩, ⟨areaIndex (0,5,7),true,(69431/200000)⟩, ⟨areaIndex (3,5,8),false,(542591/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(145293/1000000)⟩, ⟨areaIndex (2,7,8),true,(33669/250000)⟩, ⟨areaIndex (2,4,7),true,(113417/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(177743/1000000)⟩, ⟨areaIndex (4,5,8),true,(48739/500000)⟩, ⟨areaIndex (5,7,8),true,(5897/62500)⟩,
   ⟨areaIndex (1,5,8),true,(1887/12500)⟩, ⟨areaIndex (2,3,7),true,(343/2000)⟩, ⟨areaIndex (1,3,9),true,(17669/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[265, 263, 8],⟨areaIndex (3,5,8),true,(8761/31250)⟩⟩, .regular ⟨.polynomial 46,[266, 263, 4],⟨areaIndex (3,5,9),true,(331293/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22],⟨areaIndex (3,4,5),false,(10619/40000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,4),false,(358261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[254, 271, 220, 10, 301, 18, 21],⟨areaIndex (1,2,8),true,(148767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[255, 272, 221, 11, 298, 16, 21],⟨areaIndex (1,8,9),true,(37779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[255, 271, 7, 29, 256, 291],⟨areaIndex (0,4,7),false,(116123/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[256, 272, 8, 30, 188, 213],⟨areaIndex (2,5,7),false,(123453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 268, 290, 224, 304, 69, 30],⟨areaIndex (1,3,8),true,(4889/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[28, 17, 291, 35, 301, 29, 19],⟨areaIndex (2,3,8),true,(53311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[250, 9, 19, 1, 290, 283, 23],⟨areaIndex (2,8,9),true,(25683/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[7, 279, 16, 21, 256, 255],⟨areaIndex (1,2,7),false,(662217/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(662217/1000000)⟩, ⟨areaIndex (2,8,9),true,(25683/250000)⟩, ⟨areaIndex (2,3,8),true,(53311/200000)⟩,
   ⟨areaIndex (1,3,8),true,(4889/20000)⟩, ⟨areaIndex (2,5,7),false,(123453/200000)⟩, ⟨areaIndex (0,4,7),false,(116123/200000)⟩,
   ⟨areaIndex (1,8,9),true,(37779/250000)⟩, ⟨areaIndex (1,2,8),true,(148767/1000000)⟩, ⟨areaIndex (2,3,4),false,(358261/500000)⟩,
   ⟨areaIndex (3,4,5),false,(10619/40000)⟩, ⟨areaIndex (3,5,9),true,(331293/1000000)⟩, ⟨areaIndex (3,5,8),true,(8761/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[218, 11, 282, 2, 193, 299],⟨areaIndex (0,5,8),true,(39951/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[219, 12, 283, 3, 219],⟨areaIndex (2,3,8),false,(33353/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[220, 13, 284, 4, 10, 11],⟨areaIndex (3,4,8),false,(510497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[248, 22, 285, 286, 288, 281, 13],⟨areaIndex (3,8,9),true,(15711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 276, 279, 284, 304, 22],⟨areaIndex (0,3,7),true,(15881/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[2, 277, 280, 285, 78, 8],⟨areaIndex (1,3,7),true,(86719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[20, 26, 281, 283, 291, 31, 7],⟨areaIndex (2,7,9),true,(4057/40000)⟩⟩, .regular ⟨.polynomial 22,[23, 282],⟨areaIndex (2,3,5),true,(367263/500000)⟩⟩,
   .regular ⟨.polynomial 23,[269, 3, 285],⟨areaIndex (0,5,7),false,(628327/1000000)⟩⟩, .regular ⟨.polynomial 34,[270, 27, 8],⟨areaIndex (3,5,8),false,(54259/100000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 298, 293],⟨areaIndex (1,2,4),true,(334767/1000000)⟩⟩, .regular ⟨.polynomial 35,[299, 17, 281],⟨areaIndex (1,4,9),true,(84279/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(84279/250000)⟩, ⟨areaIndex (1,2,4),true,(334767/1000000)⟩, ⟨areaIndex (3,5,8),false,(54259/100000)⟩,
   ⟨areaIndex (0,5,7),false,(628327/1000000)⟩, ⟨areaIndex (2,3,5),true,(367263/500000)⟩, ⟨areaIndex (2,7,9),true,(4057/40000)⟩,
   ⟨areaIndex (1,3,7),true,(86719/500000)⟩, ⟨areaIndex (0,3,7),true,(15881/100000)⟩, ⟨areaIndex (3,8,9),true,(15711/100000)⟩,
   ⟨areaIndex (3,4,8),false,(510497/1000000)⟩, ⟨areaIndex (2,3,8),false,(33353/62500)⟩, ⟨areaIndex (0,5,8),true,(39951/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[233, 271, 319, 36, 312],⟨areaIndex (0,1,9),false,(358227/1000000)⟩⟩, .regular ⟨.polynomial 38,[322, 85, 319, 39, 234],⟨areaIndex (1,2,5),true,(253697/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 37, 306, 87, 264],⟨areaIndex (1,2,3),true,(127193/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 300, 307, 7, 272],⟨areaIndex (2,5,9),true,(132427/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 294, 89, 301, 24],⟨areaIndex (1,3,9),true,(141367/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 292, 19, 294, 7],⟨areaIndex (2,3,7),true,(34317/200000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 29, 90, 300, 236],⟨areaIndex (1,5,8),true,(15097/100000)⟩⟩, .regular ⟨.polynomial 29,[18, 294, 313, 30, 226],⟨areaIndex (5,7,8),true,(94353/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[303, 31, 302, 299, 18],⟨areaIndex (4,5,8),true,(97479/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 303, 296, 214, 315, 13, 25],⟨areaIndex (0,3,8),true,(88901/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 293, 6, 302, 307, 295, 242],⟨areaIndex (2,4,7),true,(56709/500000)⟩⟩, .regular ⟨.polynomial 45,[304, 16, 35, 297, 15, 294, 31],⟨areaIndex (5,7,9),true,(72647/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(72647/500000)⟩, ⟨areaIndex (2,4,7),true,(56709/500000)⟩, ⟨areaIndex (0,3,8),true,(88901/500000)⟩,
   ⟨areaIndex (4,5,8),true,(97479/1000000)⟩, ⟨areaIndex (5,7,8),true,(94353/1000000)⟩, ⟨areaIndex (1,5,8),true,(15097/100000)⟩,
   ⟨areaIndex (2,3,7),true,(34317/200000)⟩, ⟨areaIndex (1,3,9),true,(141367/1000000)⟩, ⟨areaIndex (2,5,9),true,(132427/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(127193/1000000)⟩, ⟨areaIndex (1,2,5),true,(253697/1000000)⟩, ⟨areaIndex (0,1,9),false,(358227/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[285, 2, 23],⟨areaIndex (3,5,8),false,(542531/1000000)⟩⟩, .regular ⟨.polynomial 16,[24, 319, 5],⟨areaIndex (0,5,7),true,(347157/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[309, 308, 5],⟨areaIndex (2,4,5),true,(283479/1000000)⟩⟩, .regular ⟨.polynomial 43,[309, 43, 7],⟨areaIndex (2,5,7),true,(322029/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[305, 303, 8],⟨areaIndex (3,5,8),true,(280353/1000000)⟩⟩, .regular ⟨.polynomial 46,[306, 303, 5],⟨areaIndex (3,5,9),true,(165647/500000)⟩⟩,
   .regular ⟨.polynomial 48,[3],⟨areaIndex (2,4,9),false,(716521/1000000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (3,4,5),false,(132737/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(716521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[295, 313, 256, 28, 254, 83],⟨areaIndex (0,1,7),false,(269409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[296, 313, 262, 12, 255, 84],⟨areaIndex (0,1,8),false,(100539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[297, 314, 263, 13, 344, 20, 24],⟨areaIndex (1,2,8),true,(148819/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(148819/1000000)⟩, ⟨areaIndex (0,1,8),false,(100539/500000)⟩, ⟨areaIndex (0,1,7),false,(269409/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(716521/1000000)⟩, ⟨areaIndex (3,4,5),false,(132737/500000)⟩, ⟨areaIndex (2,4,9),false,(716521/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(165647/500000)⟩, ⟨areaIndex (3,5,8),true,(280353/1000000)⟩, ⟨areaIndex (2,5,7),true,(322029/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(283479/1000000)⟩, ⟨areaIndex (0,5,7),true,(347157/1000000)⟩, ⟨areaIndex (3,5,8),false,(542531/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[298, 315, 264, 14, 341, 19, 24],⟨areaIndex (1,8,9),true,(3779/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,3, true⟩,[298, 314, 11, 32, 298],⟨areaIndex (0,3,7),false,(21999/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[299, 315, 12, 33, 300, 335],⟨areaIndex (0,4,7),false,(580551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[300, 316, 13, 34, 232, 257],⟨areaIndex (2,5,7),false,(308601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 312, 334, 268, 348, 113, 34],⟨areaIndex (1,3,8),true,(61117/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[32, 21, 335, 40, 345, 33, 23],⟨areaIndex (2,3,8),true,(4166/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[295, 322, 132, 36, 299, 9],⟨areaIndex (2,3,7),false,(474219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[295, 14, 24, 2, 335, 328, 27],⟨areaIndex (2,8,9),true,(51367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[11, 324, 21, 26, 345, 304, 303],⟨areaIndex (0,7,9),false,(739109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[12, 325, 22, 27, 337, 296, 295],⟨areaIndex (1,7,9),false,(732533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[264, 17, 328, 4, 264],⟨areaIndex (2,3,8),false,(533647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[265, 18, 329, 5, 14, 15],⟨areaIndex (3,4,8),false,(255231/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(255231/500000)⟩, ⟨areaIndex (2,3,8),false,(533647/1000000)⟩, ⟨areaIndex (1,7,9),false,(732533/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(739109/1000000)⟩, ⟨areaIndex (2,8,9),true,(51367/500000)⟩, ⟨areaIndex (2,3,7),false,(474219/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(4166/15625)⟩, ⟨areaIndex (1,3,8),true,(61117/250000)⟩, ⟨areaIndex (2,5,7),false,(308601/500000)⟩,
   ⟨areaIndex (0,4,7),false,(580551/1000000)⟩, ⟨areaIndex (0,3,7),false,(21999/50000)⟩, ⟨areaIndex (1,8,9),true,(3779/25000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[266, 19, 330, 6, 294, 268],⟨areaIndex (3,8,9),false,(149953/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 321, 324, 329, 349, 27],⟨areaIndex (0,3,7),true,(158831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[2, 322, 325, 330, 123, 9],⟨areaIndex (1,3,7),true,(173453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[26, 31, 326, 328, 43, 9],⟨areaIndex (2,3,7),true,(34323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[27, 32, 327, 329, 337, 36, 8],⟨areaIndex (2,7,9),true,(101427/1000000)⟩⟩, .regular ⟨.polynomial 23,[314, 3, 330],⟨areaIndex (0,5,7),false,(314153/500000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 342, 337],⟨areaIndex (1,2,4),true,(334819/1000000)⟩⟩, .regular ⟨.polynomial 35,[343, 18, 325],⟨areaIndex (1,4,9),true,(8429/25000)⟩⟩,
   .regular ⟨.polynomial 38,[365, 128, 362, 41, 277],⟨areaIndex (1,2,5),true,(63427/250000)⟩⟩, .regular ⟨.polynomial 5,[2, 40, 349, 130, 307],⟨areaIndex (1,2,3),true,(127207/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 343, 350, 50, 315],⟨areaIndex (2,5,9),true,(132429/1000000)⟩⟩, .regular ⟨.polynomial 7,[363, 337, 359, 344, 26],⟨areaIndex (0,3,9),true,(23409/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(23409/125000)⟩, ⟨areaIndex (2,5,9),true,(132429/1000000)⟩, ⟨areaIndex (1,2,3),true,(127207/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(63427/250000)⟩, ⟨areaIndex (1,4,9),true,(8429/25000)⟩, ⟨areaIndex (1,2,4),true,(334819/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(314153/500000)⟩, ⟨areaIndex (2,7,9),true,(101427/1000000)⟩, ⟨areaIndex (2,3,7),true,(34323/200000)⟩,
   ⟨areaIndex (1,3,7),true,(173453/1000000)⟩, ⟨areaIndex (0,3,7),true,(158831/1000000)⟩, ⟨areaIndex (3,8,9),false,(149953/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[2, 338, 133, 345, 27],⟨areaIndex (1,3,9),true,(35343/250000)⟩⟩, .regular ⟨.polynomial 40,[4, 32, 133, 343, 279],⟨areaIndex (1,5,8),true,(75487/500000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 344, 337, 255, 356, 54, 22],⟨areaIndex (0,3,8),true,(177823/1000000)⟩⟩, .regular ⟨.polynomial 49,[344, 19, 33, 346, 341, 345, 16],⟨areaIndex (4,5,9),true,(124261/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[368, 335, 364, 11, 367, 338, 31],⟨areaIndex (0,7,9),true,(176647/1000000)⟩⟩, .regular ⟨.polynomial 45,[346, 12, 38, 339, 57, 336, 32],⟨areaIndex (5,7,9),true,(29059/200000)⟩⟩,
   .regular ⟨.polynomial 51,[366, 327, 34],⟨areaIndex (0,4,5),false,(451611/1000000)⟩⟩, .regular ⟨.polynomial 42,[328, 4, 66],⟨areaIndex (3,5,8),false,(54251/100000)⟩⟩,
   .regular ⟨.polynomial 52,[141, 320, 36],⟨areaIndex (1,4,5),false,(274027/500000)⟩⟩, .regular ⟨.polynomial 46,[346, 343, 3],⟨areaIndex (3,5,9),true,(66259/200000)⟩⟩,
   .regular ⟨.polynomial 53,[6],⟨areaIndex (2,5,9),false,(875739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[333, 350, 299, 8, 380, 13, 16],⟨areaIndex (1,2,8),true,(74419/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(74419/500000)⟩, ⟨areaIndex (2,5,9),false,(875739/1000000)⟩, ⟨areaIndex (3,5,9),true,(66259/200000)⟩,
   ⟨areaIndex (1,4,5),false,(274027/500000)⟩, ⟨areaIndex (3,5,8),false,(54251/100000)⟩, ⟨areaIndex (0,4,5),false,(451611/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(29059/200000)⟩, ⟨areaIndex (0,7,9),true,(176647/1000000)⟩, ⟨areaIndex (4,5,9),true,(124261/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(177823/1000000)⟩, ⟨areaIndex (1,5,8),true,(75487/500000)⟩, ⟨areaIndex (1,3,9),true,(35343/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[334, 351, 300, 9, 377, 11, 16],⟨areaIndex (1,8,9),true,(18897/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[334, 350, 47, 23, 335, 370],⟨areaIndex (0,4,7),false,(580529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[335, 351, 48, 24, 267, 292],⟨areaIndex (2,5,7),false,(30859/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[336, 46, 74, 12, 8, 43],⟨areaIndex (4,5,8),false,(81643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[2, 348, 370, 304, 384, 149, 25],⟨areaIndex (1,3,8),true,(9779/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[23, 57, 371, 76, 381, 69, 25],⟨areaIndex (2,3,8),true,(33331/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[330, 49, 16, 1, 370, 363, 19],⟨areaIndex (2,8,9),true,(20547/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[297, 50, 361, 1, 325, 8],⟨areaIndex (2,8,9),false,(560597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[298, 51, 362, 2, 47, 48],⟨areaIndex (3,4,8),false,(10209/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 353, 356, 361, 381, 18],⟨areaIndex (0,3,7),true,(158839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 354, 357, 362, 155, 5],⟨areaIndex (1,3,7),true,(86729/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[2, 355, 358, 363, 22, 27, 10],⟨areaIndex (1,7,9),true,(178829/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(178829/1000000)⟩, ⟨areaIndex (1,3,7),true,(86729/500000)⟩, ⟨areaIndex (0,3,7),true,(158839/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(10209/20000)⟩, ⟨areaIndex (2,8,9),false,(560597/1000000)⟩, ⟨areaIndex (2,8,9),true,(20547/200000)⟩,
   ⟨areaIndex (2,3,8),true,(33331/125000)⟩, ⟨areaIndex (1,3,8),true,(9779/40000)⟩, ⟨areaIndex (4,5,8),false,(81643/250000)⟩,
   ⟨areaIndex (2,5,7),false,(30859/50000)⟩, ⟨areaIndex (0,4,7),false,(580529/1000000)⟩, ⟨areaIndex (1,8,9),true,(18897/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[3, 356, 359, 364, 52, 8],⟨areaIndex (4,5,7),false,(127971/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[17, 65, 360, 362, 77, 7],⟨areaIndex (2,3,7),true,(85813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[18, 66, 361, 363, 53, 59, 369],⟨areaIndex (2,4,7),false,(101581/250000)⟩⟩, .regular ⟨.polynomial 23,[348, 5, 364],⟨areaIndex (0,5,7),false,(314149/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 376, 371],⟨areaIndex (1,2,4),true,(167419/500000)⟩⟩, .regular ⟨.polynomial 35,[377, 16, 359],⟨areaIndex (1,4,9),true,(42147/125000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 67, 370],⟨areaIndex (2,3,4),true,(94511/250000)⟩⟩, .regular ⟨.polynomial 38,[400, 163, 397, 33, 312],⟨areaIndex (1,2,5),true,(253713/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 31, 384, 165, 342],⟨areaIndex (1,2,3),true,(31803/250000)⟩⟩, .regular ⟨.polynomial 55,[4, 378, 385, 2, 350],⟨areaIndex (2,4,9),true,(9553/100000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 372, 167, 379, 61],⟨areaIndex (1,3,9),true,(70687/500000)⟩⟩, .regular ⟨.polynomial 40,[3, 66, 167, 377, 313],⟨areaIndex (1,5,8),true,(6039/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(6039/40000)⟩, ⟨areaIndex (1,3,9),true,(70687/500000)⟩, ⟨areaIndex (2,4,9),true,(9553/100000)⟩,
   ⟨areaIndex (1,2,3),true,(31803/250000)⟩, ⟨areaIndex (1,2,5),true,(253713/1000000)⟩, ⟨areaIndex (2,3,4),true,(94511/250000)⟩,
   ⟨areaIndex (1,4,9),true,(42147/125000)⟩, ⟨areaIndex (1,2,4),true,(167419/500000)⟩, ⟨areaIndex (0,5,7),false,(314149/500000)⟩,
   ⟨areaIndex (2,4,7),false,(101581/250000)⟩, ⟨areaIndex (2,3,7),true,(85813/500000)⟩, ⟨areaIndex (4,5,7),false,(127971/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 56,[374, 298, 6, 33, 1, 324, 349],⟨areaIndex (0,8,9),true,(58671/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 379, 372, 290, 391, 89, 22],⟨areaIndex (0,3,8),true,(177831/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[406, 380, 397, 26, 404, 20, 350],⟨areaIndex (0,2,8),true,(3589/25000)⟩⟩, .regular ⟨.polynomial 41,[319, 12, 40, 379, 384, 372, 91],⟨areaIndex (4,7,9),false,(203443/500000)⟩⟩,
   .regular ⟨.polynomial 58,[362, 2, 379],⟨areaIndex (0,4,8),false,(23743/62500)⟩⟩, .regular ⟨.polynomial 42,[362, 3, 72],⟨areaIndex (0,5,8),false,(421953/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[363, 4, 101],⟨areaIndex (3,5,8),false,(271251/500000)⟩⟩, .regular ⟨.polynomial 59,[331, 6, 373],⟨areaIndex (0,4,9),true,(319087/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 197, 84],⟨areaIndex (1,5,7),true,(353069/1000000)⟩⟩, .regular ⟨.polynomial 33,[382, 2, 380],⟨areaIndex (5,7,8),false,(178251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[368, 385, 334, 8, 415, 13, 17],⟨areaIndex (1,2,8),true,(29769/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[369, 386, 335, 9, 412, 12, 17],⟨areaIndex (1,8,9),true,(75591/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(75591/500000)⟩, ⟨areaIndex (1,2,8),true,(29769/200000)⟩, ⟨areaIndex (5,7,8),false,(178251/500000)⟩,
   ⟨areaIndex (1,5,7),true,(353069/1000000)⟩, ⟨areaIndex (0,4,9),true,(319087/1000000)⟩, ⟨areaIndex (3,5,8),false,(271251/500000)⟩,
   ⟨areaIndex (0,5,8),false,(421953/1000000)⟩, ⟨areaIndex (0,4,8),false,(23743/62500)⟩, ⟨areaIndex (4,7,9),false,(203443/500000)⟩,
   ⟨areaIndex (0,2,8),true,(3589/25000)⟩, ⟨areaIndex (0,3,8),true,(177831/1000000)⟩, ⟨areaIndex (0,8,9),true,(58671/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[369, 385, 82, 26, 370, 405],⟨areaIndex (0,4,7),false,(14513/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[370, 386, 83, 27, 416, 362, 398],⟨areaIndex (1,4,7),false,(294741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[371, 387, 84, 28, 416, 362],⟨areaIndex (1,5,7),false,(34851/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[372, 388, 85, 29, 304, 329],⟨areaIndex (2,5,7),false,(154293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,5,9, true⟩,[373, 389, 86, 30, 407, 332],⟨areaIndex (5,7,9),false,(522391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[374, 84, 112, 15, 419, 365],⟨areaIndex (1,5,8),false,(222541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[375, 85, 113, 16, 307, 332],⟨areaIndex (2,5,8),false,(171741/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[376, 86, 114, 17, 48, 83],⟨areaIndex (4,5,8),false,(326567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[7, 388, 410, 344, 424, 189, 33],⟨areaIndex (1,3,8),true,(244477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[29, 97, 411, 116, 421, 109, 31],⟨areaIndex (2,3,8),true,(266657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[374, 401, 406, 11, 34, 65, 389],⟨areaIndex (7,8,9),true,(104297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[372, 398, 407, 2, 372],⟨areaIndex (1,4,8),false,(1769/5000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(1769/5000)⟩, ⟨areaIndex (7,8,9),true,(104297/1000000)⟩, ⟨areaIndex (2,3,8),true,(266657/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(244477/1000000)⟩, ⟨areaIndex (4,5,8),false,(326567/1000000)⟩, ⟨areaIndex (2,5,8),false,(171741/500000)⟩,
   ⟨areaIndex (1,5,8),false,(222541/500000)⟩, ⟨areaIndex (5,7,9),false,(522391/1000000)⟩, ⟨areaIndex (2,5,7),false,(154293/250000)⟩,
   ⟨areaIndex (1,5,7),false,(34851/50000)⟩, ⟨areaIndex (1,4,7),false,(294741/500000)⟩, ⟨areaIndex (0,4,7),false,(14513/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[373, 399, 408, 3, 370, 398],⟨areaIndex (4,8,9),false,(258841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[339, 92, 403, 3, 30, 366],⟨areaIndex (2,4,8),false,(80843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[340, 93, 404, 4, 89, 90],⟨areaIndex (3,4,8),false,(102089/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[341, 94, 405, 5, 36, 403, 38],⟨areaIndex (4,7,8),false,(155457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[12, 104, 140, 406, 368, 11],⟨areaIndex (7,8,9),false,(439671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[2, 397, 400, 405, 429, 428, 26],⟨areaIndex (0,2,7),true,(6291/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[3, 398, 401, 406, 426, 28],⟨areaIndex (0,3,7),true,(79421/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[4, 399, 402, 407, 34, 38, 20],⟨areaIndex (1,2,7),true,(168981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[5, 400, 403, 408, 201, 11],⟨areaIndex (1,3,7),true,(173461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[6, 401, 404, 409, 34, 39, 21],⟨areaIndex (1,7,9),true,(89417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[7, 402, 405, 410, 7],⟨areaIndex (3,4,7),false,(64889/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[8, 403, 406, 411, 412, 28],⟨areaIndex (3,5,7),false,(327877/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(327877/1000000)⟩, ⟨areaIndex (3,4,7),false,(64889/200000)⟩, ⟨areaIndex (1,7,9),true,(89417/500000)⟩,
   ⟨areaIndex (1,3,7),true,(173461/1000000)⟩, ⟨areaIndex (1,2,7),true,(168981/1000000)⟩, ⟨areaIndex (0,3,7),true,(79421/500000)⟩,
   ⟨areaIndex (0,2,7),true,(6291/31250)⟩, ⟨areaIndex (7,8,9),false,(439671/1000000)⟩, ⟨areaIndex (4,7,8),false,(155457/500000)⟩,
   ⟨areaIndex (3,4,8),false,(102089/200000)⟩, ⟨areaIndex (2,4,8),false,(80843/250000)⟩, ⟨areaIndex (4,8,9),false,(258841/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[9, 404, 407, 412, 100, 16],⟨areaIndex (4,5,7),false,(127969/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[30, 113, 408, 410, 125, 15],⟨areaIndex (2,3,7),true,(17163/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[31, 114, 409, 411, 101, 107, 417],⟨areaIndex (2,4,7),false,(406319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[32, 115, 410, 412, 420, 76, 56],⟨areaIndex (2,7,9),true,(25357/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(25357/250000)⟩, ⟨areaIndex (2,4,7),false,(406319/1000000)⟩, ⟨areaIndex (2,3,7),true,(17163/100000)⟩,
   ⟨areaIndex (4,5,7),false,(127969/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(55690094373/250000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(110601831631/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(292409/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(309069789057/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(113649/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(269409/1000000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,8),false,(100539/500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(358227/1000000)⟩, ⟨areaIndex (0,2,3),true,(124807300149/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(416795146419/500000000000)⟩, ⟨areaIndex (0,2,4),true,(177244182449/500000000000)⟩, ⟨areaIndex (0,2,4),false,(42119449539/50000000000)⟩,
   ⟨areaIndex (0,2,5),true,(4481/15625)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(6291/31250)⟩,
   ⟨areaIndex (0,2,7),false,(36583/50000)⟩, ⟨areaIndex (0,2,8),true,(3589/25000)⟩, ⟨areaIndex (0,2,8),false,(21759/40000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(137530983567/200000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(52294935721/62500000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(79421/500000)⟩, ⟨areaIndex (0,3,7),false,(21999/50000)⟩, ⟨areaIndex (0,3,8),true,(177831/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(108461/250000)⟩, ⟨areaIndex (0,3,9),true,(23409/125000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(451611/1000000)⟩, ⟨areaIndex (0,4,7),true,(58949/200000)⟩,
   ⟨areaIndex (0,4,7),false,(14513/25000)⟩, ⟨areaIndex (0,4,8),true,(21749/200000)⟩, ⟨areaIndex (0,4,8),false,(23743/62500)⟩,
   ⟨areaIndex (0,4,9),true,(319087/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(347157/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(314149/500000)⟩, ⟨areaIndex (0,5,8),true,(39951/250000)⟩, ⟨areaIndex (0,5,8),false,(421953/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(37399747/100000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(236869/1000000)⟩, ⟨areaIndex (0,7,9),true,(176647/1000000)⟩, ⟨areaIndex (0,7,9),false,(739109/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(58671/500000)⟩, ⟨areaIndex (0,8,9),false,(70099/125000)⟩, ⟨areaIndex (1,2,3),true,(31803/250000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(167419/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(253713/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(168981/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(662217/1000000)⟩, ⟨areaIndex (1,2,8),true,(29769/200000)⟩, ⟨areaIndex (1,2,8),false,(520449/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(287643121801/500000000000)⟩, ⟨areaIndex (1,3,4),true,(707591/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(175455328159/200000000000)⟩, ⟨areaIndex (1,3,5),true,(707591/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(173461/1000000)⟩, ⟨areaIndex (1,3,7),false,(61317/125000)⟩, ⟨areaIndex (1,3,8),true,(244477/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(505277/1000000)⟩, ⟨areaIndex (1,3,9),true,(70687/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(139012109631/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(274027/500000)⟩, ⟨areaIndex (1,4,7),true,(293741/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(294741/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(1769/5000)⟩,
   ⟨areaIndex (1,4,9),true,(42147/125000)⟩, ⟨areaIndex (1,4,9),false,(889398168369/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(353069/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(34851/50000)⟩, ⟨areaIndex (1,5,8),true,(6039/40000)⟩, ⟨areaIndex (1,5,8),false,(222541/500000)⟩,
   ⟨areaIndex (1,5,9),true,(83534249/250000000)⟩, ⟨areaIndex (1,5,9),false,(194534744079/200000000000)⟩, ⟨areaIndex (1,7,8),true,(107741/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(277427/1000000)⟩, ⟨areaIndex (1,7,9),true,(89417/500000)⟩, ⟨areaIndex (1,7,9),false,(732533/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(75591/500000)⟩, ⟨areaIndex (1,8,9),false,(586883/1000000)⟩, ⟨areaIndex (2,3,4),true,(94511/250000)⟩,
   ⟨areaIndex (2,3,4),false,(716521/1000000)⟩, ⟨areaIndex (2,3,5),true,(367263/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(17163/100000)⟩, ⟨areaIndex (2,3,7),false,(474219/1000000)⟩, ⟨areaIndex (2,3,8),true,(266657/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(533647/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(442214353737/1000000000000)⟩,
   ⟨areaIndex (2,4,5),true,(283479/1000000)⟩, ⟨areaIndex (2,4,5),false,(30774631539/50000000000)⟩, ⟨areaIndex (2,4,7),true,(56709/500000)⟩,
   ⟨areaIndex (2,4,7),false,(406319/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(80843/250000)⟩,
   ⟨areaIndex (2,4,9),true,(9553/100000)⟩, ⟨areaIndex (2,4,9),false,(716521/1000000)⟩, ⟨areaIndex (2,5,7),true,(322029/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(154293/250000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(171741/500000)⟩,
   ⟨areaIndex (2,5,9),true,(132429/1000000)⟩, ⟨areaIndex (2,5,9),false,(875739/1000000)⟩, ⟨areaIndex (2,7,8),true,(33669/250000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,7,9),true,(25357/250000)⟩, ⟨areaIndex (2,7,9),false,(15506458823/31250000000)⟩,
   ⟨areaIndex (2,8,9),true,(20547/200000)⟩, ⟨areaIndex (2,8,9),false,(560597/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(132737/500000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(64889/200000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(102089/200000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(327877/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(280353/1000000)⟩, ⟨areaIndex (3,5,8),false,(271251/500000)⟩, ⟨areaIndex (3,5,9),true,(66259/200000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(236869/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(45168282471/100000000000)⟩, ⟨areaIndex (3,8,9),true,(15711/100000)⟩,
   ⟨areaIndex (3,8,9),false,(149953/250000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(127969/500000)⟩,
   ⟨areaIndex (4,5,8),true,(97479/1000000)⟩, ⟨areaIndex (4,5,8),false,(326567/1000000)⟩, ⟨areaIndex (4,5,9),true,(124261/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(285527539/500000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(155457/500000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(203443/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),false,(258841/500000)⟩, ⟨areaIndex (5,7,8),true,(94353/1000000)⟩, ⟨areaIndex (5,7,8),false,(178251/500000)⟩,
   ⟨areaIndex (5,7,9),true,(29059/200000)⟩, ⟨areaIndex (5,7,9),false,(522391/1000000)⟩, ⟨areaIndex (7,8,9),true,(104297/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(439671/1000000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmStage0
