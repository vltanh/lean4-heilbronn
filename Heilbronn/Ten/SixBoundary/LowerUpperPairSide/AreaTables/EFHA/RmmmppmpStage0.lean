module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmpStage0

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(292530434519/500000000000)⟩, ⟨areaIndex (4,5,9),false,(285527539/500000000)⟩, ⟨areaIndex (3,7,9),false,(45168282471/100000000000)⟩,
   ⟨areaIndex (3,4,8),false,(67429946577/125000000000)⟩, ⟨areaIndex (2,5,9),false,(886708468739/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(777986559387/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(30774631539/50000000000)⟩, ⟨areaIndex (2,3,9),false,(442214353737/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(959247493/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(826252269/1000000000)⟩, ⟨areaIndex (1,5,9),false,(194534744079/200000000000)⟩, ⟨areaIndex (1,4,9),false,(889398168369/1000000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(175455328159/200000000000)⟩,
   ⟨areaIndex (1,2,9),false,(287643121801/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(52294935721/62500000000)⟩, ⟨areaIndex (0,2,9),false,(137530983567/200000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(42119449539/50000000000)⟩, ⟨areaIndex (0,2,3),false,(416795146419/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(309069789057/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(55690094373/250000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(83534249/250000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(139012109631/1000000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(37399747/100000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,7),true,(173871953057/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(230824390643/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(177244182449/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(124807300149/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(110601831631/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (292530434519/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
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
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (67429946577/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (886708468739/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (777986559387/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (83534249/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (173871953057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 1 3 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 7 2 3 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 0 3 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 8 0 4 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 8 2 4 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 3 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 9 1 3 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 1 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 2 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 3 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (4,7,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,4,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 4 0 7 8 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,4,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (0,5,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 7 2 4 5 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (0,3,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms59 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,3,4,5)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,3,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,5,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def terms65 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation66 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 8 0 1 3 5

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,3,7,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,3,4,5)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,5,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,3,4,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (3,4,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((18496/15625),[(2,4,9)]), ((-18496/15625),[(2,5,9)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := box_seed hbox hs (0,2,5) true true
          [((-1),[2, 5]), ((1),[0, 2])] (230824390643/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((12/25) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (12/25))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   clause59_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   clause65_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 36],⟨areaIndex (1,7,8),false,(277427/1000000)⟩⟩, .regular ⟨.polynomial 1,[23, 67, 42],⟨areaIndex (0,4,7),false,(650719/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 68, 40],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 52, 41],⟨areaIndex (2,5,7),false,(12082/15625)⟩⟩,
   .regular ⟨.polynomial 4,[72, 64, 70, 67, 2],⟨areaIndex (0,3,8),true,(112477/1000000)⟩⟩, .regular ⟨.polynomial 5,[82, 58, 80, 63, 22],⟨areaIndex (0,1,9),true,(48221/500000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 62, 64, 63, 17],⟨areaIndex (1,2,3),true,(101741/1000000)⟩⟩, .regular ⟨.polynomial 7,[79, 46, 75, 55, 16],⟨areaIndex (0,3,9),true,(106209/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 44, 3, 49, 11],⟨areaIndex (0,3,7),true,(139037/1000000)⟩⟩, .regular ⟨.polynomial 9,[84, 49, 77, 63, 23],⟨areaIndex (0,4,8),true,(21749/200000)⟩⟩,
   .regular ⟨.polynomial 10,[78, 40, 74, 49, 30],⟨areaIndex (3,4,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 11,[81, 48, 78, 54, 19],⟨areaIndex (0,5,8),true,(134419/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(134419/1000000)⟩, ⟨areaIndex (3,4,7),true,(25703/250000)⟩, ⟨areaIndex (0,4,8),true,(21749/200000)⟩,
   ⟨areaIndex (0,3,7),true,(139037/1000000)⟩, ⟨areaIndex (0,3,9),true,(106209/1000000)⟩, ⟨areaIndex (1,2,3),true,(101741/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(48221/500000)⟩, ⟨areaIndex (0,3,8),true,(112477/1000000)⟩, ⟨areaIndex (2,5,7),false,(12082/15625)⟩,
   ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(650719/1000000)⟩, ⟨areaIndex (1,7,8),false,(277427/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 51, 65, 60, 17],⟨areaIndex (1,3,9),true,(94077/1000000)⟩⟩, .regular ⟨.polynomial 13,[70, 73, 53, 86, 67, 4, 11],⟨areaIndex (1,3,8),true,(158931/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64, 74, 51, 83, 57, 5, 11],⟨areaIndex (2,3,8),true,(36299/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 58, 51, 85, 75, 65, 11],⟨areaIndex (0,3,8),true,(7997/62500)⟩⟩,
   .regular ⟨.polynomial 16,[80, 50, 46, 0, 78, 52, 19],⟨areaIndex (0,7,9),true,(37961/200000)⟩⟩, .regular ⟨.polynomial 17,[63, 51, 47, 2, 61, 53, 20],⟨areaIndex (2,7,9),true,(95423/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 80, 78, 57, 2, 48, 18],⟨areaIndex (0,3,7),true,(72719/500000)⟩⟩, .regular ⟨.polynomial 19,[55, 72, 70, 58, 5, 49, 19],⟨areaIndex (1,3,7),true,(150363/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[96, 51, 77, 80, 95, 56, 42],⟨areaIndex (1,7,8),true,(106231/1000000)⟩⟩, .regular ⟨.polynomial 21,[93, 50, 71, 81, 91, 57, 42],⟨areaIndex (2,7,8),true,(124097/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 82, 84, 58, 14, 53, 44],⟨areaIndex (7,8,9),true,(49639/500000)⟩⟩, .regular ⟨.polynomial 23,[45, 4, 12],⟨areaIndex (0,4,7),false,(588469/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(588469/1000000)⟩, ⟨areaIndex (7,8,9),true,(49639/500000)⟩, ⟨areaIndex (2,7,8),true,(124097/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(106231/1000000)⟩, ⟨areaIndex (1,3,7),true,(150363/1000000)⟩, ⟨areaIndex (0,3,7),true,(72719/500000)⟩,
   ⟨areaIndex (2,7,9),true,(95423/1000000)⟩, ⟨areaIndex (0,7,9),true,(37961/200000)⟩, ⟨areaIndex (0,3,8),true,(7997/62500)⟩,
   ⟨areaIndex (2,3,8),true,(36299/200000)⟩, ⟨areaIndex (1,3,8),true,(158931/1000000)⟩, ⟨areaIndex (1,3,9),true,(94077/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45, 5, 62],⟨areaIndex (0,5,7),false,(641699/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 85, 56],⟨areaIndex (0,4,7),true,(58949/200000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 86, 55],⟨areaIndex (0,5,7),true,(320419/1000000)⟩⟩, .regular ⟨.polynomial 27,[73, 9, 57],⟨areaIndex (2,4,9),true,(281423/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 64, 59],⟨areaIndex (3,4,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 29,[60, 59, 6],⟨areaIndex (4,8,9),true,(142639/500000)⟩⟩,
   .regular ⟨.polynomial 30,[98],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 31,[73],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[74],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[83],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 33,[81],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[57, 24, 9, 16, 112, 28, 94],⟨areaIndex (1,2,7),true,(128409/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(128409/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (4,8,9),true,(142639/500000)⟩, ⟨areaIndex (3,4,8),true,(72203/250000)⟩, ⟨areaIndex (2,4,9),true,(281423/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(320419/1000000)⟩, ⟨areaIndex (0,4,7),true,(58949/200000)⟩, ⟨areaIndex (0,5,7),false,(641699/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[58, 25, 10, 17, 30, 23, 89],⟨areaIndex (1,7,9),true,(39729/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[58, 75, 10, 18, 109, 87],⟨areaIndex (2,3,7),true,(28211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[59, 76, 11, 19, 108, 5],⟨areaIndex (2,5,7),false,(127379/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[15, 70, 99, 29, 107, 20],⟨areaIndex (0,3,8),true,(136553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[16, 71, 100, 30, 102, 23],⟨areaIndex (0,8,9),true,(9047/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[17, 72, 101, 31, 118, 100, 5],⟨areaIndex (1,2,8),true,(64469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[18, 73, 102, 32, 118, 99, 22],⟨areaIndex (1,3,8),true,(236403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[19, 74, 103, 33, 37, 96, 6],⟨areaIndex (1,8,9),true,(52441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[64, 74, 27, 18, 112, 83],⟨areaIndex (3,4,7),true,(26119/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[20, 74, 105, 33, 117, 95, 7],⟨areaIndex (2,3,8),true,(9477/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[60, 17, 100, 3, 121, 114],⟨areaIndex (0,4,8),true,(54991/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[61, 18, 101, 4, 105, 95, 19],⟨areaIndex (2,8,9),true,(5751/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(5751/40000)⟩, ⟨areaIndex (0,4,8),true,(54991/500000)⟩, ⟨areaIndex (2,3,8),true,(9477/40000)⟩,
   ⟨areaIndex (3,4,7),true,(26119/250000)⟩, ⟨areaIndex (1,8,9),true,(52441/250000)⟩, ⟨areaIndex (1,3,8),true,(236403/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(64469/500000)⟩, ⟨areaIndex (0,8,9),true,(9047/62500)⟩, ⟨areaIndex (0,3,8),true,(136553/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(127379/200000)⟩, ⟨areaIndex (2,3,7),true,(28211/200000)⟩, ⟨areaIndex (1,7,9),true,(39729/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[62, 19, 102, 5, 59, 87],⟨areaIndex (4,8,9),false,(109117/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[60, 19, 5, 103, 125, 71, 41],⟨areaIndex (0,3,8),false,(52657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 87, 93, 4, 127, 126, 124],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[18, 88, 94, 5, 18],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[19, 89, 95, 6, 17, 18],⟨areaIndex (3,4,8),false,(538667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 84, 89, 8, 121, 13],⟨areaIndex (0,3,7),true,(73151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 85, 90, 9, 46, 116, 13],⟨areaIndex (0,7,9),true,(43033/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[2, 86, 91, 10, 42, 108, 11],⟨areaIndex (1,7,9),true,(22009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[3, 87, 92, 11, 104, 28, 8],⟨areaIndex (2,7,9),true,(67689/500000)⟩⟩, .regular ⟨.polynomial 34,[117, 34],⟨areaIndex (0,4,9),true,(87391/125000)⟩⟩,
   .regular ⟨.polynomial 0,[37, 94],⟨areaIndex (1,3,4),true,(706081/1000000)⟩⟩, .regular ⟨.polynomial 35,[38, 36],⟨areaIndex (1,4,9),true,(712359/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(712359/1000000)⟩, ⟨areaIndex (1,3,4),true,(706081/1000000)⟩, ⟨areaIndex (0,4,9),true,(87391/125000)⟩,
   ⟨areaIndex (2,7,9),true,(67689/500000)⟩, ⟨areaIndex (1,7,9),true,(22009/100000)⟩, ⟨areaIndex (0,7,9),true,(43033/200000)⟩,
   ⟨areaIndex (0,3,7),true,(73151/500000)⟩, ⟨areaIndex (3,4,8),false,(538667/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩,
   ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,3,8),false,(52657/125000)⟩, ⟨areaIndex (4,8,9),false,(109117/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[38, 96],⟨areaIndex (2,3,5),true,(723947/1000000)⟩⟩, .regular ⟨.polynomial 36,[28, 97],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 122, 93],⟨areaIndex (0,4,7),true,(147991/500000)⟩⟩, .regular ⟨.polynomial 38,[83, 8, 93],⟨areaIndex (0,4,7),false,(142993/250000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 118, 109],⟨areaIndex (1,2,4),true,(157469/500000)⟩⟩, .regular ⟨.polynomial 40,[76, 9, 95],⟨areaIndex (1,4,7),false,(576309/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[112, 9, 96],⟨areaIndex (2,4,9),true,(160689/500000)⟩⟩, .regular ⟨.polynomial 42,[22, 103, 98],⟨areaIndex (3,4,8),true,(72619/250000)⟩⟩,
   .regular ⟨.polynomial 43,[145, 135, 142, 140, 37],⟨areaIndex (0,2,5),true,(4481/15625)⟩⟩, .regular ⟨.polynomial 4,[137, 129, 15, 22, 5],⟨areaIndex (0,3,8),true,(35243/250000)⟩⟩,
   .regular ⟨.polynomial 5,[147, 10, 145, 128, 87],⟨areaIndex (0,1,9),true,(98643/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 58, 129, 12, 82],⟨areaIndex (1,2,3),true,(13393/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(13393/125000)⟩, ⟨areaIndex (0,1,9),true,(98643/1000000)⟩, ⟨areaIndex (0,3,8),true,(35243/250000)⟩,
   ⟨areaIndex (0,2,5),true,(4481/15625)⟩, ⟨areaIndex (3,4,8),true,(72619/250000)⟩, ⟨areaIndex (2,4,9),true,(160689/500000)⟩,
   ⟨areaIndex (1,4,7),false,(576309/1000000)⟩, ⟨areaIndex (1,2,4),true,(157469/500000)⟩, ⟨areaIndex (0,4,7),false,(142993/250000)⟩,
   ⟨areaIndex (0,4,7),true,(147991/500000)⟩, ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(723947/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[144, 111, 140, 120, 37],⟨areaIndex (0,3,9),true,(60857/500000)⟩⟩, .regular ⟨.polynomial 8,[141, 109, 3, 28, 20],⟨areaIndex (0,3,7),true,(147159/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 113, 15, 122, 39],⟨areaIndex (1,3,9),true,(20979/200000)⟩⟩, .regular ⟨.polynomial 9,[150, 7, 143, 129, 89],⟨areaIndex (0,4,8),true,(6887/62500)⟩⟩,
   .regular ⟨.polynomial 10,[144, 106, 13, 115, 96],⟨areaIndex (3,4,7),true,(52303/500000)⟩⟩, .regular ⟨.polynomial 11,[8, 114, 144, 120, 44],⟨areaIndex (0,5,8),true,(9961/62500)⟩⟩,
   .regular ⟨.polynomial 45,[0, 114, 138, 115, 28],⟨areaIndex (5,7,8),true,(96779/1000000)⟩⟩, .regular ⟨.polynomial 46,[124, 116, 122, 11, 27],⟨areaIndex (4,5,8),true,(98993/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[140, 20, 57, 155, 25, 134, 14],⟨areaIndex (0,8,9),true,(168729/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 124, 117, 12, 141, 20, 42],⟨areaIndex (0,3,8),true,(42269/250000)⟩⟩,
   .regular ⟨.polynomial 18,[118, 24, 142, 121, 0, 112, 33],⟨areaIndex (0,3,7),true,(81923/500000)⟩⟩, .regular ⟨.polynomial 19,[119, 23, 62, 122, 40, 113, 34],⟨areaIndex (1,3,7),true,(179833/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(179833/1000000)⟩, ⟨areaIndex (0,3,7),true,(81923/500000)⟩, ⟨areaIndex (0,3,8),true,(42269/250000)⟩,
   ⟨areaIndex (0,8,9),true,(168729/1000000)⟩, ⟨areaIndex (4,5,8),true,(98993/1000000)⟩, ⟨areaIndex (5,7,8),true,(96779/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9961/62500)⟩, ⟨areaIndex (3,4,7),true,(52303/500000)⟩, ⟨areaIndex (0,4,8),true,(6887/62500)⟩,
   ⟨areaIndex (1,3,9),true,(20979/200000)⟩, ⟨areaIndex (0,3,7),true,(147159/1000000)⟩, ⟨areaIndex (0,3,9),true,(60857/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[160, 115, 25, 144, 159, 120, 106],⟨areaIndex (1,7,8),true,(53787/500000)⟩⟩, .regular ⟨.polynomial 21,[157, 6, 24, 145, 16, 121, 106],⟨areaIndex (2,7,8),true,(67123/500000)⟩⟩,
   .regular ⟨.polynomial 22,[125, 146, 28, 122, 13, 117, 108],⟨areaIndex (7,8,9),true,(25393/250000)⟩⟩, .regular ⟨.polynomial 23,[109, 4, 10],⟨areaIndex (0,4,7),false,(568267/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[109, 5, 126],⟨areaIndex (0,5,7),false,(623291/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 149, 120],⟨areaIndex (0,4,7),true,(4628/15625)⟩⟩,
   .regular ⟨.polynomial 26,[12, 150, 11],⟨areaIndex (0,5,7),true,(69831/200000)⟩⟩, .regular ⟨.polynomial 48,[145, 6, 122],⟨areaIndex (1,4,7),true,(146787/500000)⟩⟩,
   .regular ⟨.polynomial 49,[137, 135, 12],⟨areaIndex (2,4,5),true,(284993/1000000)⟩⟩, .regular ⟨.polynomial 28,[16, 129, 124],⟨areaIndex (3,4,8),true,(145303/500000)⟩⟩,
   .regular ⟨.polynomial 50,[132, 130, 15],⟨areaIndex (3,5,8),true,(282779/1000000)⟩⟩, .regular ⟨.polynomial 32,[34],⟨areaIndex (3,4,5),false,(276053/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(276053/1000000)⟩, ⟨areaIndex (3,5,8),true,(282779/1000000)⟩, ⟨areaIndex (3,4,8),true,(145303/500000)⟩,
   ⟨areaIndex (2,4,5),true,(284993/1000000)⟩, ⟨areaIndex (1,4,7),true,(146787/500000)⟩, ⟨areaIndex (0,5,7),true,(69831/200000)⟩,
   ⟨areaIndex (0,4,7),true,(4628/15625)⟩, ⟨areaIndex (0,5,7),false,(623291/1000000)⟩, ⟨areaIndex (0,4,7),false,(568267/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(25393/250000)⟩, ⟨areaIndex (2,7,8),true,(67123/500000)⟩, ⟨areaIndex (1,7,8),true,(53787/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(715007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[119, 20, 7, 14, 26, 22, 37],⟨areaIndex (1,7,9),true,(221033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[120, 4, 22, 16, 175, 26, 33],⟨areaIndex (1,2,8),true,(139709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[121, 5, 23, 17, 28, 24, 39],⟨areaIndex (1,8,9),true,(5587/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[121, 138, 9, 17, 172, 39],⟨areaIndex (2,3,7),true,(32229/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[122, 139, 10, 18, 32, 68],⟨areaIndex (2,5,7),false,(153003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[14, 133, 162, 26, 178, 43, 18],⟨areaIndex (1,3,8),true,(49507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[123, 133, 48, 13, 171, 142],⟨areaIndex (3,4,7),true,(104629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[15, 25, 164, 26, 176, 43, 3],⟨areaIndex (2,3,8),true,(32357/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[119, 11, 159, 2, 163, 153, 38],⟨areaIndex (2,8,9),true,(157439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[120, 12, 160, 3, 117, 145],⟨areaIndex (4,8,9),false,(5343/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[118, 137, 9, 15, 183, 129, 34],⟨areaIndex (0,3,7),false,(417061/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(417061/1000000)⟩, ⟨areaIndex (4,8,9),false,(5343/10000)⟩, ⟨areaIndex (2,8,9),true,(157439/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(32357/125000)⟩, ⟨areaIndex (3,4,7),true,(104629/1000000)⟩, ⟨areaIndex (1,3,8),true,(49507/200000)⟩,
   ⟨areaIndex (2,5,7),false,(153003/250000)⟩, ⟨areaIndex (2,3,7),true,(32229/200000)⟩, ⟨areaIndex (1,8,9),true,(5587/25000)⟩,
   ⟨areaIndex (1,2,8),true,(139709/1000000)⟩, ⟨areaIndex (1,7,9),true,(221033/1000000)⟩, ⟨areaIndex (2,3,4),false,(715007/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[119, 138, 10, 16, 126, 11, 156],⟨areaIndex (2,3,7),false,(446103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[76, 14, 152, 4, 40, 176],⟨areaIndex (0,5,8),true,(160571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[77, 15, 153, 5, 13, 14],⟨areaIndex (3,4,8),false,(516417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 142, 147, 7, 38, 53, 30],⟨areaIndex (0,7,9),true,(29403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[1, 143, 148, 8, 37, 52, 12],⟨areaIndex (1,7,9),true,(238317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[2, 144, 149, 9, 161, 46, 7],⟨areaIndex (2,7,9),true,(147183/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 27],⟨areaIndex (0,4,9),true,(350711/500000)⟩⟩, .regular ⟨.polynomial 0,[30, 151],⟨areaIndex (1,3,4),true,(22107/31250)⟩⟩,
   .regular ⟨.polynomial 35,[31, 29],⟨areaIndex (1,4,9),true,(178999/250000)⟩⟩, .regular ⟨.polynomial 36,[31, 153],⟨areaIndex (2,3,5),true,(45881/62500)⟩⟩,
   .regular ⟨.polynomial 38,[138, 6, 148],⟨areaIndex (0,4,7),false,(551913/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 179, 40],⟨areaIndex (0,5,7),true,(7007/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(7007/20000)⟩, ⟨areaIndex (0,4,7),false,(551913/1000000)⟩, ⟨areaIndex (2,3,5),true,(45881/62500)⟩,
   ⟨areaIndex (1,4,9),true,(178999/250000)⟩, ⟨areaIndex (1,3,4),true,(22107/31250)⟩, ⟨areaIndex (0,4,9),true,(350711/500000)⟩,
   ⟨areaIndex (2,7,9),true,(147183/1000000)⟩, ⟨areaIndex (1,7,9),true,(238317/1000000)⟩, ⟨areaIndex (0,7,9),true,(29403/125000)⟩,
   ⟨areaIndex (3,4,8),false,(516417/1000000)⟩, ⟨areaIndex (0,5,8),true,(160571/1000000)⟩, ⟨areaIndex (2,3,7),false,(446103/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[21, 174, 165],⟨areaIndex (1,2,4),true,(325709/1000000)⟩⟩, .regular ⟨.polynomial 40,[132, 8, 151],⟨areaIndex (1,4,7),false,(279041/500000)⟩⟩,
   .regular ⟨.polynomial 41,[168, 8, 152],⟨areaIndex (2,4,9),true,(333183/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 159, 154],⟨areaIndex (3,4,8),true,(290629/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[201, 7, 199, 182, 141],⟨areaIndex (0,1,9),true,(49539/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 50, 183, 9, 136],⟨areaIndex (1,2,3),true,(22477/200000)⟩⟩,
   .regular ⟨.polynomial 7,[198, 165, 194, 174, 29],⟨areaIndex (0,3,9),true,(61367/500000)⟩⟩, .regular ⟨.polynomial 44,[1, 166, 11, 175, 30],⟨areaIndex (1,3,9),true,(106631/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[203, 4, 196, 182, 142],⟨areaIndex (0,4,8),true,(110211/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 159, 37, 168, 140],⟨areaIndex (3,4,7),true,(104669/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 166, 190, 168, 22],⟨areaIndex (5,7,8),true,(49431/500000)⟩⟩, .regular ⟨.polynomial 47,[191, 14, 44, 206, 19, 185, 9],⟨areaIndex (0,8,9),true,(178643/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(178643/1000000)⟩, ⟨areaIndex (5,7,8),true,(49431/500000)⟩, ⟨areaIndex (3,4,7),true,(104669/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(110211/1000000)⟩, ⟨areaIndex (1,3,9),true,(106631/1000000)⟩, ⟨areaIndex (0,3,9),true,(61367/500000)⟩,
   ⟨areaIndex (1,2,3),true,(22477/200000)⟩, ⟨areaIndex (0,1,9),true,(49539/500000)⟩, ⟨areaIndex (3,4,8),true,(290629/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(333183/1000000)⟩, ⟨areaIndex (1,4,7),false,(279041/500000)⟩, ⟨areaIndex (1,2,4),true,(325709/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[49, 175, 168, 63, 192, 14, 30],⟨areaIndex (0,3,8),true,(45007/250000)⟩⟩, .regular ⟨.polynomial 54,[40, 169, 176, 3, 178, 171, 24],⟨areaIndex (4,5,8),true,(100621/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[170, 19, 194, 173, 1, 164, 27],⟨areaIndex (0,3,7),true,(42403/250000)⟩⟩, .regular ⟨.polynomial 19,[171, 18, 50, 174, 32, 165, 28],⟨areaIndex (1,3,7),true,(46609/250000)⟩⟩,
   .regular ⟨.polynomial 20,[212, 167, 20, 196, 211, 172, 158],⟨areaIndex (1,7,8),true,(107723/1000000)⟩⟩, .regular ⟨.polynomial 21,[209, 6, 19, 197, 68, 173, 158],⟨areaIndex (2,7,8),true,(135909/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[177, 198, 23, 174, 11, 169, 160],⟨areaIndex (7,8,9),true,(5097/50000)⟩⟩, .regular ⟨.polynomial 24,[160, 4, 177],⟨areaIndex (0,5,7),false,(24701/40000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 200, 171],⟨areaIndex (0,4,7),true,(296211/1000000)⟩⟩, .regular ⟨.polynomial 26,[31, 201, 10],⟨areaIndex (0,5,7),true,(352433/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[196, 5, 173],⟨areaIndex (1,4,7),true,(293723/1000000)⟩⟩, .regular ⟨.polynomial 49,[188, 186, 9],⟨areaIndex (2,4,5),true,(286621/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(286621/1000000)⟩, ⟨areaIndex (1,4,7),true,(293723/1000000)⟩, ⟨areaIndex (0,5,7),true,(352433/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(296211/1000000)⟩, ⟨areaIndex (0,5,7),false,(24701/40000)⟩, ⟨areaIndex (7,8,9),true,(5097/50000)⟩,
   ⟨areaIndex (2,7,8),true,(135909/1000000)⟩, ⟨areaIndex (1,7,8),true,(107723/1000000)⟩, ⟨areaIndex (1,3,7),true,(46609/250000)⟩,
   ⟨areaIndex (0,3,7),true,(42403/250000)⟩, ⟨areaIndex (4,5,8),true,(100621/1000000)⟩, ⟨areaIndex (0,3,8),true,(45007/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[14, 180, 175],⟨areaIndex (3,4,8),true,(290669/1000000)⟩⟩, .regular ⟨.polynomial 50,[183, 181, 14],⟨areaIndex (3,5,8),true,(142431/500000)⟩⟩,
   .regular ⟨.polynomial 32,[28],⟨areaIndex (3,4,5),false,(16619/62500)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(713379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[170, 3, 19, 15, 225, 22, 27],⟨areaIndex (1,2,8),true,(72811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[171, 4, 20, 16, 24, 21, 32],⟨areaIndex (1,8,9),true,(29101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[171, 188, 8, 15, 222, 32],⟨areaIndex (2,3,7),true,(167843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[172, 189, 9, 16, 82, 118],⟨areaIndex (2,5,7),false,(60607/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[33, 183, 212, 23, 228, 36, 16],⟨areaIndex (1,3,8),true,(251937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[173, 183, 41, 12, 228, 164],⟨areaIndex (1,4,7),false,(273017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 23, 214, 44, 226, 36, 3],⟨areaIndex (2,3,8),true,(66553/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[169, 10, 209, 2, 213, 203, 32],⟨areaIndex (2,8,9),true,(6479/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(6479/40000)⟩, ⟨areaIndex (2,3,8),true,(66553/250000)⟩, ⟨areaIndex (1,4,7),false,(273017/500000)⟩,
   ⟨areaIndex (1,3,8),true,(251937/1000000)⟩, ⟨areaIndex (2,5,7),false,(60607/100000)⟩, ⟨areaIndex (2,3,7),true,(167843/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(29101/125000)⟩, ⟨areaIndex (1,2,8),true,(72811/500000)⟩, ⟨areaIndex (2,3,4),false,(713379/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(16619/62500)⟩, ⟨areaIndex (3,5,8),true,(142431/500000)⟩, ⟨areaIndex (3,4,8),true,(290669/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[170, 11, 210, 3, 167, 195],⟨areaIndex (4,8,9),false,(529837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[168, 187, 44, 14, 233, 179, 30],⟨areaIndex (0,3,7),false,(416563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[169, 188, 45, 15, 176, 10, 206],⟨areaIndex (2,3,7),false,(445047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[170, 189, 46, 16, 43, 198],⟨areaIndex (3,4,7),true,(20937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[127, 14, 203, 5, 91, 227],⟨areaIndex (0,5,8),true,(16123/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[128, 15, 204, 6, 13, 14],⟨areaIndex (3,4,8),false,(101779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 193, 198, 2, 35, 47, 30],⟨areaIndex (0,7,9),true,(239989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[1, 194, 199, 3, 35, 46, 13],⟨areaIndex (1,7,9),true,(243947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[2, 195, 200, 4, 212, 41, 8],⟨areaIndex (2,7,9),true,(75541/500000)⟩⟩, .regular ⟨.polynomial 34,[225, 26],⟨areaIndex (0,4,9),true,(70179/100000)⟩⟩,
   .regular ⟨.polynomial 0,[29, 202],⟨areaIndex (1,3,4),true,(707573/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 28],⟨areaIndex (1,4,9),true,(716513/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(716513/1000000)⟩, ⟨areaIndex (1,3,4),true,(707573/1000000)⟩, ⟨areaIndex (0,4,9),true,(70179/100000)⟩,
   ⟨areaIndex (2,7,9),true,(75541/500000)⟩, ⟨areaIndex (1,7,9),true,(243947/1000000)⟩, ⟨areaIndex (0,7,9),true,(239989/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(101779/200000)⟩, ⟨areaIndex (0,5,8),true,(16123/100000)⟩, ⟨areaIndex (3,4,7),true,(20937/200000)⟩,
   ⟨areaIndex (2,3,7),false,(445047/1000000)⟩, ⟨areaIndex (0,3,7),false,(416563/1000000)⟩, ⟨areaIndex (4,8,9),false,(529837/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[30, 204],⟨areaIndex (2,3,5),true,(735759/1000000)⟩⟩, .regular ⟨.polynomial 55,[190, 36, 8],⟨areaIndex (3,5,8),false,(538879/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[190, 7, 200],⟨areaIndex (0,4,7),false,(136787/250000)⟩⟩, .regular ⟨.polynomial 51,[10, 231, 40],⟨areaIndex (0,5,7),true,(88273/250000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 226, 217],⟨areaIndex (1,2,4),true,(165811/500000)⟩⟩, .regular ⟨.polynomial 41,[219, 8, 203],⟨areaIndex (2,4,9),true,(168541/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 210, 205],⟨areaIndex (3,4,8),true,(58137/200000)⟩⟩, .regular ⟨.polynomial 5,[252, 7, 250, 233, 192],⟨areaIndex (0,1,9),true,(4957/50000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 48, 234, 9, 187],⟨areaIndex (1,2,3),true,(22749/200000)⟩⟩, .regular ⟨.polynomial 7,[249, 216, 245, 225, 29],⟨areaIndex (0,3,9),true,(61507/500000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 217, 11, 226, 30],⟨areaIndex (1,3,9),true,(107071/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 215, 24, 217, 9],⟨areaIndex (2,3,7),true,(4323/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(4323/25000)⟩, ⟨areaIndex (1,3,9),true,(107071/1000000)⟩, ⟨areaIndex (0,3,9),true,(61507/500000)⟩,
   ⟨areaIndex (1,2,3),true,(22749/200000)⟩, ⟨areaIndex (0,1,9),true,(4957/50000)⟩, ⟨areaIndex (3,4,8),true,(58137/200000)⟩,
   ⟨areaIndex (2,4,9),true,(168541/500000)⟩, ⟨areaIndex (1,2,4),true,(165811/500000)⟩, ⟨areaIndex (0,5,7),true,(88273/250000)⟩,
   ⟨areaIndex (0,4,7),false,(136787/250000)⟩, ⟨areaIndex (3,5,8),false,(538879/1000000)⟩, ⟨areaIndex (2,3,5),true,(735759/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 9,[255, 5, 248, 234, 194],⟨areaIndex (0,4,8),true,(55109/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 211, 38, 220, 192],⟨areaIndex (3,4,7),true,(1047/10000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 218, 242, 220, 24],⟨areaIndex (5,7,8),true,(12449/125000)⟩⟩, .regular ⟨.polynomial 47,[243, 15, 44, 258, 20, 237, 29],⟨areaIndex (0,8,9),true,(91779/500000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 227, 220, 115, 244, 15, 32],⟨areaIndex (0,3,8),true,(182933/1000000)⟩⟩, .regular ⟨.polynomial 54,[41, 221, 228, 3, 230, 223, 26],⟨areaIndex (4,5,8),true,(50603/500000)⟩⟩,
   .regular ⟨.polynomial 18,[222, 20, 246, 225, 1, 216, 29],⟨areaIndex (0,3,7),true,(34323/200000)⟩⟩, .regular ⟨.polynomial 19,[223, 19, 50, 226, 34, 217, 30],⟨areaIndex (1,3,7),true,(37779/200000)⟩⟩,
   .regular ⟨.polynomial 20,[264, 219, 21, 248, 263, 224, 210],⟨areaIndex (1,7,8),true,(107739/1000000)⟩⟩, .regular ⟨.polynomial 21,[261, 6, 20, 249, 120, 225, 210],⟨areaIndex (2,7,8),true,(34073/250000)⟩⟩,
   .regular ⟨.polynomial 22,[229, 250, 24, 226, 12, 221, 212],⟨areaIndex (7,8,9),true,(25503/250000)⟩⟩, .regular ⟨.polynomial 24,[212, 4, 229],⟨areaIndex (0,5,7),false,(307761/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(307761/500000)⟩, ⟨areaIndex (7,8,9),true,(25503/250000)⟩, ⟨areaIndex (2,7,8),true,(34073/250000)⟩,
   ⟨areaIndex (1,7,8),true,(107739/1000000)⟩, ⟨areaIndex (1,3,7),true,(37779/200000)⟩, ⟨areaIndex (0,3,7),true,(34323/200000)⟩,
   ⟨areaIndex (4,5,8),true,(50603/500000)⟩, ⟨areaIndex (0,3,8),true,(182933/1000000)⟩, ⟨areaIndex (0,8,9),true,(91779/500000)⟩,
   ⟨areaIndex (5,7,8),true,(12449/125000)⟩, ⟨areaIndex (3,4,7),true,(1047/10000)⟩, ⟨areaIndex (0,4,8),true,(55109/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[11, 252, 223],⟨areaIndex (0,4,7),true,(148109/500000)⟩⟩, .regular ⟨.polynomial 26,[32, 253, 10],⟨areaIndex (0,5,7),true,(176911/500000)⟩⟩,
   .regular ⟨.polynomial 48,[248, 5, 225],⟨areaIndex (1,4,7),true,(293739/1000000)⟩⟩, .regular ⟨.polynomial 49,[240, 238, 9],⟨areaIndex (2,4,5),true,(143603/500000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 232, 227],⟨areaIndex (3,4,8),true,(2907/10000)⟩⟩, .regular ⟨.polynomial 50,[235, 233, 14],⟨areaIndex (3,5,8),true,(35699/125000)⟩⟩,
   .regular ⟨.polynomial 32,[29],⟨areaIndex (3,4,5),false,(264241/1000000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(356397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[222, 3, 19, 15, 277, 23, 27],⟨areaIndex (1,2,8),true,(73951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[223, 4, 20, 16, 25, 22, 33],⟨areaIndex (1,8,9),true,(235161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[223, 240, 8, 15, 133, 169],⟨areaIndex (2,5,7),false,(302003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[32, 234, 263, 22, 279, 36, 15],⟨areaIndex (1,3,8),true,(50667/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(50667/200000)⟩, ⟨areaIndex (2,5,7),false,(302003/500000)⟩, ⟨areaIndex (1,8,9),true,(235161/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(73951/500000)⟩, ⟨areaIndex (2,3,4),false,(356397/500000)⟩, ⟨areaIndex (3,4,5),false,(264241/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(35699/125000)⟩, ⟨areaIndex (3,4,8),true,(2907/10000)⟩, ⟨areaIndex (2,4,5),true,(143603/500000)⟩,
   ⟨areaIndex (1,4,7),true,(293739/1000000)⟩, ⟨areaIndex (0,5,7),true,(176911/500000)⟩, ⟨areaIndex (0,4,7),true,(148109/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[224, 234, 41, 11, 279, 215],⟨areaIndex (1,4,7),false,(541219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 22, 265, 44, 277, 36, 25],⟨areaIndex (2,3,8),true,(270369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[220, 9, 260, 2, 281, 274],⟨areaIndex (0,4,8),true,(5511/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[221, 10, 261, 3, 265, 255, 33],⟨areaIndex (2,8,9),true,(40871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[222, 11, 262, 4, 219, 247],⟨areaIndex (4,8,9),false,(528419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,2, true⟩,[220, 239, 45, 14, 286, 234, 232],⟨areaIndex (0,2,7),false,(693477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[221, 240, 46, 15, 286, 232, 32],⟨areaIndex (0,3,7),false,(208227/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,2, true⟩,[222, 241, 47, 16, 228, 226],⟨areaIndex (1,2,7),false,(314251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[223, 242, 48, 17, 45, 251],⟨areaIndex (3,4,7),true,(52351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[180, 15, 256, 7, 144, 280],⟨areaIndex (0,5,8),true,(161461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[181, 16, 257, 8, 181],⟨areaIndex (2,3,8),false,(66051/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[182, 17, 258, 9, 15, 16],⟨areaIndex (3,4,8),false,(252999/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(252999/500000)⟩, ⟨areaIndex (2,3,8),false,(66051/125000)⟩, ⟨areaIndex (0,5,8),true,(161461/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(52351/500000)⟩, ⟨areaIndex (1,2,7),false,(314251/500000)⟩, ⟨areaIndex (0,3,7),false,(208227/500000)⟩,
   ⟨areaIndex (0,2,7),false,(693477/1000000)⟩, ⟨areaIndex (4,8,9),false,(528419/1000000)⟩, ⟨areaIndex (2,8,9),true,(40871/250000)⟩,
   ⟨areaIndex (0,4,8),true,(5511/50000)⟩, ⟨areaIndex (2,3,8),true,(270369/1000000)⟩, ⟨areaIndex (1,4,7),false,(541219/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 247, 252, 3, 38, 50, 32],⟨areaIndex (0,7,9),true,(120959/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[1, 248, 253, 4, 38, 49, 15],⟨areaIndex (1,7,9),true,(61397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[2, 249, 254, 5, 266, 44, 10],⟨areaIndex (2,7,9),true,(30489/200000)⟩⟩, .regular ⟨.polynomial 34,[279, 28],⟨areaIndex (0,4,9),true,(350931/500000)⟩⟩,
   .regular ⟨.polynomial 0,[31, 256],⟨areaIndex (1,3,4),true,(707589/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 30],⟨areaIndex (1,4,9),true,(716601/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 258],⟨areaIndex (2,3,5),true,(368071/500000)⟩⟩, .regular ⟨.polynomial 55,[244, 38, 9],⟨areaIndex (3,5,8),false,(535743/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 284, 255],⟨areaIndex (0,4,7),true,(14811/50000)⟩⟩, .regular ⟨.polynomial 38,[245, 8, 255],⟨areaIndex (0,4,7),false,(545219/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 286, 43],⟨areaIndex (0,5,7),true,(354053/1000000)⟩⟩, .regular ⟨.polynomial 39,[26, 281, 272],⟨areaIndex (1,2,4),true,(166951/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(166951/500000)⟩, ⟨areaIndex (0,5,7),true,(354053/1000000)⟩, ⟨areaIndex (0,4,7),false,(545219/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(14811/50000)⟩, ⟨areaIndex (3,5,8),false,(535743/1000000)⟩, ⟨areaIndex (2,3,5),true,(368071/500000)⟩,
   ⟨areaIndex (1,4,9),true,(716601/1000000)⟩, ⟨areaIndex (1,3,4),true,(707589/1000000)⟩, ⟨areaIndex (0,4,9),true,(350931/500000)⟩,
   ⟨areaIndex (2,7,9),true,(30489/200000)⟩, ⟨areaIndex (1,7,9),true,(61397/250000)⟩, ⟨areaIndex (0,7,9),true,(120959/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 41,[274, 9, 258],⟨areaIndex (2,4,9),true,(67689/200000)⟩⟩, .regular ⟨.polynomial 42,[16, 265, 260],⟨areaIndex (3,4,8),true,(145351/500000)⟩⟩,
   .regular ⟨.polynomial 5,[307, 8, 305, 288, 247],⟨areaIndex (0,1,9),true,(99151/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 52, 289, 10, 242],⟨areaIndex (1,2,3),true,(57093/500000)⟩⟩,
   .regular ⟨.polynomial 7,[304, 271, 300, 280, 32],⟨areaIndex (0,3,9),true,(24623/200000)⟩⟩, .regular ⟨.polynomial 44,[1, 272, 12, 281, 33],⟨areaIndex (1,3,9),true,(107219/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 270, 28, 272, 10],⟨areaIndex (2,3,7),true,(546/3125)⟩⟩, .regular ⟨.polynomial 52,[14, 265, 40, 274, 246],⟨areaIndex (3,4,7),true,(104703/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 272, 296, 274, 25],⟨areaIndex (5,7,8),true,(99833/1000000)⟩⟩, .regular ⟨.polynomial 46,[282, 39, 280, 7, 22],⟨areaIndex (4,5,8),true,(101427/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[298, 16, 47, 313, 21, 292, 33],⟨areaIndex (0,8,9),true,(185553/1000000)⟩⟩, .regular ⟨.polynomial 15,[52, 282, 275, 170, 299, 16, 36],⟨areaIndex (0,3,8),true,(7357/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(7357/40000)⟩, ⟨areaIndex (0,8,9),true,(185553/1000000)⟩, ⟨areaIndex (4,5,8),true,(101427/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(99833/1000000)⟩, ⟨areaIndex (3,4,7),true,(104703/1000000)⟩, ⟨areaIndex (2,3,7),true,(546/3125)⟩,
   ⟨areaIndex (1,3,9),true,(107219/1000000)⟩, ⟨areaIndex (0,3,9),true,(24623/200000)⟩, ⟨areaIndex (1,2,3),true,(57093/500000)⟩,
   ⟨areaIndex (0,1,9),true,(99151/1000000)⟩, ⟨areaIndex (3,4,8),true,(145351/500000)⟩, ⟨areaIndex (2,4,9),true,(67689/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 18,[276, 20, 300, 279, 0, 270, 31],⟨areaIndex (0,3,7),true,(172263/1000000)⟩⟩, .regular ⟨.polynomial 19,[277, 19, 52, 280, 37, 271, 32],⟨areaIndex (1,3,7),true,(189667/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[318, 273, 21, 302, 317, 278, 264],⟨areaIndex (1,7,8),true,(107741/1000000)⟩⟩, .regular ⟨.polynomial 21,[315, 6, 20, 303, 174, 279, 264],⟨areaIndex (2,7,8),true,(136401/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[283, 304, 24, 280, 11, 275, 266],⟨areaIndex (7,8,9),true,(102031/1000000)⟩⟩, .regular ⟨.polynomial 24,[266, 4, 283],⟨areaIndex (0,5,7),false,(307437/500000)⟩⟩,
   .regular ⟨.polynomial 26,[32, 306, 9],⟨areaIndex (0,5,7),true,(177147/500000)⟩⟩, .regular ⟨.polynomial 48,[301, 4, 278],⟨areaIndex (1,4,7),true,(293741/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[0, 259, 278],⟨areaIndex (1,7,9),false,(251329/500000)⟩⟩, .regular ⟨.polynomial 49,[294, 292, 11],⟨areaIndex (2,4,5),true,(287427/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 286, 281],⟨areaIndex (3,4,8),true,(290703/1000000)⟩⟩, .regular ⟨.polynomial 50,[289, 287, 14],⟨areaIndex (3,5,8),true,(285833/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(285833/1000000)⟩, ⟨areaIndex (3,4,8),true,(290703/1000000)⟩, ⟨areaIndex (2,4,5),true,(287427/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(251329/500000)⟩, ⟨areaIndex (1,4,7),true,(293741/1000000)⟩, ⟨areaIndex (0,5,7),true,(177147/500000)⟩,
   ⟨areaIndex (0,5,7),false,(307437/500000)⟩, ⟨areaIndex (7,8,9),true,(102031/1000000)⟩, ⟨areaIndex (2,7,8),true,(136401/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(107741/1000000)⟩, ⟨areaIndex (1,3,7),true,(189667/1000000)⟩, ⟨areaIndex (0,3,7),true,(172263/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[29],⟨areaIndex (3,4,5),false,(131929/500000)⟩⟩, .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(712573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[276, 3, 47, 14, 331, 22, 26],⟨areaIndex (1,2,8),true,(29749/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[277, 4, 48, 15, 24, 21, 33],⟨areaIndex (1,8,9),true,(235939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[277, 294, 9, 15, 187, 223],⟨areaIndex (2,5,7),false,(301669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[31, 288, 317, 50, 333, 36, 15],⟨areaIndex (1,3,8),true,(7933/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[278, 288, 41, 33, 333, 269],⟨areaIndex (1,4,7),false,(53927/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 22, 319, 45, 331, 36, 24],⟨areaIndex (2,3,8),true,(54359/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[274, 9, 314, 2, 318, 308, 31],⟨areaIndex (2,8,9),true,(164023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[275, 10, 315, 3, 272, 300],⟨areaIndex (4,8,9),false,(527891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[273, 292, 44, 14, 338, 284, 29],⟨areaIndex (0,3,7),false,(208209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[274, 293, 45, 15, 42, 302],⟨areaIndex (3,4,7),true,(1636/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(1636/15625)⟩, ⟨areaIndex (0,3,7),false,(208209/500000)⟩, ⟨areaIndex (4,8,9),false,(527891/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(164023/1000000)⟩, ⟨areaIndex (2,3,8),true,(54359/200000)⟩, ⟨areaIndex (1,4,7),false,(53927/100000)⟩,
   ⟨areaIndex (1,3,8),true,(7933/31250)⟩, ⟨areaIndex (2,5,7),false,(301669/500000)⟩, ⟨areaIndex (1,8,9),true,(235939/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(29749/200000)⟩, ⟨areaIndex (2,3,4),false,(712573/1000000)⟩, ⟨areaIndex (3,4,5),false,(131929/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[231, 12, 307, 4, 195, 331],⟨areaIndex (0,5,8),true,(161537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[232, 13, 308, 5, 232],⟨areaIndex (2,3,8),false,(528167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[233, 14, 309, 6, 12, 13],⟨areaIndex (3,4,8),false,(252523/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 298, 303, 3, 34, 47, 28],⟨areaIndex (0,7,9),true,(24263/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[1, 299, 304, 4, 34, 46, 12],⟨areaIndex (1,7,9),true,(246117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[2, 300, 305, 5, 317, 40, 8],⟨areaIndex (2,7,9),true,(3823/25000)⟩⟩,
   .regular ⟨.polynomial 34,[330, 25],⟨areaIndex (0,4,9),true,(701881/1000000)⟩⟩, .regular ⟨.polynomial 0,[28, 307],⟨areaIndex (1,3,4),true,(707591/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[29, 308],⟨areaIndex (1,3,5),true,(707591/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 28],⟨areaIndex (1,4,9),true,(358311/500000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 310],⟨areaIndex (2,3,5),true,(736251/1000000)⟩⟩, .regular ⟨.polynomial 55,[296, 35, 10],⟨areaIndex (3,5,8),false,(21387/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(21387/40000)⟩, ⟨areaIndex (2,3,5),true,(736251/1000000)⟩, ⟨areaIndex (1,4,9),true,(358311/500000)⟩,
   ⟨areaIndex (1,3,5),true,(707591/1000000)⟩, ⟨areaIndex (1,3,4),true,(707591/1000000)⟩, ⟨areaIndex (0,4,9),true,(701881/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(3823/25000)⟩, ⟨areaIndex (1,7,9),true,(246117/1000000)⟩, ⟨areaIndex (0,7,9),true,(24263/100000)⟩,
   ⟨areaIndex (3,4,8),false,(252523/500000)⟩, ⟨areaIndex (2,3,8),false,(528167/1000000)⟩, ⟨areaIndex (0,5,8),true,(161537/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 38,[296, 8, 306],⟨areaIndex (0,4,7),false,(544507/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 337, 40],⟨areaIndex (0,5,7),true,(35437/100000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 332, 323],⟨areaIndex (1,2,4),true,(66949/200000)⟩⟩, .regular ⟨.polynomial 41,[325, 9, 309],⟨areaIndex (2,4,9),true,(8473/25000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 316, 311],⟨areaIndex (3,4,8),true,(18169/62500)⟩⟩, .regular ⟨.polynomial 5,[358, 7, 356, 339, 298],⟨areaIndex (0,1,9),true,(49577/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 48, 340, 10, 293],⟨areaIndex (1,2,3),true,(114343/1000000)⟩⟩, .regular ⟨.polynomial 7,[355, 322, 351, 331, 29],⟨areaIndex (0,3,9),true,(123153/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 323, 12, 332, 30],⟨areaIndex (1,3,9),true,(107273/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 321, 25, 323, 9],⟨areaIndex (2,3,7),true,(21917/125000)⟩⟩,
   .regular ⟨.polynomial 9,[361, 5, 354, 340, 300],⟨areaIndex (0,4,8),true,(110221/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 323, 347, 325, 24],⟨areaIndex (5,7,8),true,(12489/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(12489/125000)⟩, ⟨areaIndex (0,4,8),true,(110221/1000000)⟩, ⟨areaIndex (2,3,7),true,(21917/125000)⟩,
   ⟨areaIndex (1,3,9),true,(107273/1000000)⟩, ⟨areaIndex (0,3,9),true,(123153/1000000)⟩, ⟨areaIndex (1,2,3),true,(114343/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(49577/500000)⟩, ⟨areaIndex (3,4,8),true,(18169/62500)⟩, ⟨areaIndex (2,4,9),true,(8473/25000)⟩,
   ⟨areaIndex (1,2,4),true,(66949/200000)⟩, ⟨areaIndex (0,5,7),true,(35437/100000)⟩, ⟨areaIndex (0,4,7),false,(544507/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 46,[333, 36, 331, 7, 22],⟨areaIndex (4,5,8),true,(101517/1000000)⟩⟩, .regular ⟨.polynomial 47,[349, 15, 44, 364, 21, 343, 30],⟨areaIndex (0,8,9),true,(93177/500000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 333, 326, 221, 350, 15, 33],⟨areaIndex (0,3,8),true,(92123/500000)⟩⟩, .regular ⟨.polynomial 18,[327, 20, 351, 330, 0, 321, 29],⟨areaIndex (0,3,7),true,(34499/200000)⟩⟩,
   .regular ⟨.polynomial 19,[328, 18, 49, 331, 34, 322, 30],⟨areaIndex (1,3,7),true,(2968/15625)⟩⟩, .regular ⟨.polynomial 21,[365, 5, 18, 353, 224, 329, 314],⟨areaIndex (2,7,8),true,(27287/200000)⟩⟩,
   .regular ⟨.polynomial 22,[333, 354, 23, 330, 10, 325, 316],⟨areaIndex (7,8,9),true,(51019/500000)⟩⟩, .regular ⟨.polynomial 24,[316, 3, 333],⟨areaIndex (0,5,7),false,(307321/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 356, 327],⟨areaIndex (0,4,7),true,(296221/1000000)⟩⟩, .regular ⟨.polynomial 26,[32, 357, 9],⟨areaIndex (0,5,7),true,(354449/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[343, 341, 9],⟨areaIndex (2,4,5),true,(287517/1000000)⟩⟩, .regular ⟨.polynomial 50,[337, 335, 11],⟨areaIndex (3,5,8),true,(35739/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(35739/125000)⟩, ⟨areaIndex (2,4,5),true,(287517/1000000)⟩, ⟨areaIndex (0,5,7),true,(354449/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(296221/1000000)⟩, ⟨areaIndex (0,5,7),false,(307321/500000)⟩, ⟨areaIndex (7,8,9),true,(51019/500000)⟩,
   ⟨areaIndex (2,7,8),true,(27287/200000)⟩, ⟨areaIndex (1,3,7),true,(2968/15625)⟩, ⟨areaIndex (0,3,7),true,(34499/200000)⟩,
   ⟨areaIndex (0,3,8),true,(92123/500000)⟩, ⟨areaIndex (0,8,9),true,(93177/500000)⟩, ⟨areaIndex (4,5,8),true,(101517/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 59,[28],⟨areaIndex (0,1,4),false,(292409/1000000)⟩⟩, .regular ⟨.polynomial 32,[26],⟨areaIndex (3,4,5),false,(263749/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(712483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[325, 22, 16, 12, 380, 20, 24],⟨areaIndex (1,2,8),true,(149043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[326, 23, 17, 13, 22, 19, 30],⟨areaIndex (1,8,9),true,(23619/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[326, 343, 7, 13, 236, 272],⟨areaIndex (2,5,7),false,(603099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[29, 337, 366, 19, 382, 34, 13],⟨areaIndex (1,3,8),true,(7939/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[327, 337, 39, 10, 382, 318],⟨areaIndex (1,4,7),false,(10771/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 20, 368, 43, 380, 33, 22],⟨areaIndex (2,3,8),true,(6807/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[323, 28, 363, 2, 367, 357, 29],⟨areaIndex (2,8,9),true,(32843/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[324, 29, 364, 3, 321, 349],⟨areaIndex (4,8,9),false,(527697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[322, 341, 42, 63, 387, 333, 27],⟨areaIndex (0,3,7),false,(208203/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(208203/500000)⟩, ⟨areaIndex (4,8,9),false,(527697/1000000)⟩, ⟨areaIndex (2,8,9),true,(32843/200000)⟩,
   ⟨areaIndex (2,3,8),true,(6807/25000)⟩, ⟨areaIndex (1,4,7),false,(10771/20000)⟩, ⟨areaIndex (1,3,8),true,(7939/31250)⟩,
   ⟨areaIndex (2,5,7),false,(603099/1000000)⟩, ⟨areaIndex (1,8,9),true,(23619/100000)⟩, ⟨areaIndex (1,2,8),true,(149043/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(712483/1000000)⟩, ⟨areaIndex (3,4,5),false,(263749/1000000)⟩, ⟨areaIndex (0,1,4),false,(292409/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[279, 12, 355, 3, 243, 379],⟨areaIndex (0,5,8),true,(80781/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[280, 13, 356, 4, 280],⟨areaIndex (2,3,8),false,(66011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[281, 14, 357, 5, 11, 12],⟨areaIndex (3,4,8),false,(504719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 346, 351, 51, 31, 44, 25],⟨areaIndex (0,7,9),true,(242901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[1, 347, 352, 52, 31, 42, 11],⟨areaIndex (1,7,9),true,(30787/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[2, 348, 353, 53, 365, 37, 7],⟨areaIndex (2,7,9),true,(153087/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[378, 23],⟨areaIndex (0,4,9),true,(10967/15625)⟩⟩, .regular ⟨.polynomial 35,[76, 24],⟨areaIndex (1,4,9),true,(716629/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 356],⟨areaIndex (2,3,5),true,(147257/200000)⟩⟩, .regular ⟨.polynomial 55,[342, 30, 8],⟨areaIndex (3,5,8),false,(534329/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[342, 6, 352],⟨areaIndex (0,4,7),false,(136059/250000)⟩⟩, .regular ⟨.polynomial 51,[10, 383, 35],⟨areaIndex (0,5,7),true,(177237/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(177237/500000)⟩, ⟨areaIndex (0,4,7),false,(136059/250000)⟩, ⟨areaIndex (3,5,8),false,(534329/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(147257/200000)⟩, ⟨areaIndex (1,4,9),true,(716629/1000000)⟩, ⟨areaIndex (0,4,9),true,(10967/15625)⟩,
   ⟨areaIndex (2,7,9),true,(153087/1000000)⟩, ⟨areaIndex (1,7,9),true,(30787/125000)⟩, ⟨areaIndex (0,7,9),true,(242901/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(504719/1000000)⟩, ⟨areaIndex (2,3,8),false,(66011/125000)⟩, ⟨areaIndex (0,5,8),true,(80781/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 39,[20, 378, 369],⟨areaIndex (1,2,4),true,(335043/1000000)⟩⟩, .regular ⟨.polynomial 41,[371, 7, 355],⟨areaIndex (2,4,9),true,(339087/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 41, 384, 54, 337],⟨areaIndex (1,2,3),true,(114399/1000000)⟩⟩, .regular ⟨.polynomial 7,[399, 366, 395, 375, 24],⟨areaIndex (0,3,9),true,(123169/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 367, 56, 376, 25],⟨areaIndex (1,3,9),true,(107293/1000000)⟩⟩, .regular ⟨.polynomial 56,[8, 365, 20, 367, 7],⟨areaIndex (2,3,7),true,(8777/50000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 366, 390, 368, 18],⟨areaIndex (5,7,8),true,(49969/500000)⟩⟩, .regular ⟨.polynomial 46,[376, 31, 374, 50, 17],⟨areaIndex (4,5,8),true,(50773/500000)⟩⟩,
   .regular ⟨.polynomial 47,[392, 12, 37, 407, 16, 386, 24],⟨areaIndex (0,8,9),true,(46663/250000)⟩⟩, .regular ⟨.polynomial 15,[41, 376, 369, 264, 393, 12, 27],⟨areaIndex (0,3,8),true,(4609/25000)⟩⟩,
   .regular ⟨.polynomial 18,[370, 15, 394, 373, 0, 364, 23],⟨areaIndex (0,3,7),true,(8629/50000)⟩⟩, .regular ⟨.polynomial 19,[371, 15, 92, 374, 28, 365, 24],⟨areaIndex (1,3,7),true,(190057/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(190057/1000000)⟩, ⟨areaIndex (0,3,7),true,(8629/50000)⟩, ⟨areaIndex (0,3,8),true,(4609/25000)⟩,
   ⟨areaIndex (0,8,9),true,(46663/250000)⟩, ⟨areaIndex (4,5,8),true,(50773/500000)⟩, ⟨areaIndex (5,7,8),true,(49969/500000)⟩,
   ⟨areaIndex (2,3,7),true,(8777/50000)⟩, ⟨areaIndex (1,3,9),true,(107293/1000000)⟩, ⟨areaIndex (0,3,9),true,(123169/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(114399/1000000)⟩, ⟨areaIndex (2,4,9),true,(339087/1000000)⟩, ⟨areaIndex (1,2,4),true,(335043/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 21,[408, 5, 15, 396, 267, 372, 357],⟨areaIndex (2,7,8),true,(68223/500000)⟩⟩, .regular ⟨.polynomial 22,[376, 397, 18, 373, 9, 368, 359],⟨areaIndex (7,8,9),true,(2551/25000)⟩⟩,
   .regular ⟨.polynomial 24,[359, 3, 376],⟨areaIndex (0,5,7),false,(614557/1000000)⟩⟩, .regular ⟨.polynomial 26,[26, 399, 8],⟨areaIndex (0,5,7),true,(709/2000)⟩⟩,
   .regular ⟨.polynomial 49,[385, 383, 8],⟨areaIndex (2,4,5),true,(143773/500000)⟩⟩, .regular ⟨.polynomial 50,[379, 377, 10],⟨areaIndex (3,5,8),true,(142969/500000)⟩⟩,
   .regular ⟨.polynomial 29,[373, 372, 4],⟨areaIndex (4,8,9),true,(7201/25000)⟩⟩, .regular ⟨.polynomial 32,[22],⟨areaIndex (3,4,5),false,(52743/200000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(356227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[367, 64, 58, 11, 422, 18, 20],⟨areaIndex (1,2,8),true,(149149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[368, 65, 59, 12, 64, 17, 26],⟨areaIndex (1,8,9),true,(118139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[368, 385, 7, 12, 278, 314],⟨areaIndex (2,5,7),false,(603011/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(603011/1000000)⟩, ⟨areaIndex (1,8,9),true,(118139/500000)⟩, ⟨areaIndex (1,2,8),true,(149149/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(356227/500000)⟩, ⟨areaIndex (3,4,5),false,(52743/200000)⟩, ⟨areaIndex (4,8,9),true,(7201/25000)⟩,
   ⟨areaIndex (3,5,8),true,(142969/500000)⟩, ⟨areaIndex (2,4,5),true,(143773/500000)⟩, ⟨areaIndex (0,5,7),true,(709/2000)⟩,
   ⟨areaIndex (0,5,7),false,(614557/1000000)⟩, ⟨areaIndex (7,8,9),true,(2551/25000)⟩, ⟨areaIndex (2,7,8),true,(68223/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[25, 379, 408, 61, 424, 76, 12],⟨areaIndex (1,3,8),true,(254121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[369, 379, 33, 52, 424, 360],⟨areaIndex (1,4,7),false,(134569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[11, 19, 410, 37, 422, 29, 20],⟨areaIndex (2,3,8),true,(136221/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[365, 70, 405, 2, 409, 399, 25],⟨areaIndex (2,8,9),true,(41071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[366, 71, 406, 3, 363, 391],⟨areaIndex (4,8,9),false,(527623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[364, 383, 36, 105, 429, 375, 25],⟨areaIndex (0,3,7),false,(1041/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,2, true⟩,[365, 11, 7, 408, 371, 369],⟨areaIndex (1,2,8),false,(50363/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[322, 13, 398, 4, 286, 422],⟨areaIndex (0,5,8),true,(16157/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[323, 14, 399, 5, 323],⟨areaIndex (2,3,8),false,(264031/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[324, 15, 400, 6, 12, 13],⟨areaIndex (3,4,8),false,(126153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 389, 394, 94, 30, 39, 25],⟨areaIndex (0,7,9),true,(242999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[1, 390, 395, 95, 30, 39, 12],⟨areaIndex (1,7,9),true,(246357/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(246357/1000000)⟩, ⟨areaIndex (0,7,9),true,(242999/1000000)⟩, ⟨areaIndex (3,4,8),false,(126153/250000)⟩,
   ⟨areaIndex (2,3,8),false,(264031/500000)⟩, ⟨areaIndex (0,5,8),true,(16157/100000)⟩, ⟨areaIndex (1,2,8),false,(50363/100000)⟩,
   ⟨areaIndex (0,3,7),false,(1041/2500)⟩, ⟨areaIndex (4,8,9),false,(527623/1000000)⟩, ⟨areaIndex (2,8,9),true,(41071/250000)⟩,
   ⟨areaIndex (2,3,8),true,(136221/500000)⟩, ⟨areaIndex (1,4,7),false,(134569/250000)⟩, ⟨areaIndex (1,3,8),true,(254121/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[2, 391, 396, 96, 408, 34, 8],⟨areaIndex (2,7,9),true,(19143/125000)⟩⟩, .regular ⟨.polynomial 34,[421, 23],⟨areaIndex (0,4,9),true,(70189/100000)⟩⟩,
   .regular ⟨.polynomial 35,[119, 24],⟨areaIndex (1,4,9),true,(716631/1000000)⟩⟩, .regular ⟨.polynomial 36,[26, 399],⟨areaIndex (2,3,5),true,(92037/125000)⟩⟩,
   .regular ⟨.polynomial 55,[385, 30, 8],⟨areaIndex (3,5,8),false,(534207/1000000)⟩⟩, .regular ⟨.polynomial 38,[385, 6, 395],⟨areaIndex (0,4,7),false,(272069/500000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 426, 35],⟨areaIndex (0,5,7),true,(88627/250000)⟩⟩, .regular ⟨.polynomial 39,[21, 421, 412],⟨areaIndex (1,2,4),true,(335149/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[414, 7, 398],⟨areaIndex (2,4,9),true,(42393/125000)⟩⟩, .regular ⟨.polynomial 5,[446, 6, 444, 427, 386],⟨areaIndex (0,1,9),true,(19831/200000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 41, 428, 98, 381],⟨areaIndex (1,2,3),true,(5721/50000)⟩⟩, .regular ⟨.polynomial 7,[443, 410, 439, 419, 26],⟨areaIndex (0,3,9),true,(61587/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(61587/500000)⟩, ⟨areaIndex (1,2,3),true,(5721/50000)⟩, ⟨areaIndex (0,1,9),true,(19831/200000)⟩,
   ⟨areaIndex (2,4,9),true,(42393/125000)⟩, ⟨areaIndex (1,2,4),true,(335149/1000000)⟩, ⟨areaIndex (0,5,7),true,(88627/250000)⟩,
   ⟨areaIndex (0,4,7),false,(272069/500000)⟩, ⟨areaIndex (3,5,8),false,(534207/1000000)⟩, ⟨areaIndex (2,3,5),true,(92037/125000)⟩,
   ⟨areaIndex (1,4,9),true,(716631/1000000)⟩, ⟨areaIndex (0,4,9),true,(70189/100000)⟩, ⟨areaIndex (2,7,9),true,(19143/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[1, 411, 100, 420, 27],⟨areaIndex (1,3,9),true,(1073/10000)⟩⟩, .regular ⟨.polynomial 56,[9, 409, 22, 411, 8],⟨areaIndex (2,3,7),true,(175611/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 410, 434, 412, 20],⟨areaIndex (5,7,8),true,(99947/1000000)⟩⟩, .regular ⟨.polynomial 46,[420, 33, 418, 94, 18],⟨areaIndex (4,5,8),true,(20311/200000)⟩⟩,
   .regular ⟨.polynomial 47,[436, 13, 38, 451, 17, 430, 26],⟨areaIndex (0,8,9),true,(37353/200000)⟩⟩, .regular ⟨.polynomial 15,[42, 420, 413, 308, 437, 13, 29],⟨areaIndex (0,3,8),true,(184401/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[414, 16, 438, 417, 0, 408, 25],⟨areaIndex (0,3,7),true,(43153/250000)⟩⟩, .regular ⟨.polynomial 19,[415, 16, 136, 418, 30, 409, 26],⟨areaIndex (1,3,7),true,(190097/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[452, 5, 16, 440, 311, 416, 401],⟨areaIndex (2,7,8),true,(136449/1000000)⟩⟩, .regular ⟨.polynomial 22,[420, 441, 19, 417, 9, 412, 403],⟨areaIndex (7,8,9),true,(102041/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[403, 3, 420],⟨areaIndex (0,5,7),false,(24581/40000)⟩⟩, .regular ⟨.polynomial 26,[27, 443, 8],⟨areaIndex (0,5,7),true,(354517/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(354517/1000000)⟩, ⟨areaIndex (0,5,7),false,(24581/40000)⟩, ⟨areaIndex (7,8,9),true,(102041/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(136449/1000000)⟩, ⟨areaIndex (1,3,7),true,(190097/1000000)⟩, ⟨areaIndex (0,3,7),true,(43153/250000)⟩,
   ⟨areaIndex (0,3,8),true,(184401/1000000)⟩, ⟨areaIndex (0,8,9),true,(37353/200000)⟩, ⟨areaIndex (4,5,8),true,(20311/200000)⟩,
   ⟨areaIndex (5,7,8),true,(99947/1000000)⟩, ⟨areaIndex (2,3,7),true,(175611/1000000)⟩, ⟨areaIndex (1,3,9),true,(1073/10000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 49,[429, 427, 8],⟨areaIndex (2,4,5),true,(57511/200000)⟩⟩, .regular ⟨.polynomial 50,[423, 421, 10],⟨areaIndex (3,5,8),true,(285947/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[417, 416, 4],⟨areaIndex (4,8,9),true,(288041/1000000)⟩⟩, .regular ⟨.polynomial 32,[23],⟨areaIndex (3,4,5),false,(32963/125000)⟩⟩,
   .regular ⟨.polynomial 33,[3],⟨areaIndex (2,3,4),false,(142489/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[411, 125, 92, 10, 358, 88],⟨areaIndex (0,1,7),false,(52981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[412, 109, 103, 12, 467, 19, 22],⟨areaIndex (1,2,8),true,(149187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[413, 110, 104, 13, 21, 18, 28],⟨areaIndex (1,8,9),true,(23631/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[413, 430, 8, 13, 323, 359],⟨areaIndex (2,5,7),false,(602979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[27, 424, 453, 106, 469, 121, 13],⟨areaIndex (1,3,8),true,(254147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[414, 424, 35, 97, 469, 405],⟨areaIndex (1,4,7),false,(538177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 20, 455, 39, 467, 31, 21],⟨areaIndex (2,3,8),true,(272499/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(272499/1000000)⟩, ⟨areaIndex (1,4,7),false,(538177/1000000)⟩, ⟨areaIndex (1,3,8),true,(254147/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(602979/1000000)⟩, ⟨areaIndex (1,8,9),true,(23631/100000)⟩, ⟨areaIndex (1,2,8),true,(149187/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(52981/200000)⟩, ⟨areaIndex (2,3,4),false,(142489/200000)⟩, ⟨areaIndex (3,4,5),false,(32963/125000)⟩,
   ⟨areaIndex (4,8,9),true,(288041/1000000)⟩, ⟨areaIndex (3,5,8),true,(285947/1000000)⟩, ⟨areaIndex (2,4,5),true,(57511/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[410, 115, 450, 2, 454, 444, 27],⟨areaIndex (2,8,9),true,(164307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[411, 116, 451, 3, 408, 436],⟨areaIndex (4,8,9),false,(131899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[409, 428, 38, 150, 474, 420, 26],⟨areaIndex (0,3,7),false,(416399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[410, 429, 39, 151, 29, 419],⟨areaIndex (0,7,9),false,(97411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[411, 13, 8, 454, 477, 425, 423],⟨areaIndex (0,2,8),false,(261637/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[412, 14, 9, 455, 477, 423, 29],⟨areaIndex (0,3,8),false,(416413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[413, 15, 10, 456, 32, 422],⟨areaIndex (0,8,9),false,(58869/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[414, 16, 11, 457, 417, 30],⟨areaIndex (1,3,8),false,(490209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[415, 17, 12, 458, 415],⟨areaIndex (1,8,9),false,(254179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[372, 19, 448, 9, 336, 472],⟨areaIndex (0,5,8),true,(161573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[373, 20, 449, 10, 373],⟨areaIndex (2,3,8),false,(528053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[374, 21, 450, 11, 18, 19],⟨areaIndex (3,4,8),false,(20183/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(20183/40000)⟩, ⟨areaIndex (2,3,8),false,(528053/1000000)⟩, ⟨areaIndex (0,5,8),true,(161573/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(254179/500000)⟩, ⟨areaIndex (1,3,8),false,(490209/1000000)⟩, ⟨areaIndex (0,8,9),false,(58869/125000)⟩,
   ⟨areaIndex (0,3,8),false,(416413/1000000)⟩, ⟨areaIndex (0,2,8),false,(261637/500000)⟩, ⟨areaIndex (0,7,9),false,(97411/200000)⟩,
   ⟨areaIndex (0,3,7),false,(416399/1000000)⟩, ⟨areaIndex (4,8,9),false,(131899/250000)⟩, ⟨areaIndex (2,8,9),true,(164307/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 439, 444, 144, 36, 46, 31],⟨areaIndex (0,7,9),true,(121517/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[1, 440, 445, 145, 36, 46, 17],⟨areaIndex (1,7,9),true,(123189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[2, 441, 446, 146, 458, 41, 13],⟨areaIndex (2,7,9),true,(38291/250000)⟩⟩, .regular ⟨.polynomial 34,[471, 29],⟨areaIndex (0,4,9),true,(701891/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[169, 30],⟨areaIndex (1,4,9),true,(89579/125000)⟩⟩, .regular ⟨.polynomial 36,[32, 449],⟨areaIndex (2,3,5),true,(736299/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[435, 36, 8],⟨areaIndex (3,5,8),false,(534163/1000000)⟩⟩, .regular ⟨.polynomial 38,[435, 6, 445],⟨areaIndex (0,4,7),false,(544103/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 476, 41],⟨areaIndex (0,5,7),true,(8863/25000)⟩⟩, .regular ⟨.polynomial 39,[26, 471, 462],⟨areaIndex (1,2,4),true,(335187/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[464, 7, 448],⟨areaIndex (2,4,9),true,(84791/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 46, 477, 147, 430],⟨areaIndex (1,2,3),true,(114427/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(114427/1000000)⟩, ⟨areaIndex (2,4,9),true,(84791/250000)⟩, ⟨areaIndex (1,2,4),true,(335187/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(8863/25000)⟩, ⟨areaIndex (0,4,7),false,(544103/1000000)⟩, ⟨areaIndex (3,5,8),false,(534163/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(736299/1000000)⟩, ⟨areaIndex (1,4,9),true,(89579/125000)⟩, ⟨areaIndex (0,4,9),true,(701891/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(38291/250000)⟩, ⟨areaIndex (1,7,9),true,(123189/500000)⟩, ⟨areaIndex (0,7,9),true,(121517/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 7,[492, 459, 488, 468, 31],⟨areaIndex (0,3,9),true,(15397/125000)⟩⟩, .regular ⟨.polynomial 44,[1, 460, 149, 469, 32],⟨areaIndex (1,3,9),true,(107303/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 461, 470, 464, 33],⟨areaIndex (3,5,9),true,(108253/1000000)⟩⟩, .regular ⟨.polynomial 56,[9, 459, 27, 461, 8],⟨areaIndex (2,3,7),true,(35127/200000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 460, 484, 462, 25],⟨areaIndex (5,7,8),true,(1999/20000)⟩⟩, .regular ⟨.polynomial 46,[470, 39, 468, 144, 18],⟨areaIndex (4,5,8),true,(101559/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[56, 7, 14, 484, 437],⟨areaIndex (0,2,9),true,(22241/200000)⟩⟩, .regular ⟨.polynomial 47,[487, 14, 45, 502, 18, 481, 32],⟨areaIndex (0,8,9),true,(93403/500000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 471, 464, 359, 488, 14, 35],⟨areaIndex (0,3,8),true,(184417/1000000)⟩⟩, .regular ⟨.polynomial 18,[465, 17, 489, 468, 0, 459, 31],⟨areaIndex (0,3,7),true,(172623/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[466, 17, 187, 469, 36, 460, 32],⟨areaIndex (1,3,7),true,(5941/31250)⟩⟩, .regular ⟨.polynomial 21,[503, 6, 17, 491, 362, 467, 452],⟨areaIndex (2,7,8),true,(136451/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(136451/1000000)⟩, ⟨areaIndex (1,3,7),true,(5941/31250)⟩, ⟨areaIndex (0,3,7),true,(172623/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(184417/1000000)⟩, ⟨areaIndex (0,8,9),true,(93403/500000)⟩, ⟨areaIndex (0,2,9),true,(22241/200000)⟩,
   ⟨areaIndex (4,5,8),true,(101559/1000000)⟩, ⟨areaIndex (5,7,8),true,(1999/20000)⟩, ⟨areaIndex (2,3,7),true,(35127/200000)⟩,
   ⟨areaIndex (3,5,9),true,(108253/1000000)⟩, ⟨areaIndex (1,3,9),true,(107303/1000000)⟩, ⟨areaIndex (0,3,9),true,(15397/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 62,[500, 453, 44],⟨areaIndex (0,4,5),false,(449841/1000000)⟩⟩, .regular ⟨.polynomial 24,[454, 3, 471],⟨areaIndex (0,5,7),false,(307257/500000)⟩⟩,
   .regular ⟨.polynomial 63,[455, 5, 28],⟨areaIndex (3,5,8),false,(534147/1000000)⟩⟩, .regular ⟨.polynomial 26,[29, 495, 10],⟨areaIndex (0,5,7),true,(354523/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[481, 479, 10],⟨areaIndex (2,4,5),true,(287559/1000000)⟩⟩, .regular ⟨.polynomial 64,[480, 5, 12],⟨areaIndex (2,5,7),true,(329401/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[476, 474, 13],⟨areaIndex (3,5,8),true,(5719/20000)⟩⟩, .regular ⟨.polynomial 65,[2],⟨areaIndex (2,4,9),false,(712441/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26],⟨areaIndex (3,4,5),false,(263701/1000000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(712441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[464, 161, 155, 13, 411, 141],⟨areaIndex (0,1,8),false,(19669/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[465, 162, 156, 14, 520, 23, 25],⟨areaIndex (1,2,8),true,(149201/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(149201/1000000)⟩, ⟨areaIndex (0,1,8),false,(19669/100000)⟩, ⟨areaIndex (2,3,4),false,(712441/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(263701/1000000)⟩, ⟨areaIndex (2,4,9),false,(712441/1000000)⟩, ⟨areaIndex (3,5,8),true,(5719/20000)⟩,
   ⟨areaIndex (2,5,7),true,(329401/1000000)⟩, ⟨areaIndex (2,4,5),true,(287559/1000000)⟩, ⟨areaIndex (0,5,7),true,(354523/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(534147/1000000)⟩, ⟨areaIndex (0,5,7),false,(307257/500000)⟩, ⟨areaIndex (0,4,5),false,(449841/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[466, 163, 157, 15, 74, 22, 31],⟨areaIndex (1,8,9),true,(236323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[466, 483, 9, 15, 376, 412],⟨areaIndex (2,5,7),false,(602967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[467, 7, 40, 17, 13, 5],⟨areaIndex (4,5,8),false,(160707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[31, 478, 507, 160, 523, 175, 16],⟨areaIndex (1,3,8),true,(254157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[468, 478, 39, 151, 523, 459],⟨areaIndex (1,4,7),false,(269071/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[15, 24, 509, 43, 521, 35, 25],⟨areaIndex (2,3,8),true,(136259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[16, 25, 510, 44, 29, 27, 485],⟨areaIndex (3,8,9),true,(12527/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[465, 170, 505, 3, 509, 499, 32],⟨areaIndex (2,8,9),true,(41079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[466, 171, 506, 4, 463, 491],⟨areaIndex (4,8,9),false,(263793/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[464, 483, 43, 205, 529, 475, 32],⟨areaIndex (0,3,7),false,(208199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[465, 484, 44, 206, 468, 32],⟨areaIndex (1,3,7),false,(28773/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, true⟩,[466, 485, 45, 207, 470, 15],⟨areaIndex (2,7,9),false,(231401/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(231401/500000)⟩, ⟨areaIndex (1,3,7),false,(28773/62500)⟩, ⟨areaIndex (0,3,7),false,(208199/500000)⟩,
   ⟨areaIndex (4,8,9),false,(263793/500000)⟩, ⟨areaIndex (2,8,9),true,(41079/250000)⟩, ⟨areaIndex (3,8,9),true,(12527/125000)⟩,
   ⟨areaIndex (2,3,8),true,(136259/500000)⟩, ⟨areaIndex (1,4,7),false,(269071/500000)⟩, ⟨areaIndex (1,3,8),true,(254157/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(160707/500000)⟩, ⟨areaIndex (2,5,7),false,(602967/1000000)⟩, ⟨areaIndex (1,8,9),true,(236323/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[423, 494, 18, 32, 533, 532, 530],⟨areaIndex (0,1,7),true,(57061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[424, 18, 500, 7, 388, 524],⟨areaIndex (0,5,8),true,(80787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[425, 19, 501, 8, 425],⟨areaIndex (2,3,8),false,(10561/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[426, 20, 502, 9, 17, 18],⟨areaIndex (3,4,8),false,(252281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[0, 491, 496, 196, 39, 48, 32],⟨areaIndex (0,7,9),true,(243047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[1, 492, 497, 197, 39, 48, 16],⟨areaIndex (1,7,9),true,(246387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[2, 493, 498, 198, 510, 43, 10],⟨areaIndex (2,7,9),true,(153171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[3, 494, 499, 199, 3],⟨areaIndex (3,4,7),false,(159281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[4, 495, 500, 200, 23, 17],⟨areaIndex (4,5,7),false,(125767/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[30, 40, 501, 503, 23, 28, 510],⟨areaIndex (2,4,7),false,(398097/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[34, 502],⟨areaIndex (2,3,5),true,(736301/1000000)⟩⟩, .regular ⟨.polynomial 55,[488, 38, 9],⟨areaIndex (3,5,8),false,(267073/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(267073/500000)⟩, ⟨areaIndex (2,3,5),true,(736301/1000000)⟩, ⟨areaIndex (2,4,7),false,(398097/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(125767/500000)⟩, ⟨areaIndex (3,4,7),false,(159281/500000)⟩, ⟨areaIndex (2,7,9),true,(153171/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(246387/1000000)⟩, ⟨areaIndex (0,7,9),true,(243047/1000000)⟩, ⟨areaIndex (3,4,8),false,(252281/500000)⟩,
   ⟨areaIndex (2,3,8),false,(10561/20000)⟩, ⟨areaIndex (0,5,8),true,(80787/500000)⟩, ⟨areaIndex (0,1,7),true,(57061/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 38,[488, 7, 498],⟨areaIndex (0,4,7),false,(54409/100000)⟩⟩, .regular ⟨.polynomial 51,[11, 529, 44],⟨areaIndex (0,5,7),true,(88631/250000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 524, 515],⟨areaIndex (1,2,4),true,(335201/1000000)⟩⟩, .regular ⟨.polynomial 41,[517, 8, 501],⟨areaIndex (2,4,9),true,(339171/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[549, 199, 546, 52, 441],⟨areaIndex (1,2,5),true,(249829/1000000)⟩⟩, .regular ⟨.polynomial 67,[442, 484, 548, 51, 201],⟨areaIndex (0,1,9),false,(367851/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 52, 532, 202, 485],⟨areaIndex (1,2,3),true,(11443/100000)⟩⟩, .regular ⟨.polynomial 44,[0, 514, 203, 523, 33],⟨areaIndex (1,3,9),true,(13413/125000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 515, 524, 518, 34],⟨areaIndex (3,5,9),true,(54127/500000)⟩⟩, .regular ⟨.polynomial 56,[10, 513, 27, 515, 9],⟨areaIndex (2,3,7),true,(35129/200000)⟩⟩,
   .regular ⟨.polynomial 68,[5, 39, 205, 521, 445],⟨areaIndex (1,5,8),true,(151317/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 515, 539, 517, 25],⟨areaIndex (5,7,8),true,(99951/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(99951/1000000)⟩, ⟨areaIndex (1,5,8),true,(151317/1000000)⟩, ⟨areaIndex (2,3,7),true,(35129/200000)⟩,
   ⟨areaIndex (3,5,9),true,(54127/500000)⟩, ⟨areaIndex (1,3,9),true,(13413/125000)⟩, ⟨areaIndex (1,2,3),true,(11443/100000)⟩,
   ⟨areaIndex (0,1,9),false,(367851/1000000)⟩, ⟨areaIndex (1,2,5),true,(249829/1000000)⟩, ⟨areaIndex (2,4,9),true,(339171/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(335201/1000000)⟩, ⟨areaIndex (0,5,7),true,(88631/250000)⟩, ⟨areaIndex (0,4,7),false,(54409/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 46,[525, 41, 523, 199, 21],⟨areaIndex (4,5,8),true,(2539/25000)⟩⟩, .regular ⟨.polynomial 47,[541, 68, 99, 556, 20, 535, 32],⟨areaIndex (0,8,9),true,(9341/50000)⟩⟩,
   .regular ⟨.polynomial 15,[52, 525, 518, 413, 542, 15, 36],⟨areaIndex (0,3,8),true,(92211/500000)⟩⟩, .regular ⟨.polynomial 69,[559, 526, 550, 39, 557, 33, 496],⟨areaIndex (0,2,8),true,(72183/500000)⟩⟩,
   .regular ⟨.polynomial 16,[84, 24, 514, 1, 72, 520, 187],⟨areaIndex (3,8,9),false,(551353/1000000)⟩⟩, .regular ⟨.polynomial 18,[521, 73, 545, 524, 2, 515, 32],⟨areaIndex (0,3,7),true,(172627/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[522, 73, 243, 525, 38, 516, 33],⟨areaIndex (1,3,7),true,(190117/1000000)⟩⟩, .regular ⟨.polynomial 62,[555, 508, 46],⟨areaIndex (0,4,5),false,(224919/500000)⟩⟩,
   .regular ⟨.polynomial 24,[509, 2, 526],⟨areaIndex (0,5,7),false,(61451/100000)⟩⟩, .regular ⟨.polynomial 63,[510, 6, 31],⟨areaIndex (3,5,8),false,(534141/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[4, 90, 492],⟨areaIndex (0,3,9),false,(766111/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 551, 522],⟨areaIndex (0,4,8),false,(35809/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(35809/100000)⟩, ⟨areaIndex (0,3,9),false,(766111/1000000)⟩, ⟨areaIndex (3,5,8),false,(534141/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(61451/100000)⟩, ⟨areaIndex (0,4,5),false,(224919/500000)⟩, ⟨areaIndex (1,3,7),true,(190117/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(172627/1000000)⟩, ⟨areaIndex (3,8,9),false,(551353/1000000)⟩, ⟨areaIndex (0,2,8),true,(72183/500000)⟩,
   ⟨areaIndex (0,3,8),true,(92211/500000)⟩, ⟨areaIndex (0,8,9),true,(9341/50000)⟩, ⟨areaIndex (4,5,8),true,(2539/25000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 26,[34, 552, 12],⟨areaIndex (0,5,7),true,(14181/40000)⟩⟩, .regular ⟨.polynomial 71,[221, 506, 52],⟨areaIndex (1,4,5),false,(546281/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 251, 14],⟨areaIndex (1,5,7),true,(359009/1000000)⟩⟩, .regular ⟨.polynomial 73,[17, 541, 231],⟨areaIndex (2,3,4),true,(373349/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[541, 539, 15],⟨areaIndex (2,4,5),true,(7189/25000)⟩⟩, .regular ⟨.polynomial 64,[540, 65, 17],⟨areaIndex (2,5,7),true,(164701/500000)⟩⟩,
   .regular ⟨.polynomial 74,[34, 500, 528],⟨areaIndex (3,4,9),false,(135449/200000)⟩⟩, .regular ⟨.polynomial 50,[537, 535, 19],⟨areaIndex (3,5,8),true,(285951/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[538, 10, 536],⟨areaIndex (5,7,8),false,(348141/1000000)⟩⟩, .regular ⟨.polynomial 65,[4],⟨areaIndex (2,4,9),false,(17811/25000)⟩⟩,
   .regular ⟨.polynomial 32,[35],⟨areaIndex (3,4,5),false,(263699/1000000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(17811/25000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(17811/25000)⟩, ⟨areaIndex (3,4,5),false,(263699/1000000)⟩, ⟨areaIndex (2,4,9),false,(17811/25000)⟩,
   ⟨areaIndex (5,7,8),false,(348141/1000000)⟩, ⟨areaIndex (3,5,8),true,(285951/1000000)⟩, ⟨areaIndex (3,4,9),false,(135449/200000)⟩,
   ⟨areaIndex (2,5,7),true,(164701/500000)⟩, ⟨areaIndex (2,4,5),true,(7189/25000)⟩, ⟨areaIndex (2,3,4),true,(373349/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(359009/1000000)⟩, ⟨areaIndex (1,4,5),false,(546281/1000000)⟩, ⟨areaIndex (0,5,7),true,(14181/40000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[526, 223, 217, 21, 581, 29, 33],⟨areaIndex (1,2,8),true,(74603/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[527, 224, 218, 22, 135, 29, 92],⟨areaIndex (1,8,9),true,(236327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[527, 544, 13, 20, 580, 519],⟨areaIndex (1,5,7),false,(681509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[528, 545, 14, 21, 438, 474],⟨areaIndex (2,5,7),false,(602963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[529, 8, 50, 25, 529],⟨areaIndex (0,5,8),false,(102441/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[530, 9, 51, 26, 583, 522],⟨areaIndex (1,5,8),false,(430777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[531, 10, 52, 27, 441, 477],⟨areaIndex (2,5,8),false,(329097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[532, 11, 53, 28, 23, 8],⟨areaIndex (4,5,8),false,(321409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[43, 543, 572, 225, 588, 240, 25],⟨areaIndex (1,3,8),true,(3177/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[533, 543, 52, 216, 588, 524],⟨areaIndex (1,4,7),false,(538129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,4, false⟩,[25, 34, 574, 56, 589, 569, 0],⟨areaIndex (1,4,8),false,(165067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[26, 35, 575, 57, 587, 48, 37],⟨areaIndex (2,3,8),true,(136263/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(136263/500000)⟩, ⟨areaIndex (1,4,8),false,(165067/500000)⟩, ⟨areaIndex (1,4,7),false,(538129/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(3177/12500)⟩, ⟨areaIndex (4,5,8),false,(321409/1000000)⟩, ⟨areaIndex (2,5,8),false,(329097/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(430777/1000000)⟩, ⟨areaIndex (0,5,8),false,(102441/250000)⟩, ⟨areaIndex (2,5,7),false,(602963/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(681509/1000000)⟩, ⟨areaIndex (1,8,9),true,(236327/1000000)⟩, ⟨areaIndex (1,2,8),true,(74603/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[530, 235, 570, 3, 574, 564, 44],⟨areaIndex (2,8,9),true,(164319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[531, 236, 571, 4, 528, 556],⟨areaIndex (4,8,9),false,(527583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[532, 237, 572, 5, 269, 553, 548],⟨areaIndex (7,8,9),false,(133471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[530, 549, 57, 271, 537, 15, 567],⟨areaIndex (2,3,7),false,(889/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,8, false⟩,[531, 550, 58, 272, 7, 60, 69],⟨areaIndex (3,7,8),false,(225487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[488, 21, 564, 5, 488],⟨areaIndex (2,3,8),false,(528049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[489, 22, 565, 6, 26, 528],⟨areaIndex (2,4,8),false,(160027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[490, 23, 566, 7, 530, 527],⟨areaIndex (2,8,9),false,(561579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[491, 24, 567, 8, 20, 21],⟨areaIndex (3,4,8),false,(504557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[492, 25, 568, 9, 59, 261, 60],⟨areaIndex (4,7,8),false,(60501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[1, 557, 562, 262, 598, 597, 42],⟨areaIndex (0,2,7),true,(40499/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[2, 558, 563, 263, 125, 240],⟨areaIndex (0,7,8),false,(58233/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(58233/250000)⟩, ⟨areaIndex (0,2,7),true,(40499/200000)⟩, ⟨areaIndex (4,7,8),false,(60501/200000)⟩,
   ⟨areaIndex (3,4,8),false,(504557/1000000)⟩, ⟨areaIndex (2,8,9),false,(561579/1000000)⟩, ⟨areaIndex (2,4,8),false,(160027/500000)⟩,
   ⟨areaIndex (2,3,8),false,(528049/1000000)⟩, ⟨areaIndex (3,7,8),false,(225487/1000000)⟩, ⟨areaIndex (2,3,7),false,(889/2000)⟩,
   ⟨areaIndex (7,8,9),false,(133471/500000)⟩, ⟨areaIndex (4,8,9),false,(527583/1000000)⟩, ⟨areaIndex (2,8,9),true,(164319/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[3, 559, 564, 264, 107, 116, 46],⟨areaIndex (0,7,9),true,(60763/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[4, 560, 565, 265, 54, 58, 24],⟨areaIndex (1,2,7),true,(162339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,9, false⟩,[5, 561, 566, 266, 54, 117, 24],⟨areaIndex (1,7,9),true,(246389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[6, 562, 567, 267, 579, 59, 14],⟨areaIndex (2,7,9),true,(76587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[7, 563, 568, 268, 7],⟨areaIndex (3,4,7),false,(318557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[8, 564, 569, 269, 575, 43],⟨areaIndex (3,5,7),false,(160047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[9, 565, 570, 270, 31, 22],⟨areaIndex (4,5,7),false,(25153/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,9, false⟩,[10, 566, 571, 271, 574, 17],⟨areaIndex (4,7,9),false,(315953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[46, 56, 572, 574, 69, 20],⟨areaIndex (2,3,7),true,(5489/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[47, 57, 573, 575, 33, 40, 582],⟨areaIndex (2,4,7),false,(398093/1000000)⟩⟩,
   .support 75 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (18496/15625)⟩ [66, 539] ⟨areaIndex (2,5,9),true,(3511/20000)⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(3511/20000)⟩, ⟨areaIndex (2,4,7),false,(398093/1000000)⟩, ⟨areaIndex (2,3,7),true,(5489/31250)⟩,
   ⟨areaIndex (4,7,9),false,(315953/1000000)⟩, ⟨areaIndex (4,5,7),false,(25153/100000)⟩, ⟨areaIndex (3,5,7),false,(160047/500000)⟩,
   ⟨areaIndex (3,4,7),false,(318557/1000000)⟩, ⟨areaIndex (2,7,9),true,(76587/500000)⟩, ⟨areaIndex (1,7,9),true,(246389/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(162339/1000000)⟩, ⟨areaIndex (0,7,9),true,(60763/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(55690094373/250000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(110601831631/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(292409/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(309069789057/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(57061/500000)⟩,
   ⟨areaIndex (0,1,7),false,(52981/200000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,8),false,(19669/100000)⟩,
   ⟨areaIndex (0,1,9),true,(19831/200000)⟩, ⟨areaIndex (0,1,9),false,(367851/1000000)⟩, ⟨areaIndex (0,2,3),true,(124807300149/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(416795146419/500000000000)⟩, ⟨areaIndex (0,2,4),true,(177244182449/500000000000)⟩, ⟨areaIndex (0,2,4),false,(42119449539/50000000000)⟩,
   ⟨areaIndex (0,2,5),true,(4481/15625)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(40499/200000)⟩,
   ⟨areaIndex (0,2,7),false,(693477/1000000)⟩, ⟨areaIndex (0,2,8),true,(72183/500000)⟩, ⟨areaIndex (0,2,8),false,(261637/500000)⟩,
   ⟨areaIndex (0,2,9),true,(22241/200000)⟩, ⟨areaIndex (0,2,9),false,(137530983567/200000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(52294935721/62500000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(172627/1000000)⟩, ⟨areaIndex (0,3,7),false,(208199/500000)⟩, ⟨areaIndex (0,3,8),true,(92211/500000)⟩,
   ⟨areaIndex (0,3,8),false,(416413/1000000)⟩, ⟨areaIndex (0,3,9),true,(15397/125000)⟩, ⟨areaIndex (0,3,9),false,(766111/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(224919/500000)⟩, ⟨areaIndex (0,4,7),true,(296221/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(54409/100000)⟩, ⟨areaIndex (0,4,8),true,(110221/1000000)⟩, ⟨areaIndex (0,4,8),false,(35809/100000)⟩,
   ⟨areaIndex (0,4,9),true,(701891/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(14181/40000)⟩,
   ⟨areaIndex (0,5,7),false,(61451/100000)⟩, ⟨areaIndex (0,5,8),true,(80787/500000)⟩, ⟨areaIndex (0,5,8),false,(102441/250000)⟩,
   ⟨areaIndex (0,5,9),true,(37399747/100000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(58233/250000)⟩, ⟨areaIndex (0,7,9),true,(60763/250000)⟩, ⟨areaIndex (0,7,9),false,(97411/200000)⟩,
   ⟨areaIndex (0,8,9),true,(9341/50000)⟩, ⟨areaIndex (0,8,9),false,(58869/125000)⟩, ⟨areaIndex (1,2,3),true,(11443/100000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(335201/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(249829/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(162339/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(314251/500000)⟩, ⟨areaIndex (1,2,8),true,(74603/500000)⟩, ⟨areaIndex (1,2,8),false,(50363/100000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(287643121801/500000000000)⟩, ⟨areaIndex (1,3,4),true,(707591/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(175455328159/200000000000)⟩, ⟨areaIndex (1,3,5),true,(707591/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(190117/1000000)⟩, ⟨areaIndex (1,3,7),false,(28773/62500)⟩, ⟨areaIndex (1,3,8),true,(3177/12500)⟩,
   ⟨areaIndex (1,3,8),false,(490209/1000000)⟩, ⟨areaIndex (1,3,9),true,(13413/125000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(139012109631/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(546281/1000000)⟩, ⟨areaIndex (1,4,7),true,(293741/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(538129/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(165067/500000)⟩,
   ⟨areaIndex (1,4,9),true,(89579/125000)⟩, ⟨areaIndex (1,4,9),false,(889398168369/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(359009/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(681509/1000000)⟩, ⟨areaIndex (1,5,8),true,(151317/1000000)⟩, ⟨areaIndex (1,5,8),false,(430777/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(83534249/250000000)⟩, ⟨areaIndex (1,5,9),false,(194534744079/200000000000)⟩, ⟨areaIndex (1,7,8),true,(107741/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(277427/1000000)⟩, ⟨areaIndex (1,7,9),true,(246389/1000000)⟩, ⟨areaIndex (1,7,9),false,(251329/500000)⟩,
   ⟨areaIndex (1,8,9),true,(236327/1000000)⟩, ⟨areaIndex (1,8,9),false,(254179/500000)⟩, ⟨areaIndex (2,3,4),true,(373349/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(17811/25000)⟩, ⟨areaIndex (2,3,5),true,(736301/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(5489/31250)⟩, ⟨areaIndex (2,3,7),false,(889/2000)⟩, ⟨areaIndex (2,3,8),true,(136263/500000)⟩,
   ⟨areaIndex (2,3,8),false,(528049/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(442214353737/1000000000000)⟩,
   ⟨areaIndex (2,4,5),true,(7189/25000)⟩, ⟨areaIndex (2,4,5),false,(30774631539/50000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(398093/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(160027/500000)⟩,
   ⟨areaIndex (2,4,9),true,(339171/1000000)⟩, ⟨areaIndex (2,4,9),false,(17811/25000)⟩, ⟨areaIndex (2,5,7),true,(164701/500000)⟩,
   ⟨areaIndex (2,5,7),false,(602963/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(329097/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(3511/20000)⟩, ⟨areaIndex (2,5,9),false,(886708468739/1000000000000)⟩, ⟨areaIndex (2,7,8),true,(136451/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,7,9),true,(76587/500000)⟩, ⟨areaIndex (2,7,9),false,(231401/500000)⟩,
   ⟨areaIndex (2,8,9),true,(164319/1000000)⟩, ⟨areaIndex (2,8,9),false,(561579/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(263699/1000000)⟩, ⟨areaIndex (3,4,7),true,(1636/15625)⟩, ⟨areaIndex (3,4,7),false,(318557/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(18169/62500)⟩, ⟨areaIndex (3,4,8),false,(504557/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(135449/200000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(160047/500000)⟩,
   ⟨areaIndex (3,5,8),true,(285951/1000000)⟩, ⟨areaIndex (3,5,8),false,(534141/1000000)⟩, ⟨areaIndex (3,5,9),true,(54127/500000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(225487/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(45168282471/100000000000)⟩, ⟨areaIndex (3,8,9),true,(12527/125000)⟩,
   ⟨areaIndex (3,8,9),false,(551353/1000000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(25153/100000)⟩,
   ⟨areaIndex (4,5,8),true,(2539/25000)⟩, ⟨areaIndex (4,5,8),false,(321409/1000000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),false,(285527539/500000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(60501/200000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(315953/1000000)⟩, ⟨areaIndex (4,8,9),true,(288041/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(527583/1000000)⟩, ⟨areaIndex (5,7,8),true,(99951/1000000)⟩, ⟨areaIndex (5,7,8),false,(348141/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(102041/1000000)⟩, ⟨areaIndex (7,8,9),false,(133471/500000)⟩]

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
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmpStage0
