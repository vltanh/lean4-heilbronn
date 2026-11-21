module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(143553/500000)), ((21139/200000),(43887/125000)), ((440533/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((146689/1000000),(110913/200000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((106589/250000),(907/1000)), ((404949/1000000),(867349/1000000)), ((213489/1000000),(4191/6250)), ((90227/250000),(699793/1000000)), ((71/100),(1)), ((119863/1000000),(24107/40000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(57100511/100000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,8),false,(134782958403/250000000000)⟩,
   ⟨areaIndex (2,7,9),false,(246898633229/500000000000)⟩, ⟨areaIndex (2,5,9),false,(32998609031/40000000000)⟩, ⟨areaIndex (2,4,5),false,(153858508161/250000000000)⟩,
   ⟨areaIndex (2,3,9),false,(440377175979/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(959030431/1000000000)⟩, ⟨areaIndex (2,3,4),false,(206495877/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(7664037873/8000000000)⟩, ⟨areaIndex (1,4,9),false,(444695668089/500000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(87725293079/100000000000)⟩, ⟨areaIndex (1,2,9),false,(9352093687/20000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(418351046861/500000000000)⟩, ⟨areaIndex (0,2,9),false,(565304372313/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(210595090161/250000000000)⟩, ⟨areaIndex (0,2,3),false,(416795146419/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(55690094373/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(69529249911/500000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(232053841481/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(44521078067/125000000000)⟩, ⟨areaIndex (0,2,3),true,(125152851183/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(55304331911/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (57100511/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (134782958403/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (246898633229/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (32998609031/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (153858508161/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (440377175979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959030431/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (206495877/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (7664037873/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (444695668089/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (87725293079/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (9352093687/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (418351046861/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (565304372313/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (210595090161/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (55690094373/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (69529249911/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (232053841481/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (44521078067/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (125152851183/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (55304331911/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 4 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 1 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (3,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,5,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,5,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 8 2 3 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 0 3 7 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 0 3 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 9 1 2 3 4

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,5,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 7 2 3 5 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 8 0 1 3 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 7 9 0 2 3 4

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,3,5) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 5 0 7 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 8 2 3 5 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,4,7) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,3,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,7,8)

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

def relation58 : Relation := .fan (0,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,3,4,5)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 4 8 2 3 5 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,5,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,3,4,5)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,4,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,5,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (3,5,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def terms71 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms72 : SignedPoly := [((-1),[(0,1,5),(0,5,8)]), ((-1023/1000),[(0,1,5)]), ((1023/1000),[(0,1,8)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   clause71_holds S hbox hs,
   clause72_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 35],⟨areaIndex (1,7,8),false,(277403/1000000)⟩⟩, .regular ⟨.polynomial 1,[23, 60, 41],⟨areaIndex (0,4,7),false,(650703/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 58, 61, 59, 0],⟨areaIndex (0,3,8),true,(112479/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 54, 56, 55, 13],⟨areaIndex (1,2,3),true,(50871/500000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 43, 1, 56, 26],⟨areaIndex (1,3,8),true,(143699/1000000)⟩⟩, .regular ⟨.polynomial 5,[70, 43, 66, 52, 13],⟨areaIndex (0,3,9),true,(162687/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 41, 3, 46, 8],⟨areaIndex (0,3,7),true,(139117/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 42, 2, 47, 9],⟨areaIndex (1,3,7),true,(72251/500000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 47, 69, 57, 21],⟨areaIndex (0,4,8),true,(87/800)⟩⟩, .regular ⟨.polynomial 9,[72, 45, 69, 53, 16],⟨areaIndex (0,5,8),true,(16851/125000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 7, 42, 79, 59, 70, 32],⟨areaIndex (1,5,8),true,(112633/1000000)⟩⟩, .regular ⟨.polynomial 11,[80, 42, 63, 67, 79, 46, 33],⟨areaIndex (1,7,8),true,(53117/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(53117/500000)⟩, ⟨areaIndex (1,5,8),true,(112633/1000000)⟩, ⟨areaIndex (0,5,8),true,(16851/125000)⟩,
   ⟨areaIndex (0,4,8),true,(87/800)⟩, ⟨areaIndex (1,3,7),true,(72251/500000)⟩, ⟨areaIndex (0,3,7),true,(139117/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(162687/1000000)⟩, ⟨areaIndex (1,3,8),true,(143699/1000000)⟩, ⟨areaIndex (1,2,3),true,(50871/500000)⟩,
   ⟨areaIndex (0,3,8),true,(112479/1000000)⟩, ⟨areaIndex (0,4,7),false,(650703/1000000)⟩, ⟨areaIndex (1,7,8),false,(277403/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[77, 41, 60, 68, 75, 47, 33],⟨areaIndex (2,7,8),true,(1243/10000)⟩⟩, .regular ⟨.polynomial 13,[54, 55, 59, 47, 61, 43, 21],⟨areaIndex (5,7,9),true,(15003/125000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 7, 51],⟨areaIndex (0,5,7),false,(32401/50000)⟩⟩, .regular ⟨.polynomial 15,[6, 71, 46],⟨areaIndex (0,4,7),true,(1179/4000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 72, 45],⟨areaIndex (0,5,7),true,(40101/125000)⟩⟩, .regular ⟨.polynomial 17,[54, 51, 3],⟨areaIndex (3,5,9),true,(38253/125000)⟩⟩,
   .regular ⟨.polynomial 18,[79],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 19,[60],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 20 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [14, 1] ⟨areaIndex (1,3,9),true,(14253/125000)⟩, .regular ⟨.polynomial 21,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 22,[68],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[45, 63, 7, 16, 93, 19, 77],⟨areaIndex (1,2,7),true,(25401/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(25401/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,3,9),true,(14253/125000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (3,5,9),true,(38253/125000)⟩, ⟨areaIndex (0,5,7),true,(40101/125000)⟩, ⟨areaIndex (0,4,7),true,(1179/4000)⟩,
   ⟨areaIndex (0,5,7),false,(32401/50000)⟩, ⟨areaIndex (5,7,9),true,(15003/125000)⟩, ⟨areaIndex (2,7,8),true,(1243/10000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[45, 61, 7, 17, 46, 82],⟨areaIndex (0,4,7),false,(601341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[46, 62, 8, 18, 90, 73],⟨areaIndex (2,3,7),true,(8509/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[47, 63, 9, 19, 89, 4],⟨areaIndex (2,5,7),false,(643279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[2, 58, 83, 18, 88, 20],⟨areaIndex (0,3,8),true,(16561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 59, 84, 19, 98, 82, 4],⟨areaIndex (1,2,8),true,(25583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[4, 60, 85, 20, 98, 81, 21],⟨areaIndex (1,3,8),true,(230513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[15, 59, 86, 20, 95, 78, 4],⟨areaIndex (2,3,8),true,(58147/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[49, 59, 86, 21, 15, 64, 61],⟨areaIndex (4,7,8),true,(114317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 71, 81, 2, 99, 92, 90],⟨areaIndex (0,5,8),true,(156713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[45, 69, 22, 3, 86, 80, 76],⟨areaIndex (2,8,9),true,(136301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 70, 78, 3, 104, 103, 101],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 71, 79, 4, 13],⟨areaIndex (2,3,8),false,(107/200)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (2,8,9),true,(136301/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(156713/1000000)⟩, ⟨areaIndex (4,7,8),true,(114317/1000000)⟩, ⟨areaIndex (2,3,8),true,(58147/250000)⟩,
   ⟨areaIndex (1,3,8),true,(230513/1000000)⟩, ⟨areaIndex (1,2,8),true,(25583/200000)⟩, ⟨areaIndex (0,3,8),true,(16561/125000)⟩,
   ⟨areaIndex (2,5,7),false,(643279/1000000)⟩, ⟨areaIndex (2,3,7),true,(8509/62500)⟩, ⟨areaIndex (0,4,7),false,(601341/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[14, 72, 80, 5, 14],⟨areaIndex (3,5,8),false,(145353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 73, 81, 6, 83, 78],⟨areaIndex (4,5,8),true,(47679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[43, 0, 82, 83, 85, 76, 20],⟨areaIndex (3,8,9),true,(153297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[41, 7, 74, 79, 100, 11],⟨areaIndex (0,3,7),true,(17821/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[41, 70, 74, 80, 76, 2, 68],⟨areaIndex (5,7,8),true,(118241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[4, 0, 76, 78, 88, 84, 7],⟨areaIndex (2,7,9),true,(129677/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 77],⟨areaIndex (1,3,4),true,(176521/250000)⟩⟩, .regular ⟨.polynomial 23,[31, 78],⟨areaIndex (1,3,5),true,(176521/250000)⟩⟩,
   .regular ⟨.polynomial 24,[31, 79],⟨areaIndex (2,3,5),true,(14483/20000)⟩⟩, .regular ⟨.polynomial 24,[23, 80],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 25,[67, 6, 83],⟨areaIndex (0,5,7),false,(644569/1000000)⟩⟩, .regular ⟨.polynomial 26,[18, 96, 92],⟨areaIndex (1,2,4),true,(62783/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(62783/200000)⟩, ⟨areaIndex (0,5,7),false,(644569/1000000)⟩, ⟨areaIndex (2,7,8),false,(6143/20000)⟩,
   ⟨areaIndex (2,3,5),true,(14483/20000)⟩, ⟨areaIndex (1,3,5),true,(176521/250000)⟩, ⟨areaIndex (1,3,4),true,(176521/250000)⟩,
   ⟨areaIndex (2,7,9),true,(129677/1000000)⟩, ⟨areaIndex (5,7,8),true,(118241/1000000)⟩, ⟨areaIndex (0,3,7),true,(17821/125000)⟩,
   ⟨areaIndex (3,8,9),true,(153297/1000000)⟩, ⟨areaIndex (4,5,8),true,(47679/500000)⟩, ⟨areaIndex (3,5,8),false,(145353/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[93, 92, 10],⟨areaIndex (2,4,5),true,(140679/500000)⟩⟩, .regular ⟨.polynomial 28,[93, 15, 77],⟨areaIndex (2,5,9),true,(322301/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[90, 85, 18],⟨areaIndex (3,4,8),true,(300317/1000000)⟩⟩, .regular ⟨.polynomial 30,[88, 86, 10],⟨areaIndex (3,5,8),true,(304241/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[122, 112, 119, 117, 33],⟨areaIndex (0,2,5),true,(143497/500000)⟩⟩, .regular ⟨.polynomial 32,[113, 109, 13, 20, 6],⟨areaIndex (0,3,8),true,(67397/500000)⟩⟩,
   .regular ⟨.polynomial 33,[124, 10, 121, 50, 35],⟨areaIndex (1,2,5),true,(49103/200000)⟩⟩, .regular ⟨.polynomial 3,[7, 34, 108, 12, 65],⟨areaIndex (1,2,3),true,(114077/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[121, 94, 117, 103, 33],⟨areaIndex (0,3,9),true,(23297/125000)⟩⟩, .regular ⟨.polynomial 6,[118, 92, 3, 97, 59],⟨areaIndex (0,3,7),true,(71483/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 96, 15, 105, 35],⟨areaIndex (1,3,9),true,(135219/1000000)⟩⟩, .regular ⟨.polynomial 7,[16, 94, 29, 99, 61],⟨areaIndex (1,3,7),true,(80781/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(80781/500000)⟩, ⟨areaIndex (1,3,9),true,(135219/1000000)⟩, ⟨areaIndex (0,3,7),true,(71483/500000)⟩,
   ⟨areaIndex (0,3,9),true,(23297/125000)⟩, ⟨areaIndex (1,2,3),true,(114077/1000000)⟩, ⟨areaIndex (1,2,5),true,(49103/200000)⟩,
   ⟨areaIndex (0,3,8),true,(67397/500000)⟩, ⟨areaIndex (0,2,5),true,(143497/500000)⟩, ⟨areaIndex (3,5,8),true,(304241/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(300317/1000000)⟩, ⟨areaIndex (2,5,9),true,(322301/1000000)⟩, ⟨areaIndex (2,4,5),true,(140679/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[15, 95, 29, 97, 23],⟨areaIndex (2,3,7),true,(30607/200000)⟩⟩, .regular ⟨.polynomial 8,[129, 10, 122, 110, 74],⟨areaIndex (0,4,8),true,(55719/500000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 10, 122, 106, 40],⟨areaIndex (0,5,8),true,(41857/250000)⟩⟩, .regular ⟨.polynomial 36,[8, 11, 19, 107, 41],⟨areaIndex (1,5,8),true,(154753/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[109, 12, 108, 13, 28],⟨areaIndex (4,5,8),true,(105091/1000000)⟩⟩, .regular ⟨.polynomial 38,[47, 36, 15, 35, 112, 1, 43],⟨areaIndex (1,8,9),true,(70469/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 110, 101, 13, 122, 21, 39],⟨areaIndex (0,3,8),true,(166851/1000000)⟩⟩, .regular ⟨.polynomial 40,[0, 17, 28, 14, 10, 111, 45],⟨areaIndex (0,8,9),true,(63453/500000)⟩⟩,
   .regular ⟨.polynomial 11,[137, 36, 25, 124, 136, 103, 90],⟨areaIndex (1,7,8),true,(27857/250000)⟩⟩, .regular ⟨.polynomial 12,[134, 28, 24, 125, 16, 104, 90],⟨areaIndex (2,7,8),true,(140469/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 100, 27, 28, 22, 104, 47],⟨areaIndex (1,7,9),true,(182199/1000000)⟩⟩, .regular ⟨.polynomial 13,[112, 29, 22, 105, 26, 101, 48],⟨areaIndex (5,7,9),true,(18303/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(18303/125000)⟩, ⟨areaIndex (1,7,9),true,(182199/1000000)⟩, ⟨areaIndex (2,7,8),true,(140469/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(27857/250000)⟩, ⟨areaIndex (0,8,9),true,(63453/500000)⟩, ⟨areaIndex (0,3,8),true,(166851/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(70469/500000)⟩, ⟨areaIndex (4,5,8),true,(105091/1000000)⟩, ⟨areaIndex (1,5,8),true,(154753/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(41857/250000)⟩, ⟨areaIndex (0,4,8),true,(55719/500000)⟩, ⟨areaIndex (2,3,7),true,(30607/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[93, 14, 109],⟨areaIndex (0,5,7),false,(644171/1000000)⟩⟩, .regular ⟨.polynomial 42,[94, 6, 10],⟨areaIndex (3,5,8),false,(272929/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 130, 42],⟨areaIndex (0,4,7),true,(63751/200000)⟩⟩, .regular ⟨.polynomial 16,[12, 131, 34],⟨areaIndex (0,5,7),true,(378669/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 10, 104],⟨areaIndex (1,5,9),true,(388691/1000000)⟩⟩, .regular ⟨.polynomial 44,[55, 121, 25],⟨areaIndex (2,3,8),false,(509759/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[123, 122, 13],⟨areaIndex (2,4,5),true,(291091/1000000)⟩⟩, .regular ⟨.polynomial 17,[116, 113, 7],⟨areaIndex (3,5,9),true,(41553/125000)⟩⟩,
   .regular ⟨.polynomial 21,[35],⟨areaIndex (3,4,5),false,(5517/20000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(708909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[104, 31, 20, 15, 152, 26, 34],⟨areaIndex (1,2,8),true,(6993/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[104, 120, 7, 25, 105, 141],⟨areaIndex (0,4,7),false,(23891/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(23891/40000)⟩, ⟨areaIndex (1,2,8),true,(6993/50000)⟩, ⟨areaIndex (2,3,4),false,(708909/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(5517/20000)⟩, ⟨areaIndex (3,5,9),true,(41553/125000)⟩, ⟨areaIndex (2,4,5),true,(291091/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(509759/1000000)⟩, ⟨areaIndex (1,5,9),true,(388691/1000000)⟩, ⟨areaIndex (0,5,7),true,(378669/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(63751/200000)⟩, ⟨areaIndex (3,5,8),false,(272929/500000)⟩, ⟨areaIndex (0,5,7),false,(644171/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[105, 121, 8, 26, 31, 62],⟨areaIndex (2,5,7),false,(633507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 53, 141, 23, 154, 42, 25],⟨areaIndex (1,3,8),true,(119753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[13, 45, 142, 23, 152, 9, 15],⟨areaIndex (1,8,9),true,(158873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 46, 143, 24, 152, 42, 26],⟨areaIndex (2,3,8),true,(126671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[106, 116, 20, 25, 13, 121, 118],⟨areaIndex (4,7,8),true,(58427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[101, 37, 25, 3, 142, 136, 39],⟨areaIndex (2,8,9),true,(9279/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[68, 38, 134, 2, 8, 9],⟨areaIndex (3,4,8),false,(515259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[69, 39, 135, 3, 12, 132],⟨areaIndex (4,5,8),true,(53589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[97, 0, 136, 137, 139, 130, 12],⟨areaIndex (3,8,9),true,(157287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 4, 128, 133, 154, 26],⟨areaIndex (0,3,7),true,(9711/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[95, 124, 128, 134, 42, 2, 122],⟨areaIndex (5,7,8),true,(123207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 130, 132, 142, 45, 5],⟨areaIndex (2,7,9),true,(35379/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(35379/250000)⟩, ⟨areaIndex (5,7,8),true,(123207/1000000)⟩, ⟨areaIndex (0,3,7),true,(9711/62500)⟩,
   ⟨areaIndex (3,8,9),true,(157287/1000000)⟩, ⟨areaIndex (4,5,8),true,(53589/500000)⟩, ⟨areaIndex (3,4,8),false,(515259/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(9279/62500)⟩, ⟨areaIndex (4,7,8),true,(58427/500000)⟩, ⟨areaIndex (2,3,8),true,(126671/500000)⟩,
   ⟨areaIndex (1,8,9),true,(158873/1000000)⟩, ⟨areaIndex (1,3,8),true,(119753/500000)⟩, ⟨areaIndex (2,5,7),false,(633507/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[27, 131],⟨areaIndex (1,3,4),true,(355639/500000)⟩⟩, .regular ⟨.polynomial 23,[28, 132],⟨areaIndex (1,3,5),true,(355639/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 133],⟨areaIndex (2,3,5),true,(740319/1000000)⟩⟩, .regular ⟨.polynomial 25,[120, 5, 136],⟨areaIndex (0,5,7),false,(631761/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 149, 145],⟨areaIndex (1,2,4),true,(16293/50000)⟩⟩, .regular ⟨.polynomial 27,[146, 145, 9],⟨areaIndex (2,4,5),true,(146589/500000)⟩⟩,
   .regular ⟨.polynomial 28,[146, 12, 130],⟨areaIndex (2,5,9),true,(5226/15625)⟩⟩, .regular ⟨.polynomial 29,[143, 138, 14],⟨areaIndex (3,4,8),true,(151427/500000)⟩⟩,
   .regular ⟨.polynomial 30,[141, 139, 9],⟨areaIndex (3,5,8),true,(309207/1000000)⟩⟩, .regular ⟨.polynomial 33,[175, 7, 172, 49, 86],⟨areaIndex (1,2,5),true,(250843/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 47, 159, 9, 116],⟨areaIndex (1,2,3),true,(123917/1000000)⟩⟩, .regular ⟨.polynomial 5,[172, 145, 168, 154, 25],⟨areaIndex (0,3,9),true,(37911/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(37911/200000)⟩, ⟨areaIndex (1,2,3),true,(123917/1000000)⟩, ⟨areaIndex (1,2,5),true,(250843/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(309207/1000000)⟩, ⟨areaIndex (3,4,8),true,(151427/500000)⟩, ⟨areaIndex (2,5,9),true,(5226/15625)⟩,
   ⟨areaIndex (2,4,5),true,(146589/500000)⟩, ⟨areaIndex (1,2,4),true,(16293/50000)⟩, ⟨areaIndex (0,5,7),false,(631761/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(740319/1000000)⟩, ⟨areaIndex (1,3,5),true,(355639/500000)⟩, ⟨areaIndex (1,3,4),true,(355639/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[1, 146, 11, 155, 26],⟨areaIndex (1,3,9),true,(142079/1000000)⟩⟩, .regular ⟨.polynomial 7,[12, 144, 23, 149, 18],⟨areaIndex (1,3,7),true,(21451/125000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 145, 22, 147, 36],⟨areaIndex (2,3,7),true,(169293/1000000)⟩⟩, .regular ⟨.polynomial 8,[179, 7, 172, 160, 124],⟨areaIndex (0,4,8),true,(55879/500000)⟩⟩,
   .regular ⟨.polynomial 9,[59, 7, 172, 156, 90],⟨areaIndex (0,5,8),true,(168999/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 8, 15, 157, 91],⟨areaIndex (1,5,8),true,(79223/500000)⟩⟩,
   .regular ⟨.polynomial 37,[159, 9, 158, 10, 36],⟨areaIndex (4,5,8),true,(111663/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 159, 150, 62, 171, 16, 30],⟨areaIndex (0,3,8),true,(8681/50000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 13, 23, 63, 8, 160, 94],⟨areaIndex (0,8,9),true,(33307/250000)⟩⟩, .regular ⟨.polynomial 46,[18, 147, 14, 157, 164, 150, 97],⟨areaIndex (2,4,7),true,(137973/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[187, 29, 21, 174, 186, 153, 140],⟨areaIndex (1,7,8),true,(7029/62500)⟩⟩, .regular ⟨.polynomial 12,[184, 24, 20, 175, 66, 154, 140],⟨areaIndex (2,7,8),true,(14359/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(14359/100000)⟩, ⟨areaIndex (1,7,8),true,(7029/62500)⟩, ⟨areaIndex (2,4,7),true,(137973/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(33307/250000)⟩, ⟨areaIndex (0,3,8),true,(8681/50000)⟩, ⟨areaIndex (4,5,8),true,(111663/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(79223/500000)⟩, ⟨areaIndex (0,5,8),true,(168999/1000000)⟩, ⟨areaIndex (0,4,8),true,(55879/500000)⟩,
   ⟨areaIndex (2,3,7),true,(169293/1000000)⟩, ⟨areaIndex (1,3,7),true,(21451/125000)⟩, ⟨areaIndex (1,3,9),true,(142079/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[13, 150, 23, 24, 19, 154, 38],⟨areaIndex (1,7,9),true,(100497/500000)⟩⟩, .regular ⟨.polynomial 13,[162, 25, 19, 155, 22, 151, 39],⟨areaIndex (5,7,9),true,(154147/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[143, 6, 9],⟨areaIndex (3,5,8),false,(268759/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 179, 34],⟨areaIndex (0,4,7),true,(80403/250000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 180, 29],⟨areaIndex (0,5,7),true,(192603/500000)⟩⟩, .regular ⟨.polynomial 43,[11, 38, 153],⟨areaIndex (1,5,9),true,(410319/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 8, 166],⟨areaIndex (2,3,4),true,(200133/500000)⟩⟩, .regular ⟨.polynomial 44,[105, 171, 22],⟨areaIndex (2,3,8),false,(504793/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[173, 172, 13],⟨areaIndex (2,4,5),true,(297663/1000000)⟩⟩, .regular ⟨.polynomial 17,[166, 163, 7],⟨areaIndex (3,5,9),true,(340147/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[31],⟨areaIndex (3,4,5),false,(259681/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(299867/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(299867/500000)⟩, ⟨areaIndex (3,4,5),false,(259681/1000000)⟩, ⟨areaIndex (3,5,9),true,(340147/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(297663/1000000)⟩, ⟨areaIndex (2,3,8),false,(504793/1000000)⟩, ⟨areaIndex (2,3,4),true,(200133/500000)⟩,
   ⟨areaIndex (1,5,9),true,(410319/1000000)⟩, ⟨areaIndex (0,5,7),true,(192603/500000)⟩, ⟨areaIndex (0,4,7),true,(80403/250000)⟩,
   ⟨areaIndex (3,5,8),false,(268759/500000)⟩, ⟨areaIndex (5,7,9),true,(154147/1000000)⟩, ⟨areaIndex (1,7,9),true,(100497/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (2,3,4),false,(702337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[155, 29, 21, 17, 203, 26, 32],⟨areaIndex (1,2,8),true,(145449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[155, 171, 9, 40, 156, 192],⟨areaIndex (0,4,7),false,(292083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[156, 172, 10, 41, 82, 113],⟨areaIndex (2,5,7),false,(310359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 47, 192, 24, 205, 39, 26],⟨areaIndex (1,3,8),true,(244243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[37, 42, 193, 24, 203, 11, 16],⟨areaIndex (1,8,9),true,(843/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[38, 43, 194, 25, 203, 39, 27],⟨areaIndex (2,3,8),true,(269151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[157, 167, 22, 26, 15, 172, 169],⟨areaIndex (4,7,8),true,(29289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[152, 35, 26, 3, 193, 187, 37],⟨areaIndex (2,8,9),true,(152561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[119, 36, 185, 2, 8, 10],⟨areaIndex (3,4,8),false,(99793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 27, 186, 187, 189, 180, 12],⟨areaIndex (3,8,9),true,(160167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 3, 178, 183, 204, 27],⟨areaIndex (0,3,7),true,(10107/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(10107/62500)⟩, ⟨areaIndex (3,8,9),true,(160167/1000000)⟩, ⟨areaIndex (3,4,8),false,(99793/200000)⟩,
   ⟨areaIndex (2,8,9),true,(152561/1000000)⟩, ⟨areaIndex (4,7,8),true,(29289/250000)⟩, ⟨areaIndex (2,3,8),true,(269151/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(843/5000)⟩, ⟨areaIndex (1,3,8),true,(244243/1000000)⟩, ⟨areaIndex (2,5,7),false,(310359/500000)⟩,
   ⟨areaIndex (0,4,7),false,(292083/500000)⟩, ⟨areaIndex (1,2,8),true,(145449/1000000)⟩, ⟨areaIndex (2,3,4),false,(702337/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[145, 174, 178, 184, 39, 29, 172],⟨areaIndex (5,7,8),true,(124473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[22, 0, 180, 182, 192, 42, 4],⟨areaIndex (2,7,9),true,(72541/500000)⟩⟩,
   .regular ⟨.polynomial 0,[27, 181],⟨areaIndex (1,3,4),true,(356157/500000)⟩⟩, .regular ⟨.polynomial 23,[28, 182],⟨areaIndex (1,3,5),true,(356157/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 183],⟨areaIndex (2,3,5),true,(9293/12500)⟩⟩, .regular ⟨.polynomial 25,[170, 5, 186],⟨areaIndex (0,5,7),false,(25017/40000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 199, 195],⟨areaIndex (1,2,4),true,(331449/1000000)⟩⟩, .regular ⟨.polynomial 28,[195, 10, 179],⟨areaIndex (2,5,9),true,(338561/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[192, 187, 12],⟨areaIndex (3,4,8),true,(75789/250000)⟩⟩, .regular ⟨.polynomial 30,[190, 188, 8],⟨areaIndex (3,5,8),true,(310473/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[224, 6, 221, 47, 135],⟨areaIndex (1,2,5),true,(63537/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 46, 208, 8, 165],⟨areaIndex (1,2,3),true,(15929/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(15929/125000)⟩, ⟨areaIndex (1,2,5),true,(63537/250000)⟩, ⟨areaIndex (3,5,8),true,(310473/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(75789/250000)⟩, ⟨areaIndex (2,5,9),true,(338561/1000000)⟩, ⟨areaIndex (1,2,4),true,(331449/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(25017/40000)⟩, ⟨areaIndex (2,3,5),true,(9293/12500)⟩, ⟨areaIndex (1,3,5),true,(356157/500000)⟩,
   ⟨areaIndex (1,3,4),true,(356157/500000)⟩, ⟨areaIndex (2,7,9),true,(72541/500000)⟩, ⟨areaIndex (5,7,8),true,(124473/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 5,[221, 194, 217, 203, 23],⟨areaIndex (0,3,9),true,(5979/31250)⟩⟩, .regular ⟨.polynomial 34,[1, 195, 10, 204, 24],⟨areaIndex (1,3,9),true,(72471/500000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 193, 21, 198, 16],⟨areaIndex (1,3,7),true,(11143/62500)⟩⟩, .regular ⟨.polynomial 35,[10, 194, 20, 196, 36],⟨areaIndex (2,3,7),true,(35039/200000)⟩⟩,
   .regular ⟨.polynomial 8,[228, 7, 221, 209, 173],⟨areaIndex (0,4,8),true,(27949/250000)⟩⟩, .regular ⟨.polynomial 9,[108, 7, 221, 205, 139],⟨areaIndex (0,5,8),true,(847/5000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 8, 14, 206, 140],⟨areaIndex (1,5,8),true,(80017/500000)⟩⟩, .regular ⟨.polynomial 37,[208, 9, 207, 10, 35],⟨areaIndex (4,5,8),true,(113051/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 208, 199, 111, 220, 15, 28],⟨areaIndex (0,3,8),true,(35723/200000)⟩⟩, .regular ⟨.polynomial 40,[0, 13, 22, 112, 8, 209, 143],⟨areaIndex (0,8,9),true,(13697/100000)⟩⟩,
   .regular ⟨.polynomial 48,[235, 210, 226, 32, 233, 27, 178],⟨areaIndex (0,2,8),true,(7071/50000)⟩⟩, .regular ⟨.polynomial 11,[236, 27, 20, 223, 235, 202, 189],⟨areaIndex (1,7,8),true,(112633/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(112633/1000000)⟩, ⟨areaIndex (0,2,8),true,(7071/50000)⟩, ⟨areaIndex (0,8,9),true,(13697/100000)⟩,
   ⟨areaIndex (0,3,8),true,(35723/200000)⟩, ⟨areaIndex (4,5,8),true,(113051/1000000)⟩, ⟨areaIndex (1,5,8),true,(80017/500000)⟩,
   ⟨areaIndex (0,5,8),true,(847/5000)⟩, ⟨areaIndex (0,4,8),true,(27949/250000)⟩, ⟨areaIndex (2,3,7),true,(35039/200000)⟩,
   ⟨areaIndex (1,3,7),true,(11143/62500)⟩, ⟨areaIndex (1,3,9),true,(72471/500000)⟩, ⟨areaIndex (0,3,9),true,(5979/31250)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[233, 23, 19, 224, 115, 203, 189],⟨areaIndex (2,7,8),true,(3607/25000)⟩⟩, .regular ⟨.polynomial 49,[234, 199, 230, 23, 233, 203, 36],⟨areaIndex (0,7,9),true,(111833/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 200, 23, 24, 19, 204, 37],⟨areaIndex (1,7,9),true,(41581/200000)⟩⟩, .regular ⟨.polynomial 42,[192, 6, 9],⟨areaIndex (3,5,8),false,(266061/500000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 228, 32],⟨areaIndex (0,4,7),true,(10061/31250)⟩⟩, .regular ⟨.polynomial 16,[11, 229, 28],⟨areaIndex (0,5,7),true,(386873/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[37, 11, 20],⟨areaIndex (1,3,5),true,(2859/4000)⟩⟩, .regular ⟨.polynomial 43,[12, 37, 203],⟨areaIndex (1,5,9),true,(210817/500000)⟩⟩,
   .regular ⟨.polynomial 44,[154, 220, 22],⟨areaIndex (2,3,8),false,(503527/1000000)⟩⟩, .regular ⟨.polynomial 45,[222, 221, 13],⟨areaIndex (2,4,5),true,(299051/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[29],⟨areaIndex (3,4,5),false,(3207/12500)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,4),false,(700949/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(700949/1000000)⟩, ⟨areaIndex (3,4,5),false,(3207/12500)⟩, ⟨areaIndex (2,4,5),true,(299051/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(503527/1000000)⟩, ⟨areaIndex (1,5,9),true,(210817/500000)⟩, ⟨areaIndex (1,3,5),true,(2859/4000)⟩,
   ⟨areaIndex (0,5,7),true,(386873/1000000)⟩, ⟨areaIndex (0,4,7),true,(10061/31250)⟩, ⟨areaIndex (3,5,8),false,(266061/500000)⟩,
   ⟨areaIndex (1,7,9),true,(41581/200000)⟩, ⟨areaIndex (0,7,9),true,(111833/500000)⟩, ⟨areaIndex (2,7,8),true,(3607/25000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[205, 225, 19, 13, 10, 34, 210],⟨areaIndex (7,8,9),true,(114337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[203, 28, 20, 16, 251, 25, 30],⟨areaIndex (1,2,8),true,(148503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[203, 219, 8, 38, 204, 240],⟨areaIndex (0,4,7),false,(577473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[204, 220, 9, 39, 130, 161],⟨areaIndex (2,5,7),false,(614189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 44, 240, 23, 253, 37, 25],⟨areaIndex (1,3,8),true,(246783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[35, 40, 241, 23, 251, 9, 14],⟨areaIndex (1,8,9),true,(17299/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[36, 41, 242, 24, 251, 37, 26],⟨areaIndex (2,3,8),true,(274641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[205, 215, 21, 25, 14, 220, 217],⟨areaIndex (4,7,8),true,(14649/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[200, 34, 25, 3, 241, 235, 36],⟨areaIndex (2,8,9),true,(154201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[167, 35, 233, 2, 34, 14],⟨areaIndex (1,5,8),true,(40071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[168, 36, 234, 3, 10, 11],⟨areaIndex (3,4,8),false,(98903/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 3, 226, 231, 252, 26],⟨areaIndex (0,3,7),true,(82053/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(82053/500000)⟩, ⟨areaIndex (3,4,8),false,(98903/200000)⟩, ⟨areaIndex (1,5,8),true,(40071/250000)⟩,
   ⟨areaIndex (2,8,9),true,(154201/1000000)⟩, ⟨areaIndex (4,7,8),true,(14649/125000)⟩, ⟨areaIndex (2,3,8),true,(274641/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(17299/100000)⟩, ⟨areaIndex (1,3,8),true,(246783/1000000)⟩, ⟨areaIndex (2,5,7),false,(614189/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(577473/1000000)⟩, ⟨areaIndex (1,2,8),true,(148503/1000000)⟩, ⟨areaIndex (7,8,9),true,(114337/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[193, 222, 226, 232, 38, 28, 220],⟨areaIndex (5,7,8),true,(124829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 228, 230, 240, 41, 4],⟨areaIndex (2,7,9),true,(146613/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 229],⟨areaIndex (1,3,4),true,(712483/1000000)⟩⟩, .regular ⟨.polynomial 24,[26, 230],⟨areaIndex (2,3,5),true,(74413/100000)⟩⟩,
   .regular ⟨.polynomial 25,[217, 4, 233],⟨areaIndex (0,5,7),false,(623031/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 246, 242],⟨areaIndex (1,2,4),true,(334503/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 8, 44],⟨areaIndex (1,3,5),true,(35877/50000)⟩⟩, .regular ⟨.polynomial 28,[243, 10, 227],⟨areaIndex (2,5,9),true,(340201/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[240, 235, 12],⟨areaIndex (3,4,8),true,(37899/125000)⟩⟩, .regular ⟨.polynomial 30,[238, 236, 8],⟨areaIndex (3,5,8),true,(310829/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[272, 3, 269, 46, 183],⟨areaIndex (1,2,5),true,(51361/200000)⟩⟩, .regular ⟨.polynomial 3,[5, 45, 256, 8, 213],⟨areaIndex (1,2,3),true,(64507/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(64507/500000)⟩, ⟨areaIndex (1,2,5),true,(51361/200000)⟩, ⟨areaIndex (3,5,8),true,(310829/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(37899/125000)⟩, ⟨areaIndex (2,5,9),true,(340201/1000000)⟩, ⟨areaIndex (1,3,5),true,(35877/50000)⟩,
   ⟨areaIndex (1,2,4),true,(334503/1000000)⟩, ⟨areaIndex (0,5,7),false,(623031/1000000)⟩, ⟨areaIndex (2,3,5),true,(74413/100000)⟩,
   ⟨areaIndex (1,3,4),true,(712483/1000000)⟩, ⟨areaIndex (2,7,9),true,(146613/1000000)⟩, ⟨areaIndex (5,7,8),true,(124829/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[0, 242, 9, 251, 24],⟨areaIndex (1,3,9),true,(145881/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 240, 20, 245, 14],⟨areaIndex (1,3,7),true,(90201/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 241, 19, 243, 34],⟨areaIndex (2,3,7),true,(44513/250000)⟩⟩, .regular ⟨.polynomial 8,[275, 6, 268, 256, 220],⟨areaIndex (0,4,8),true,(559/5000)⟩⟩,
   .regular ⟨.polynomial 9,[155, 6, 268, 252, 186],⟨areaIndex (0,5,8),true,(21189/125000)⟩⟩, .regular ⟨.polynomial 36,[6, 7, 10, 253, 187],⟨areaIndex (1,5,8),true,(8079/50000)⟩⟩,
   .regular ⟨.polynomial 37,[255, 8, 254, 9, 33],⟨areaIndex (4,5,8),true,(113407/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 255, 246, 158, 267, 15, 27],⟨areaIndex (0,3,8),true,(9049/50000)⟩⟩,
   .regular ⟨.polynomial 52,[268, 12, 31, 159, 42, 256, 28],⟨areaIndex (0,8,9),true,(69403/500000)⟩⟩, .regular ⟨.polynomial 48,[282, 257, 273, 31, 280, 26, 225],⟨areaIndex (0,2,8),true,(36019/250000)⟩⟩,
   .regular ⟨.polynomial 11,[283, 26, 19, 270, 282, 249, 236],⟨areaIndex (1,7,8),true,(112659/1000000)⟩⟩, .regular ⟨.polynomial 12,[280, 22, 19, 271, 162, 250, 236],⟨areaIndex (2,7,8),true,(72227/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(72227/500000)⟩, ⟨areaIndex (1,7,8),true,(112659/1000000)⟩, ⟨areaIndex (0,2,8),true,(36019/250000)⟩,
   ⟨areaIndex (0,8,9),true,(69403/500000)⟩, ⟨areaIndex (0,3,8),true,(9049/50000)⟩, ⟨areaIndex (4,5,8),true,(113407/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(8079/50000)⟩, ⟨areaIndex (0,5,8),true,(21189/125000)⟩, ⟨areaIndex (0,4,8),true,(559/5000)⟩,
   ⟨areaIndex (2,3,7),true,(44513/250000)⟩, ⟨areaIndex (1,3,7),true,(90201/500000)⟩, ⟨areaIndex (1,3,9),true,(145881/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[12, 246, 21, 22, 18, 250, 36],⟨areaIndex (1,7,9),true,(210523/1000000)⟩⟩, .regular ⟨.polynomial 13,[258, 23, 39, 251, 21, 247, 37],⟨areaIndex (5,7,9),true,(78929/500000)⟩⟩,
   .regular ⟨.polynomial 42,[239, 6, 9],⟨areaIndex (3,5,8),false,(105929/200000)⟩⟩, .regular ⟨.polynomial 15,[11, 275, 31],⟨areaIndex (0,4,7),true,(40249/125000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 276, 27],⟨areaIndex (0,5,7),true,(387341/1000000)⟩⟩, .regular ⟨.polynomial 50,[36, 11, 19],⟨areaIndex (1,3,5),true,(89899/125000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 36, 250],⟨areaIndex (1,5,9),true,(42757/100000)⟩⟩, .regular ⟨.polynomial 44,[201, 267, 21],⟨areaIndex (2,3,8),false,(503171/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[269, 268, 13],⟨areaIndex (2,4,5),true,(299407/1000000)⟩⟩, .regular ⟨.polynomial 17,[262, 259, 7],⟨areaIndex (3,5,9),true,(171929/500000)⟩⟩,
   .regular ⟨.polynomial 21,[30],⟨areaIndex (3,4,5),false,(25587/100000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(700593/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(700593/1000000)⟩, ⟨areaIndex (3,4,5),false,(25587/100000)⟩, ⟨areaIndex (3,5,9),true,(171929/500000)⟩,
   ⟨areaIndex (2,4,5),true,(299407/1000000)⟩, ⟨areaIndex (2,3,8),false,(503171/1000000)⟩, ⟨areaIndex (1,5,9),true,(42757/100000)⟩,
   ⟨areaIndex (1,3,5),true,(89899/125000)⟩, ⟨areaIndex (0,5,7),true,(387341/1000000)⟩, ⟨areaIndex (0,4,7),true,(40249/125000)⟩,
   ⟨areaIndex (3,5,8),false,(105929/200000)⟩, ⟨areaIndex (5,7,9),true,(78929/500000)⟩, ⟨areaIndex (1,7,9),true,(210523/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[250, 27, 20, 16, 298, 24, 30],⟨areaIndex (1,2,8),true,(150049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[250, 266, 8, 37, 251, 287],⟨areaIndex (0,4,7),false,(17967/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[251, 267, 9, 38, 177, 208],⟨areaIndex (2,5,7),false,(305861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 43, 287, 23, 300, 36, 25],⟨areaIndex (1,3,8),true,(123821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[35, 39, 288, 23, 298, 9, 15],⟨areaIndex (1,8,9),true,(43729/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[36, 40, 289, 24, 298, 37, 26],⟨areaIndex (2,3,8),true,(277027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[252, 262, 21, 25, 14, 267, 264],⟨areaIndex (4,7,8),true,(29299/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[247, 33, 25, 3, 288, 282, 35],⟨areaIndex (2,8,9),true,(6193/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[214, 34, 280, 2, 33, 14],⟨areaIndex (1,5,8),true,(647/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[215, 35, 281, 3, 9, 10],⟨areaIndex (3,4,8),false,(19717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 3, 273, 278, 299, 26],⟨areaIndex (0,3,7),true,(82541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[240, 269, 273, 279, 37, 28, 267],⟨areaIndex (5,7,8),true,(31231/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(31231/250000)⟩, ⟨areaIndex (0,3,7),true,(82541/500000)⟩, ⟨areaIndex (3,4,8),false,(19717/40000)⟩,
   ⟨areaIndex (1,5,8),true,(647/4000)⟩, ⟨areaIndex (2,8,9),true,(6193/40000)⟩, ⟨areaIndex (4,7,8),true,(29299/250000)⟩,
   ⟨areaIndex (2,3,8),true,(277027/1000000)⟩, ⟨areaIndex (1,8,9),true,(43729/250000)⟩, ⟨areaIndex (1,3,8),true,(123821/500000)⟩,
   ⟨areaIndex (2,5,7),false,(305861/500000)⟩, ⟨areaIndex (0,4,7),false,(17967/31250)⟩, ⟨areaIndex (1,2,8),true,(150049/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 275, 277, 287, 40, 4],⟨areaIndex (2,7,9),true,(147261/1000000)⟩⟩, .regular ⟨.polynomial 0,[26, 276],⟨areaIndex (1,3,4),true,(712509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 277],⟨areaIndex (2,3,5),true,(46519/62500)⟩⟩, .regular ⟨.polynomial 25,[264, 4, 280],⟨areaIndex (0,5,7),false,(124411/200000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 293, 289],⟨areaIndex (1,2,4),true,(336049/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 8, 43],⟨areaIndex (1,3,5),true,(720221/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[290, 10, 274],⟨areaIndex (2,5,9),true,(13633/40000)⟩⟩, .regular ⟨.polynomial 29,[287, 282, 12],⟨areaIndex (3,4,8),true,(75799/250000)⟩⟩,
   .regular ⟨.polynomial 30,[285, 283, 8],⟨areaIndex (3,5,8),true,(77731/250000)⟩⟩, .regular ⟨.polynomial 33,[319, 3, 316, 45, 230],⟨areaIndex (1,2,5),true,(2581/10000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 45, 303, 8, 260],⟨areaIndex (1,2,3),true,(16203/125000)⟩⟩, .regular ⟨.polynomial 34,[0, 289, 9, 298, 23],⟨areaIndex (1,3,9),true,(73101/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(73101/500000)⟩, ⟨areaIndex (1,2,3),true,(16203/125000)⟩, ⟨areaIndex (1,2,5),true,(2581/10000)⟩,
   ⟨areaIndex (3,5,8),true,(77731/250000)⟩, ⟨areaIndex (3,4,8),true,(75799/250000)⟩, ⟨areaIndex (2,5,9),true,(13633/40000)⟩,
   ⟨areaIndex (1,3,5),true,(720221/1000000)⟩, ⟨areaIndex (1,2,4),true,(336049/1000000)⟩, ⟨areaIndex (0,5,7),false,(124411/200000)⟩,
   ⟨areaIndex (2,3,5),true,(46519/62500)⟩, ⟨areaIndex (1,3,4),true,(712509/1000000)⟩, ⟨areaIndex (2,7,9),true,(147261/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[10, 287, 20, 292, 14],⟨areaIndex (1,3,7),true,(181151/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 288, 19, 290, 34],⟨areaIndex (2,3,7),true,(89667/500000)⟩⟩,
   .regular ⟨.polynomial 8,[322, 6, 315, 303, 267],⟨areaIndex (0,4,8),true,(111801/1000000)⟩⟩, .regular ⟨.polynomial 9,[202, 6, 315, 299, 233],⟨areaIndex (0,5,8),true,(84771/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 7, 10, 300, 234],⟨areaIndex (1,5,8),true,(81163/500000)⟩⟩, .regular ⟨.polynomial 37,[302, 8, 301, 9, 33],⟨areaIndex (4,5,8),true,(56753/500000)⟩⟩,
   .regular ⟨.polynomial 53,[32, 44, 11, 46, 305, 2, 236],⟨areaIndex (0,8,9),true,(35003/250000)⟩⟩, .regular ⟨.polynomial 39,[20, 303, 294, 206, 315, 16, 28],⟨areaIndex (0,3,8),true,(36377/200000)⟩⟩,
   .regular ⟨.polynomial 11,[329, 25, 18, 316, 328, 295, 282],⟨areaIndex (1,7,8),true,(56331/500000)⟩⟩, .regular ⟨.polynomial 12,[326, 21, 18, 317, 208, 296, 282],⟨areaIndex (2,7,8),true,(289/2000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 292, 20, 21, 17, 296, 34],⟨areaIndex (1,7,9),true,(211581/1000000)⟩⟩, .regular ⟨.polynomial 42,[284, 3, 7],⟨areaIndex (3,5,8),false,(52871/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(52871/100000)⟩, ⟨areaIndex (1,7,9),true,(211581/1000000)⟩, ⟨areaIndex (2,7,8),true,(289/2000)⟩,
   ⟨areaIndex (1,7,8),true,(56331/500000)⟩, ⟨areaIndex (0,3,8),true,(36377/200000)⟩, ⟨areaIndex (0,8,9),true,(35003/250000)⟩,
   ⟨areaIndex (4,5,8),true,(56753/500000)⟩, ⟨areaIndex (1,5,8),true,(81163/500000)⟩, ⟨areaIndex (0,5,8),true,(84771/500000)⟩,
   ⟨areaIndex (0,4,8),true,(111801/1000000)⟩, ⟨areaIndex (2,3,7),true,(89667/500000)⟩, ⟨areaIndex (1,3,7),true,(181151/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[9, 320, 29],⟨areaIndex (0,4,7),true,(321997/1000000)⟩⟩, .regular ⟨.polynomial 16,[9, 321, 25],⟨areaIndex (0,5,7),true,(193733/500000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 9, 17],⟨areaIndex (1,3,5),true,(180223/250000)⟩⟩, .regular ⟨.polynomial 43,[10, 34, 295],⟨areaIndex (1,5,9),true,(215121/500000)⟩⟩,
   .regular ⟨.polynomial 44,[246, 312, 19],⟨areaIndex (2,3,8),false,(125769/250000)⟩⟩, .regular ⟨.polynomial 45,[314, 313, 11],⟨areaIndex (2,4,5),true,(149753/500000)⟩⟩,
   .regular ⟨.polynomial 21,[27],⟨areaIndex (3,4,5),false,(15981/62500)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,4),false,(350247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[294, 24, 17, 12, 342, 21, 27],⟨areaIndex (1,2,8),true,(18841/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[294, 310, 7, 34, 295, 331],⟨areaIndex (0,4,7),false,(286957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[295, 311, 8, 35, 221, 252],⟨areaIndex (2,5,7),false,(152679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 40, 331, 20, 344, 33, 22],⟨areaIndex (1,3,8),true,(49593/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(49593/200000)⟩, ⟨areaIndex (2,5,7),false,(152679/250000)⟩, ⟨areaIndex (0,4,7),false,(286957/500000)⟩,
   ⟨areaIndex (1,2,8),true,(18841/125000)⟩, ⟨areaIndex (2,3,4),false,(350247/500000)⟩, ⟨areaIndex (3,4,5),false,(15981/62500)⟩,
   ⟨areaIndex (2,4,5),true,(149753/500000)⟩, ⟨areaIndex (2,3,8),false,(125769/250000)⟩, ⟨areaIndex (1,5,9),true,(215121/500000)⟩,
   ⟨areaIndex (1,3,5),true,(180223/250000)⟩, ⟨areaIndex (0,5,7),true,(193733/500000)⟩, ⟨areaIndex (0,4,7),true,(321997/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[32, 36, 332, 20, 342, 8, 13],⟨areaIndex (1,8,9),true,(87869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[33, 37, 333, 21, 342, 34, 23],⟨areaIndex (2,3,8),true,(69513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[296, 306, 19, 22, 13, 311, 308],⟨areaIndex (4,7,8),true,(117197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[291, 30, 22, 3, 332, 326, 32],⟨areaIndex (2,8,9),true,(155061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[258, 31, 324, 2, 30, 13],⟨areaIndex (1,5,8),true,(32479/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[259, 32, 325, 3, 9, 10],⟨areaIndex (3,4,8),false,(49231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 3, 317, 322, 343, 22],⟨areaIndex (0,3,7),true,(165459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[284, 313, 317, 323, 34, 25, 311],⟨areaIndex (5,7,8),true,(2499/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[20, 0, 319, 321, 331, 37, 4],⟨areaIndex (2,7,9),true,(36877/250000)⟩⟩, .regular ⟨.polynomial 0,[24, 320],⟨areaIndex (1,3,4),true,(11133/15625)⟩⟩,
   .regular ⟨.polynomial 24,[24, 321],⟨areaIndex (2,3,5),true,(14887/20000)⟩⟩, .regular ⟨.polynomial 25,[308, 4, 324],⟨areaIndex (0,5,7),false,(310839/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(310839/500000)⟩, ⟨areaIndex (2,3,5),true,(14887/20000)⟩, ⟨areaIndex (1,3,4),true,(11133/15625)⟩,
   ⟨areaIndex (2,7,9),true,(36877/250000)⟩, ⟨areaIndex (5,7,8),true,(2499/20000)⟩, ⟨areaIndex (0,3,7),true,(165459/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(49231/100000)⟩, ⟨areaIndex (1,5,8),true,(32479/200000)⟩, ⟨areaIndex (2,8,9),true,(155061/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(117197/1000000)⟩, ⟨areaIndex (2,3,8),true,(69513/250000)⟩, ⟨areaIndex (1,8,9),true,(87869/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 54,[33, 344, 9],⟨areaIndex (0,4,7),true,(160999/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 338, 334],⟨areaIndex (1,2,4),true,(42091/125000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 9, 41],⟨areaIndex (1,3,5),true,(180321/250000)⟩⟩, .regular ⟨.polynomial 28,[335, 11, 319],⟨areaIndex (2,5,9),true,(341061/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[332, 327, 13],⟨areaIndex (3,4,8),true,(303197/1000000)⟩⟩, .regular ⟨.polynomial 30,[330, 328, 9],⟨areaIndex (3,5,8),true,(6219/20000)⟩⟩,
   .regular ⟨.polynomial 33,[364, 3, 361, 43, 275],⟨areaIndex (1,2,5),true,(258609/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 43, 348, 9, 305],⟨areaIndex (1,2,3),true,(129857/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 334, 10, 343, 24],⟨areaIndex (1,3,9),true,(36579/250000)⟩⟩, .regular ⟨.polynomial 7,[11, 332, 21, 337, 15],⟨areaIndex (1,3,7),true,(181439/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 333, 20, 335, 34],⟨areaIndex (2,3,7),true,(562/3125)⟩⟩, .regular ⟨.polynomial 9,[246, 5, 359, 343, 277],⟨areaIndex (0,5,8),true,(169551/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(169551/1000000)⟩, ⟨areaIndex (2,3,7),true,(562/3125)⟩, ⟨areaIndex (1,3,7),true,(181439/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(36579/250000)⟩, ⟨areaIndex (1,2,3),true,(129857/1000000)⟩, ⟨areaIndex (1,2,5),true,(258609/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(6219/20000)⟩, ⟨areaIndex (3,4,8),true,(303197/1000000)⟩, ⟨areaIndex (2,5,9),true,(341061/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(180321/250000)⟩, ⟨areaIndex (1,2,4),true,(42091/125000)⟩, ⟨areaIndex (0,4,7),true,(160999/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[5, 6, 9, 344, 278],⟨areaIndex (1,5,8),true,(162617/1000000)⟩⟩, .regular ⟨.polynomial 37,[346, 7, 345, 8, 32],⟨areaIndex (4,5,8),true,(28383/250000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 346, 337, 249, 358, 15, 27],⟨areaIndex (0,3,8),true,(182249/1000000)⟩⟩, .regular ⟨.polynomial 11,[372, 24, 17, 359, 371, 338, 325],⟨areaIndex (1,7,8),true,(112663/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[369, 20, 17, 360, 251, 339, 325],⟨areaIndex (2,7,8),true,(2258/15625)⟩⟩, .regular ⟨.polynomial 41,[9, 335, 19, 20, 15, 339, 33],⟨areaIndex (1,7,9),true,(13249/62500)⟩⟩,
   .regular ⟨.polynomial 42,[327, 3, 6],⟨areaIndex (3,5,8),false,(528337/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 363, 23],⟨areaIndex (0,5,7),true,(387501/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[321, 357, 15],⟨areaIndex (1,3,8),false,(15033/31250)⟩⟩, .regular ⟨.polynomial 50,[33, 8, 15],⟨areaIndex (1,3,5),true,(180383/250000)⟩⟩,
   .regular ⟨.polynomial 56,[359, 6, 31],⟨areaIndex (1,4,7),true,(16143/50000)⟩⟩, .regular ⟨.polynomial 43,[10, 34, 339],⟨areaIndex (1,5,9),true,(86271/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(86271/200000)⟩, ⟨areaIndex (1,4,7),true,(16143/50000)⟩, ⟨areaIndex (1,3,5),true,(180383/250000)⟩,
   ⟨areaIndex (1,3,8),false,(15033/31250)⟩, ⟨areaIndex (0,5,7),true,(387501/1000000)⟩, ⟨areaIndex (3,5,8),false,(528337/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(13249/62500)⟩, ⟨areaIndex (2,7,8),true,(2258/15625)⟩, ⟨areaIndex (1,7,8),true,(112663/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(182249/1000000)⟩, ⟨areaIndex (4,5,8),true,(28383/250000)⟩, ⟨areaIndex (1,5,8),true,(162617/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[290, 356, 18],⟨areaIndex (2,3,8),false,(10061/20000)⟩⟩, .regular ⟨.polynomial 45,[358, 357, 11],⟨areaIndex (2,4,5),true,(74883/250000)⟩⟩,
   .regular ⟨.polynomial 21,[27],⟨areaIndex (3,4,5),false,(5113/20000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (2,3,4),false,(175117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[338, 23, 61, 13, 386, 20, 26],⟨areaIndex (1,2,8),true,(151013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[338, 354, 9, 34, 339, 375],⟨areaIndex (0,4,7),false,(114703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[339, 355, 10, 35, 265, 296],⟨areaIndex (2,5,7),false,(76291/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 40, 375, 64, 388, 33, 21],⟨areaIndex (1,3,8),true,(248089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[32, 36, 376, 20, 386, 8, 14],⟨areaIndex (1,8,9),true,(88033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[33, 37, 377, 21, 386, 34, 22],⟨areaIndex (2,3,8),true,(5569/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[335, 362, 11, 24, 335],⟨areaIndex (1,3,7),false,(461393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[336, 30, 372, 3, 393, 349, 348],⟨areaIndex (0,2,8),false,(259081/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(259081/500000)⟩, ⟨areaIndex (1,3,7),false,(461393/1000000)⟩, ⟨areaIndex (2,3,8),true,(5569/20000)⟩,
   ⟨areaIndex (1,8,9),true,(88033/500000)⟩, ⟨areaIndex (1,3,8),true,(248089/1000000)⟩, ⟨areaIndex (2,5,7),false,(76291/125000)⟩,
   ⟨areaIndex (0,4,7),false,(114703/200000)⟩, ⟨areaIndex (1,2,8),true,(151013/1000000)⟩, ⟨areaIndex (2,3,4),false,(175117/250000)⟩,
   ⟨areaIndex (3,4,5),false,(5113/20000)⟩, ⟨areaIndex (2,4,5),true,(74883/250000)⟩, ⟨areaIndex (2,3,8),false,(10061/20000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[337, 31, 373, 4, 390, 344, 343],⟨areaIndex (0,8,9),false,(266971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[338, 32, 374, 5, 342, 341],⟨areaIndex (1,2,8),false,(499041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[339, 33, 375, 6, 337, 336],⟨areaIndex (1,8,9),false,(562339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[339, 33, 26, 7, 380, 374, 35],⟨areaIndex (2,8,9),true,(9697/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[306, 34, 372, 6, 33, 18],⟨areaIndex (1,5,8),true,(81321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[307, 35, 373, 7, 13, 14],⟨areaIndex (3,4,8),false,(246043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 51, 365, 370, 391, 27],⟨areaIndex (0,3,7),true,(165603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 52, 366, 371, 45, 11],⟨areaIndex (1,3,7),true,(36309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[333, 362, 366, 372, 38, 30, 360],⟨areaIndex (5,7,8),true,(124957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[26, 0, 368, 370, 380, 41, 5],⟨areaIndex (2,7,9),true,(36901/250000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 369],⟨areaIndex (1,3,4),true,(712513/1000000)⟩⟩, .regular ⟨.polynomial 24,[30, 370],⟨areaIndex (2,3,5),true,(372181/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(372181/500000)⟩, ⟨areaIndex (1,3,4),true,(712513/1000000)⟩, ⟨areaIndex (2,7,9),true,(36901/250000)⟩,
   ⟨areaIndex (5,7,8),true,(124957/1000000)⟩, ⟨areaIndex (1,3,7),true,(36309/200000)⟩, ⟨areaIndex (0,3,7),true,(165603/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(246043/500000)⟩, ⟨areaIndex (1,5,8),true,(81321/500000)⟩, ⟨areaIndex (2,8,9),true,(9697/62500)⟩,
   ⟨areaIndex (1,8,9),false,(562339/1000000)⟩, ⟨areaIndex (1,2,8),false,(499041/1000000)⟩, ⟨areaIndex (0,8,9),false,(266971/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[357, 5, 373],⟨areaIndex (0,5,7),false,(310767/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 386, 382],⟨areaIndex (1,2,4),true,(337013/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 9, 44],⟨areaIndex (1,3,5),true,(721681/1000000)⟩⟩, .regular ⟨.polynomial 28,[383, 11, 367],⟨areaIndex (2,5,9),true,(10661/31250)⟩⟩,
   .regular ⟨.polynomial 30,[377, 375, 7],⟨areaIndex (3,5,8),true,(310957/1000000)⟩⟩, .regular ⟨.polynomial 33,[411, 2, 408, 45, 322],⟨areaIndex (1,2,5),true,(647/2500)⟩⟩,
   .regular ⟨.polynomial 3,[4, 45, 395, 7, 352],⟨areaIndex (1,2,3),true,(129947/1000000)⟩⟩, .regular ⟨.polynomial 5,[408, 381, 404, 390, 27],⟨areaIndex (0,3,9),true,(191839/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 382, 9, 391, 28],⟨areaIndex (1,3,9),true,(146357/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 380, 23, 382, 38],⟨areaIndex (2,3,7),true,(180039/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[293, 5, 406, 390, 324],⟨areaIndex (0,5,8),true,(169553/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 6, 8, 391, 325],⟨areaIndex (1,5,8),true,(6509/40000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(6509/40000)⟩, ⟨areaIndex (0,5,8),true,(169553/1000000)⟩, ⟨areaIndex (2,3,7),true,(180039/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(146357/1000000)⟩, ⟨areaIndex (0,3,9),true,(191839/1000000)⟩, ⟨areaIndex (1,2,3),true,(129947/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(647/2500)⟩, ⟨areaIndex (3,5,8),true,(310957/1000000)⟩, ⟨areaIndex (2,5,9),true,(10661/31250)⟩,
   ⟨areaIndex (1,3,5),true,(721681/1000000)⟩, ⟨areaIndex (1,2,4),true,(337013/1000000)⟩, ⟨areaIndex (0,5,7),false,(310767/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 37,[393, 7, 392, 55, 35],⟨areaIndex (4,5,8),true,(5677/50000)⟩⟩, .regular ⟨.polynomial 39,[18, 393, 384, 296, 405, 13, 30],⟨areaIndex (0,3,8),true,(182389/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[415, 17, 14, 406, 297, 385, 371],⟨areaIndex (2,7,8),true,(28903/200000)⟩⟩, .regular ⟨.polynomial 41,[8, 381, 16, 17, 13, 385, 35],⟨areaIndex (1,7,9),true,(212139/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[373, 2, 5],⟨areaIndex (3,5,8),false,(105639/200000)⟩⟩, .regular ⟨.polynomial 16,[6, 409, 20],⟨areaIndex (0,5,7),true,(38751/100000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 6, 13],⟨areaIndex (1,3,5),true,(721771/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 34, 383],⟨areaIndex (1,5,9),true,(431791/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[334, 400, 15],⟨areaIndex (2,3,8),false,(503043/1000000)⟩⟩, .regular ⟨.polynomial 45,[402, 401, 8],⟨areaIndex (2,4,5),true,(14977/50000)⟩⟩,
   .regular ⟨.polynomial 57,[23],⟨areaIndex (0,1,4),false,(287487/1000000)⟩⟩, .regular ⟨.polynomial 21,[23],⟨areaIndex (3,4,5),false,(127819/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(127819/500000)⟩, ⟨areaIndex (0,1,4),false,(287487/1000000)⟩, ⟨areaIndex (2,4,5),true,(14977/50000)⟩,
   ⟨areaIndex (2,3,8),false,(503043/1000000)⟩, ⟨areaIndex (1,5,9),true,(431791/1000000)⟩, ⟨areaIndex (1,3,5),true,(721771/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(38751/100000)⟩, ⟨areaIndex (3,5,8),false,(105639/200000)⟩, ⟨areaIndex (1,7,9),true,(212139/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(28903/200000)⟩, ⟨areaIndex (0,3,8),true,(182389/1000000)⟩, ⟨areaIndex (4,5,8),true,(5677/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(35023/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[383, 68, 106, 11, 431, 18, 23],⟨areaIndex (1,2,8),true,(18891/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[383, 399, 8, 31, 384, 420],⟨areaIndex (0,4,7),false,(573363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[384, 400, 9, 32, 310, 341],⟨areaIndex (2,5,7),false,(610179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 85, 420, 109, 433, 29, 32],⟨areaIndex (1,3,8),true,(31017/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[28, 32, 421, 18, 431, 9, 13],⟨areaIndex (1,8,9),true,(88097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[29, 33, 422, 19, 431, 30, 20],⟨areaIndex (2,3,8),true,(55721/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[379, 26, 19, 2, 420, 414, 27],⟨areaIndex (2,8,9),true,(77593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[346, 27, 412, 1, 26, 13],⟨areaIndex (1,5,8),true,(81367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[347, 28, 413, 2, 8, 9],⟨areaIndex (3,4,8),false,(492001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 91, 405, 410, 431, 20],⟨areaIndex (0,3,7),true,(82829/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 92, 406, 411, 36, 6],⟨areaIndex (1,3,7),true,(36317/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(36317/200000)⟩, ⟨areaIndex (0,3,7),true,(82829/500000)⟩, ⟨areaIndex (3,4,8),false,(492001/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(81367/500000)⟩, ⟨areaIndex (2,8,9),true,(77593/500000)⟩, ⟨areaIndex (2,3,8),true,(55721/200000)⟩,
   ⟨areaIndex (1,8,9),true,(88097/500000)⟩, ⟨areaIndex (1,3,8),true,(31017/125000)⟩, ⟨areaIndex (2,5,7),false,(610179/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(573363/1000000)⟩, ⟨areaIndex (1,2,8),true,(18891/125000)⟩, ⟨areaIndex (2,3,4),false,(35023/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[373, 402, 406, 412, 36, 14, 32],⟨areaIndex (2,5,7),true,(91181/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[374, 403, 407, 413, 32, 24, 401],⟨areaIndex (5,7,8),true,(124959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[21, 0, 409, 411, 38, 7],⟨areaIndex (2,3,7),true,(36023/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[22, 1, 410, 412, 422, 35, 7],⟨areaIndex (2,7,9),true,(147641/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[25, 411],⟨areaIndex (2,3,5),true,(148873/200000)⟩⟩, .regular ⟨.polynomial 25,[398, 6, 414],⟨areaIndex (0,5,7),false,(621479/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[31, 434, 4],⟨areaIndex (0,5,7),true,(48439/125000)⟩⟩, .regular ⟨.polynomial 26,[17, 428, 424],⟨areaIndex (1,2,4),true,(42141/125000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 11, 39],⟨areaIndex (1,3,5),true,(721827/1000000)⟩⟩, .regular ⟨.polynomial 28,[425, 13, 409],⟨areaIndex (2,5,9),true,(170593/500000)⟩⟩,
   .regular ⟨.polynomial 30,[419, 417, 8],⟨areaIndex (3,5,8),true,(310959/1000000)⟩⟩, .regular ⟨.polynomial 59,[364, 402, 451, 39, 444],⟨areaIndex (0,1,9),false,(357497/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,9),false,(357497/1000000)⟩, ⟨areaIndex (3,5,8),true,(310959/1000000)⟩, ⟨areaIndex (2,5,9),true,(170593/500000)⟩,
   ⟨areaIndex (1,3,5),true,(721827/1000000)⟩, ⟨areaIndex (1,2,4),true,(42141/125000)⟩, ⟨areaIndex (0,5,7),true,(48439/125000)⟩,
   ⟨areaIndex (0,5,7),false,(621479/1000000)⟩, ⟨areaIndex (2,3,5),true,(148873/200000)⟩, ⟨areaIndex (2,7,9),true,(147641/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(36023/200000)⟩, ⟨areaIndex (5,7,8),true,(124959/1000000)⟩, ⟨areaIndex (2,5,7),true,(91181/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 33,[454, 3, 451, 41, 365],⟨areaIndex (1,2,5),true,(32359/125000)⟩⟩, .regular ⟨.polynomial 3,[5, 40, 438, 50, 395],⟨areaIndex (1,2,3),true,(129981/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[451, 424, 447, 433, 25],⟨areaIndex (0,3,9),true,(191841/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 425, 52, 434, 26],⟨areaIndex (1,3,9),true,(36593/250000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 5, 7, 432, 366],⟨areaIndex (1,5,8),true,(32553/200000)⟩⟩, .regular ⟨.polynomial 37,[434, 6, 433, 96, 32],⟨areaIndex (4,5,8),true,(113541/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 434, 425, 337, 446, 13, 26],⟨areaIndex (0,3,8),true,(91221/500000)⟩⟩, .regular ⟨.polynomial 48,[460, 435, 451, 29, 458, 24, 403],⟨areaIndex (0,2,8),true,(9143/62500)⟩⟩,
   .regular ⟨.polynomial 46,[15, 422, 10, 432, 439, 425, 372],⟨areaIndex (2,4,7),true,(27849/200000)⟩⟩, .regular ⟨.polynomial 12,[458, 19, 16, 449, 340, 428, 414],⟨areaIndex (2,7,8),true,(36129/250000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 424, 59, 18, 14, 428, 33],⟨areaIndex (1,7,9),true,(212199/1000000)⟩⟩, .regular ⟨.polynomial 13,[436, 19, 37, 429, 18, 425, 34],⟨areaIndex (5,7,9),true,(158201/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(158201/1000000)⟩, ⟨areaIndex (1,7,9),true,(212199/1000000)⟩, ⟨areaIndex (2,7,8),true,(36129/250000)⟩,
   ⟨areaIndex (2,4,7),true,(27849/200000)⟩, ⟨areaIndex (0,2,8),true,(9143/62500)⟩, ⟨areaIndex (0,3,8),true,(91221/500000)⟩,
   ⟨areaIndex (4,5,8),true,(113541/1000000)⟩, ⟨areaIndex (1,5,8),true,(32553/200000)⟩, ⟨areaIndex (1,3,9),true,(36593/250000)⟩,
   ⟨areaIndex (0,3,9),true,(191841/1000000)⟩, ⟨areaIndex (1,2,3),true,(129981/1000000)⟩, ⟨areaIndex (1,2,5),true,(32359/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[457, 417, 36],⟨areaIndex (0,4,5),false,(17671/40000)⟩⟩, .regular ⟨.polynomial 42,[418, 6, 50],⟨areaIndex (3,5,8),false,(264071/500000)⟩⟩,
   .regular ⟨.polynomial 50,[33, 9, 15],⟨areaIndex (1,3,5),true,(36093/50000)⟩⟩, .regular ⟨.polynomial 43,[10, 33, 427],⟨areaIndex (1,5,9),true,(431959/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[378, 444, 17],⟨areaIndex (2,3,8),false,(503041/1000000)⟩⟩, .regular ⟨.polynomial 45,[446, 445, 11],⟨areaIndex (2,4,5),true,(299541/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[439, 436, 6],⟨areaIndex (3,5,9),true,(344201/1000000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (3,4,5),false,(51127/200000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (2,3,4),false,(700459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[427, 445, 116, 34, 386, 46],⟨areaIndex (0,1,7),false,(268323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[428, 113, 151, 15, 387, 47],⟨areaIndex (0,1,8),false,(95539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[429, 114, 152, 16, 477, 21, 27],⟨areaIndex (1,2,8),true,(151173/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(151173/1000000)⟩, ⟨areaIndex (0,1,8),false,(95539/500000)⟩, ⟨areaIndex (0,1,7),false,(268323/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(700459/1000000)⟩, ⟨areaIndex (3,4,5),false,(51127/200000)⟩, ⟨areaIndex (3,5,9),true,(344201/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(299541/1000000)⟩, ⟨areaIndex (2,3,8),false,(503041/1000000)⟩, ⟨areaIndex (1,5,9),true,(431959/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(36093/50000)⟩, ⟨areaIndex (3,5,8),false,(264071/500000)⟩, ⟨areaIndex (0,4,5),false,(17671/40000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[429, 445, 29, 37, 430, 466],⟨areaIndex (0,4,7),false,(114661/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[430, 446, 30, 38, 356, 387],⟨areaIndex (2,5,7),false,(610123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[431, 27, 63, 19, 13, 6],⟨areaIndex (4,5,8),false,(157171/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[2, 132, 467, 156, 480, 76, 39],⟨areaIndex (1,3,8),true,(124077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[34, 38, 468, 65, 478, 12, 17],⟨areaIndex (1,8,9),true,(88121/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[35, 39, 469, 66, 478, 36, 38],⟨areaIndex (2,3,8),true,(34833/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[427, 454, 103, 42, 431, 9],⟨areaIndex (2,3,7),false,(441981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[427, 32, 26, 3, 468, 462, 33],⟨areaIndex (2,8,9),true,(155199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[11, 456, 23, 41, 478, 436, 435],⟨areaIndex (0,7,9),false,(366223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[12, 457, 24, 42, 434, 433],⟨areaIndex (1,2,7),false,(656591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[396, 455, 45, 43, 488, 487, 485],⟨areaIndex (0,1,7),true,(116387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[397, 36, 463, 5, 34, 20],⟨areaIndex (1,5,8),true,(162769/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(162769/1000000)⟩, ⟨areaIndex (0,1,7),true,(116387/1000000)⟩, ⟨areaIndex (1,2,7),false,(656591/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(366223/500000)⟩, ⟨areaIndex (2,8,9),true,(155199/1000000)⟩, ⟨areaIndex (2,3,7),false,(441981/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(34833/125000)⟩, ⟨areaIndex (1,8,9),true,(88121/500000)⟩, ⟨areaIndex (1,3,8),true,(124077/500000)⟩,
   ⟨areaIndex (4,5,8),false,(157171/500000)⟩, ⟨areaIndex (2,5,7),false,(610123/1000000)⟩, ⟨areaIndex (0,4,7),false,(114661/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[398, 37, 464, 6, 15, 16],⟨areaIndex (3,4,8),false,(491971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[399, 38, 465, 7, 427, 401],⟨areaIndex (3,8,9),false,(587543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 143, 457, 462, 483, 31],⟨areaIndex (0,3,7),true,(82839/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[2, 144, 458, 463, 88, 11],⟨areaIndex (1,3,7),true,(227/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[3, 145, 459, 464, 20, 13],⟨areaIndex (4,5,7),false,(30117/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[426, 455, 459, 465, 48, 23, 43],⟨areaIndex (2,5,7),true,(36473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[427, 456, 460, 466, 43, 36, 454],⟨areaIndex (5,7,8),true,(781/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[29, 0, 462, 464, 50, 13],⟨areaIndex (2,3,7),true,(11259/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[30, 1, 463, 465, 23, 26, 473],⟨areaIndex (2,4,7),false,(384651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[31, 2, 464, 466, 476, 47, 13],⟨areaIndex (2,7,9),true,(29531/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,5,9, true⟩,[32, 3, 465, 467, 410, 458],⟨areaIndex (5,7,9),false,(493549/1000000)⟩⟩, .regular ⟨.polynomial 24,[37, 466],⟨areaIndex (2,3,5),true,(372183/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(372183/500000)⟩, ⟨areaIndex (5,7,9),false,(493549/1000000)⟩, ⟨areaIndex (2,7,9),true,(29531/200000)⟩,
   ⟨areaIndex (2,4,7),false,(384651/1000000)⟩, ⟨areaIndex (2,3,7),true,(11259/62500)⟩, ⟨areaIndex (5,7,8),true,(781/6250)⟩,
   ⟨areaIndex (2,5,7),true,(36473/100000)⟩, ⟨areaIndex (4,5,7),false,(30117/125000)⟩, ⟨areaIndex (1,3,7),true,(227/1250)⟩,
   ⟨areaIndex (0,3,7),true,(82839/500000)⟩, ⟨areaIndex (3,8,9),false,(587543/1000000)⟩, ⟨areaIndex (3,4,8),false,(491971/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 25,[453, 9, 469],⟨areaIndex (0,5,7),false,(621459/1000000)⟩⟩, .regular ⟨.polynomial 26,[25, 482, 478],⟨areaIndex (1,2,4),true,(337173/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 14, 51],⟨areaIndex (1,3,5),true,(360941/500000)⟩⟩, .regular ⟨.polynomial 61,[7, 42, 475],⟨areaIndex (2,3,4),true,(412389/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[480, 20, 464],⟨areaIndex (2,5,9),true,(341199/1000000)⟩⟩, .regular ⟨.polynomial 30,[474, 472, 10],⟨areaIndex (3,5,8),true,(3887/12500)⟩⟩,
   .regular ⟨.polynomial 33,[508, 3, 505, 52, 419],⟨areaIndex (1,2,5),true,(258899/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 51, 492, 104, 449],⟨areaIndex (1,2,3),true,(64997/500000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 3, 487, 38, 418],⟨areaIndex (2,4,9),true,(185847/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 479, 106, 488, 36],⟨areaIndex (1,3,9),true,(73189/500000)⟩⟩,
   .regular ⟨.polynomial 9,[389, 4, 502, 486, 420],⟨areaIndex (0,5,8),true,(84777/500000)⟩⟩, .regular ⟨.polynomial 36,[4, 5, 8, 487, 421],⟨areaIndex (1,5,8),true,(8139/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(8139/50000)⟩, ⟨areaIndex (0,5,8),true,(84777/500000)⟩, ⟨areaIndex (1,3,9),true,(73189/500000)⟩,
   ⟨areaIndex (2,4,9),true,(185847/1000000)⟩, ⟨areaIndex (1,2,3),true,(64997/500000)⟩, ⟨areaIndex (1,2,5),true,(258899/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(3887/12500)⟩, ⟨areaIndex (2,5,9),true,(341199/1000000)⟩, ⟨areaIndex (2,3,4),true,(412389/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(360941/500000)⟩, ⟨areaIndex (1,2,4),true,(337173/1000000)⟩, ⟨areaIndex (0,5,7),false,(621459/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 63,[42, 41, 7, 485, 422],⟨areaIndex (4,5,9),true,(148659/1000000)⟩⟩, .regular ⟨.polynomial 37,[490, 7, 489, 152, 44],⟨areaIndex (4,5,8),true,(56771/500000)⟩⟩,
   .regular ⟨.polynomial 53,[43, 54, 9, 55, 493, 3, 424],⟨areaIndex (0,8,9),true,(35383/250000)⟩⟩, .regular ⟨.polynomial 39,[24, 491, 482, 394, 503, 15, 37],⟨areaIndex (0,3,8),true,(91231/500000)⟩⟩,
   .regular ⟨.polynomial 48,[517, 492, 508, 40, 515, 34, 460],⟨areaIndex (0,2,8),true,(5853/40000)⟩⟩, .regular ⟨.polynomial 46,[429, 20, 12, 489, 496, 482, 17],⟨areaIndex (4,7,9),false,(70501/200000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 480, 13, 490, 497, 483, 430],⟨areaIndex (2,4,7),true,(139247/1000000)⟩⟩, .regular ⟨.polynomial 64,[48, 496, 14, 158, 498, 5, 429],⟨areaIndex (4,8,9),true,(5031/31250)⟩⟩,
   .regular ⟨.polynomial 49,[517, 482, 513, 22, 516, 486, 47],⟨areaIndex (0,7,9),true,(45363/200000)⟩⟩, .regular ⟨.polynomial 41,[13, 483, 118, 23, 19, 487, 48],⟨areaIndex (1,7,9),true,(212221/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[495, 24, 52, 488, 22, 484, 49],⟨areaIndex (5,7,9),true,(158203/1000000)⟩⟩, .regular ⟨.polynomial 60,[516, 476, 51],⟨areaIndex (0,4,5),false,(110443/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(110443/250000)⟩, ⟨areaIndex (5,7,9),true,(158203/1000000)⟩, ⟨areaIndex (1,7,9),true,(212221/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(45363/200000)⟩, ⟨areaIndex (4,8,9),true,(5031/31250)⟩, ⟨areaIndex (2,4,7),true,(139247/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(70501/200000)⟩, ⟨areaIndex (0,2,8),true,(5853/40000)⟩, ⟨areaIndex (0,3,8),true,(91231/500000)⟩,
   ⟨areaIndex (0,8,9),true,(35383/250000)⟩, ⟨areaIndex (4,5,8),true,(56771/500000)⟩, ⟨areaIndex (4,5,9),true,(148659/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 42,[477, 8, 18],⟨areaIndex (0,5,8),false,(77343/200000)⟩⟩, .regular ⟨.polynomial 42,[478, 14, 19],⟨areaIndex (0,3,8),false,(399623/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[479, 10, 15],⟨areaIndex (3,5,8),false,(528121/1000000)⟩⟩, .regular ⟨.polynomial 65,[204, 12, 7],⟨areaIndex (0,4,9),true,(16573/40000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 516, 33],⟨areaIndex (0,5,7),true,(193757/500000)⟩⟩, .regular ⟨.polynomial 66,[18, 14, 489],⟨areaIndex (0,5,9),true,(202043/500000)⟩⟩,
   .regular ⟨.polynomial 67,[127, 474, 58],⟨areaIndex (1,4,5),false,(533293/1000000)⟩⟩, .regular ⟨.polynomial 50,[51, 19, 25],⟨areaIndex (1,3,5),true,(360947/500000)⟩⟩,
   .regular ⟨.polynomial 68,[513, 51, 12],⟨areaIndex (1,4,9),true,(215117/500000)⟩⟩, .regular ⟨.polynomial 69,[21, 161, 38],⟨areaIndex (1,5,7),true,(400403/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 53, 494],⟨areaIndex (1,5,9),true,(216011/500000)⟩⟩, .regular ⟨.polynomial 47,[39, 16, 507],⟨areaIndex (2,3,4),true,(412391/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(412391/1000000)⟩, ⟨areaIndex (1,5,9),true,(216011/500000)⟩, ⟨areaIndex (1,5,7),true,(400403/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(215117/500000)⟩, ⟨areaIndex (1,3,5),true,(360947/500000)⟩, ⟨areaIndex (1,4,5),false,(533293/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(202043/500000)⟩, ⟨areaIndex (0,5,7),true,(193757/500000)⟩, ⟨areaIndex (0,4,9),true,(16573/40000)⟩,
   ⟨areaIndex (3,5,8),false,(528121/1000000)⟩, ⟨areaIndex (0,3,8),false,(399623/1000000)⟩, ⟨areaIndex (0,5,8),false,(77343/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 44,[446, 512, 30],⟨areaIndex (2,3,8),false,(1572/3125)⟩⟩, .regular ⟨.polynomial 45,[514, 513, 23],⟨areaIndex (2,4,5),true,(149771/500000)⟩⟩,
   .regular ⟨.polynomial 70,[507, 11, 505],⟨areaIndex (5,7,8),false,(342121/1000000)⟩⟩, .regular ⟨.polynomial 17,[508, 505, 16],⟨areaIndex (3,5,9),true,(344203/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[2],⟨areaIndex (2,4,9),false,(350229/500000)⟩⟩, .support 72 ⟨areaIndex (0,1,5), areaIndex (0,5,8), areaIndex (0,1,8), (1023/1000)⟩ [66, 16] ⟨areaIndex (0,1,5),false,(30721/100000)⟩,
   .regular ⟨.polynomial 21,[42],⟨areaIndex (3,4,5),false,(127817/500000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (2,4,5),false,(587609/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (2,3,4),false,(350229/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[502, 522, 222, 28, 24, 47, 507],⟨areaIndex (7,8,9),true,(115027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[500, 185, 223, 30, 548, 38, 44],⟨areaIndex (1,2,8),true,(15119/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,3, true⟩,[500, 516, 18, 56, 500],⟨areaIndex (0,3,7),false,(399623/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(399623/1000000)⟩, ⟨areaIndex (1,2,8),true,(15119/100000)⟩, ⟨areaIndex (7,8,9),true,(115027/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(350229/500000)⟩, ⟨areaIndex (2,4,5),false,(587609/1000000)⟩, ⟨areaIndex (3,4,5),false,(127817/500000)⟩,
   ⟨areaIndex (0,1,5),false,(30721/100000)⟩, ⟨areaIndex (2,4,9),false,(350229/500000)⟩, ⟨areaIndex (3,5,9),true,(344203/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(342121/1000000)⟩, ⟨areaIndex (2,4,5),true,(149771/500000)⟩, ⟨areaIndex (2,3,8),false,(1572/3125)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[501, 517, 19, 57, 502, 538],⟨areaIndex (0,4,7),false,(143321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[502, 518, 20, 58, 549, 494, 531],⟨areaIndex (1,4,7),false,(581559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[503, 519, 21, 59, 549, 494],⟨areaIndex (1,5,7),false,(344663/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[504, 520, 22, 60, 430, 461],⟨areaIndex (2,5,7),false,(305051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[505, 46, 41, 36, 506, 542],⟨areaIndex (0,4,8),false,(348351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[506, 47, 42, 37, 553, 498, 535],⟨areaIndex (1,4,8),false,(317541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[507, 48, 43, 38, 553, 498],⟨areaIndex (1,5,8),false,(100551/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[508, 49, 44, 39, 434, 465],⟨areaIndex (2,5,8),false,(297121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[509, 50, 45, 40, 32, 13],⟨areaIndex (4,5,8),false,(31433/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[8, 210, 545, 234, 558, 154, 65],⟨areaIndex (1,3,8),true,(1551/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[57, 63, 546, 47, 556, 23, 36],⟨areaIndex (1,8,9),true,(176261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[58, 64, 547, 48, 556, 59, 63],⟨areaIndex (2,3,8),true,(139343/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(139343/500000)⟩, ⟨areaIndex (1,8,9),true,(176261/1000000)⟩, ⟨areaIndex (1,3,8),true,(1551/6250)⟩,
   ⟨areaIndex (4,5,8),false,(31433/100000)⟩, ⟨areaIndex (2,5,8),false,(297121/1000000)⟩, ⟨areaIndex (1,5,8),false,(100551/250000)⟩,
   ⟨areaIndex (1,4,8),false,(317541/1000000)⟩, ⟨areaIndex (0,4,8),false,(348351/1000000)⟩, ⟨areaIndex (2,5,7),false,(305051/500000)⟩,
   ⟨areaIndex (1,5,7),false,(344663/500000)⟩, ⟨areaIndex (1,4,7),false,(581559/1000000)⟩, ⟨areaIndex (0,4,7),false,(143321/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,7, true⟩,[59, 65, 548, 49, 12, 529],⟨areaIndex (3,7,8),false,(108437/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[506, 200, 542, 3, 503, 531],⟨areaIndex (4,8,9),false,(256967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[506, 56, 50, 4, 547, 541, 57],⟨areaIndex (2,8,9),true,(38801/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[18, 535, 44, 67, 521, 520],⟨areaIndex (0,2,7),false,(72879/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[19, 536, 45, 68, 549, 507, 506],⟨areaIndex (1,7,9),false,(722093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, false⟩,[475, 534, 71, 69, 503, 477],⟨areaIndex (3,7,9),false,(108763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[476, 60, 542, 6, 59, 34],⟨areaIndex (1,5,8),true,(81391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[477, 61, 543, 7, 31, 23],⟨areaIndex (2,4,8),false,(56723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[478, 62, 544, 8, 506, 504],⟨areaIndex (2,8,9),false,(502697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[479, 63, 545, 9, 24, 26],⟨areaIndex (3,4,8),false,(491959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[480, 64, 546, 10, 73, 542, 77],⟨areaIndex (4,7,8),false,(291517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[481, 65, 547, 11, 507, 31],⟨areaIndex (5,8,9),false,(112901/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(112901/250000)⟩, ⟨areaIndex (4,7,8),false,(291517/1000000)⟩, ⟨areaIndex (3,4,8),false,(491959/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(502697/1000000)⟩, ⟨areaIndex (2,4,8),false,(56723/200000)⟩, ⟨areaIndex (1,5,8),true,(81391/500000)⟩,
   ⟨areaIndex (3,7,9),false,(108763/250000)⟩, ⟨areaIndex (1,7,9),false,(722093/1000000)⟩, ⟨areaIndex (0,2,7),false,(72879/100000)⟩,
   ⟨areaIndex (2,8,9),true,(38801/250000)⟩, ⟨areaIndex (4,8,9),false,(256967/500000)⟩, ⟨areaIndex (3,7,8),false,(108437/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[28, 58, 548, 549, 551, 542, 32],⟨areaIndex (3,8,9),true,(32439/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[21, 78, 111, 549, 508, 74],⟨areaIndex (7,8,9),false,(104617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[4, 227, 541, 546, 571, 570, 57],⟨areaIndex (0,2,7),true,(52691/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[5, 228, 542, 547, 568, 59],⟨areaIndex (0,3,7),true,(82843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[6, 229, 543, 548, 50, 253],⟨areaIndex (0,7,8),false,(227399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[7, 230, 544, 549, 69, 75, 30],⟨areaIndex (1,2,7),true,(86583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[8, 231, 545, 550, 175, 20],⟨areaIndex (1,3,7),true,(36321/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[9, 232, 546, 551, 9],⟨areaIndex (3,4,7),false,(140881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[10, 233, 547, 552, 553, 53],⟨areaIndex (3,5,7),false,(284893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[11, 234, 548, 553, 38, 24],⟨areaIndex (4,5,7),false,(240927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[515, 544, 548, 554, 82, 44, 77],⟨areaIndex (2,5,7),true,(364733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[56, 88, 550, 552, 83, 23],⟨areaIndex (2,3,7),true,(36031/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(36031/200000)⟩, ⟨areaIndex (2,5,7),true,(364733/1000000)⟩, ⟨areaIndex (4,5,7),false,(240927/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(284893/1000000)⟩, ⟨areaIndex (3,4,7),false,(140881/500000)⟩, ⟨areaIndex (1,3,7),true,(36321/200000)⟩,
   ⟨areaIndex (1,2,7),true,(86583/500000)⟩, ⟨areaIndex (0,7,8),false,(227399/1000000)⟩, ⟨areaIndex (0,3,7),true,(82843/500000)⟩,
   ⟨areaIndex (0,2,7),true,(52691/250000)⟩, ⟨areaIndex (7,8,9),false,(104617/250000)⟩, ⟨areaIndex (3,8,9),true,(32439/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[57, 89, 551, 553, 39, 46, 561],⟨areaIndex (2,4,7),false,(192319/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[58, 90, 552, 554, 564, 80, 22],⟨areaIndex (2,7,9),true,(7383/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,5,9, true⟩,[59, 91, 553, 555, 498, 546],⟨areaIndex (5,7,9),false,(493537/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(493537/1000000)⟩, ⟨areaIndex (2,7,9),true,(7383/50000)⟩, ⟨areaIndex (2,4,7),false,(192319/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(55690094373/250000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(55304331911/500000000000)⟩, ⟨areaIndex (0,1,4),false,(287487/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(30721/100000)⟩, ⟨areaIndex (0,1,7),true,(116387/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(268323/1000000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,8),false,(95539/500000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(357497/1000000)⟩, ⟨areaIndex (0,2,3),true,(125152851183/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(416795146419/500000000000)⟩, ⟨areaIndex (0,2,4),true,(44521078067/125000000000)⟩, ⟨areaIndex (0,2,4),false,(210595090161/250000000000)⟩,
   ⟨areaIndex (0,2,5),true,(143497/500000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(52691/250000)⟩,
   ⟨areaIndex (0,2,7),false,(72879/100000)⟩, ⟨areaIndex (0,2,8),true,(5853/40000)⟩, ⟨areaIndex (0,2,8),false,(259081/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(565304372313/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(418351046861/500000000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(82843/500000)⟩, ⟨areaIndex (0,3,7),false,(399623/1000000)⟩, ⟨areaIndex (0,3,8),true,(91231/500000)⟩,
   ⟨areaIndex (0,3,8),false,(399623/1000000)⟩, ⟨areaIndex (0,3,9),true,(191841/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(110443/250000)⟩, ⟨areaIndex (0,4,7),true,(160999/500000)⟩,
   ⟨areaIndex (0,4,7),false,(143321/250000)⟩, ⟨areaIndex (0,4,8),true,(111801/1000000)⟩, ⟨areaIndex (0,4,8),false,(348351/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(16573/40000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(193757/500000)⟩,
   ⟨areaIndex (0,5,7),false,(621459/1000000)⟩, ⟨areaIndex (0,5,8),true,(84777/500000)⟩, ⟨areaIndex (0,5,8),false,(77343/200000)⟩,
   ⟨areaIndex (0,5,9),true,(202043/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(227399/1000000)⟩, ⟨areaIndex (0,7,9),true,(45363/200000)⟩, ⟨areaIndex (0,7,9),false,(366223/500000)⟩,
   ⟨areaIndex (0,8,9),true,(35383/250000)⟩, ⟨areaIndex (0,8,9),false,(266971/500000)⟩, ⟨areaIndex (1,2,3),true,(64997/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(337173/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(258899/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(86583/500000)⟩,
   ⟨areaIndex (1,2,7),false,(656591/1000000)⟩, ⟨areaIndex (1,2,8),true,(15119/100000)⟩, ⟨areaIndex (1,2,8),false,(499041/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(9352093687/20000000000)⟩, ⟨areaIndex (1,3,4),true,(712513/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(87725293079/100000000000)⟩, ⟨areaIndex (1,3,5),true,(360947/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(36321/200000)⟩, ⟨areaIndex (1,3,7),false,(461393/1000000)⟩, ⟨areaIndex (1,3,8),true,(1551/6250)⟩,
   ⟨areaIndex (1,3,8),false,(15033/31250)⟩, ⟨areaIndex (1,3,9),true,(73189/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(69529249911/500000000000)⟩, ⟨areaIndex (1,4,5),false,(533293/1000000)⟩, ⟨areaIndex (1,4,7),true,(16143/50000)⟩,
   ⟨areaIndex (1,4,7),false,(581559/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(317541/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(215117/500000)⟩, ⟨areaIndex (1,4,9),false,(444695668089/500000000000)⟩, ⟨areaIndex (1,5,7),true,(400403/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(344663/500000)⟩, ⟨areaIndex (1,5,8),true,(81391/500000)⟩, ⟨areaIndex (1,5,8),false,(100551/250000)⟩,
   ⟨areaIndex (1,5,9),true,(216011/500000)⟩, ⟨areaIndex (1,5,9),false,(7664037873/8000000000)⟩, ⟨areaIndex (1,7,8),true,(112663/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(277403/1000000)⟩, ⟨areaIndex (1,7,9),true,(212221/1000000)⟩, ⟨areaIndex (1,7,9),false,(722093/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(176261/1000000)⟩, ⟨areaIndex (1,8,9),false,(562339/1000000)⟩, ⟨areaIndex (2,3,4),true,(412391/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(350229/500000)⟩, ⟨areaIndex (2,3,5),true,(372183/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(36031/200000)⟩, ⟨areaIndex (2,3,7),false,(441981/1000000)⟩, ⟨areaIndex (2,3,8),true,(139343/500000)⟩,
   ⟨areaIndex (2,3,8),false,(1572/3125)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(440377175979/1000000000000)⟩,
   ⟨areaIndex (2,4,5),true,(149771/500000)⟩, ⟨areaIndex (2,4,5),false,(587609/1000000)⟩, ⟨areaIndex (2,4,7),true,(139247/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(192319/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(56723/200000)⟩,
   ⟨areaIndex (2,4,9),true,(185847/1000000)⟩, ⟨areaIndex (2,4,9),false,(350229/500000)⟩, ⟨areaIndex (2,5,7),true,(364733/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(305051/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(297121/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(341199/1000000)⟩, ⟨areaIndex (2,5,9),false,(32998609031/40000000000)⟩, ⟨areaIndex (2,7,8),true,(36129/250000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,7,9),true,(7383/50000)⟩, ⟨areaIndex (2,7,9),false,(246898633229/500000000000)⟩,
   ⟨areaIndex (2,8,9),true,(38801/250000)⟩, ⟨areaIndex (2,8,9),false,(502697/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(127817/500000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(140881/500000)⟩,
   ⟨areaIndex (3,4,8),true,(303197/1000000)⟩, ⟨areaIndex (3,4,8),false,(491959/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(284893/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(3887/12500)⟩, ⟨areaIndex (3,5,8),false,(528121/1000000)⟩, ⟨areaIndex (3,5,9),true,(344203/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(108437/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(108763/250000)⟩, ⟨areaIndex (3,8,9),true,(32439/200000)⟩,
   ⟨areaIndex (3,8,9),false,(587543/1000000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(240927/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(56771/500000)⟩, ⟨areaIndex (4,5,8),false,(31433/100000)⟩, ⟨areaIndex (4,5,9),true,(148659/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(57100511/100000000)⟩, ⟨areaIndex (4,7,8),true,(117197/1000000)⟩, ⟨areaIndex (4,7,8),false,(291517/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(70501/200000)⟩, ⟨areaIndex (4,8,9),true,(5031/31250)⟩,
   ⟨areaIndex (4,8,9),false,(256967/500000)⟩, ⟨areaIndex (5,7,8),true,(781/6250)⟩, ⟨areaIndex (5,7,8),false,(342121/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(158203/1000000)⟩, ⟨areaIndex (5,7,9),false,(493537/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(112901/250000)⟩, ⟨areaIndex (7,8,9),true,(115027/1000000)⟩, ⟨areaIndex (7,8,9),false,(104617/250000)⟩]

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
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmpStage0
