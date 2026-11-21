module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(281659/1000000)), ((21139/200000),(20993/62500)), ((112463/250000),(881577/1000000)), ((208267/500000),(907/1000)), ((7219/40000),(138311/250000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((450691/1000000),(907/1000)), ((53959/125000),(432543/500000)), ((56887/250000),(165467/250000)), ((385919/1000000),(344721/500000)), ((417463/500000),(1)), ((119863/1000000),(36717/62500))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(140250367897/250000000000)⟩, ⟨areaIndex (4,5,9),false,(35630521/62500000)⟩, ⟨areaIndex (4,5,8),false,(89988893563/250000000000)⟩,
   ⟨areaIndex (3,4,8),false,(19955077701/40000000000)⟩, ⟨areaIndex (2,4,5),false,(614358919621/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(108260461569/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(239540941/250000000)⟩, ⟨areaIndex (1,5,9),false,(11954973163/12500000000)⟩, ⟨areaIndex (1,4,9),false,(44267082243/50000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(21578914687/25000000000)⟩,
   ⟨areaIndex (1,2,9),false,(14244029697/31250000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(121732628607/250000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(33063812051/40000000000)⟩,
   ⟨areaIndex (0,2,9),false,(551256707101/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(842222021621/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(18476716041/62500000000)⟩, ⟨areaIndex (0,1,2),false,(109267074119/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(8327783757/50000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(7568872237/62500000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(960495169/10000000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(14963314613/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(373979543557/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(63330260673/250000000000)⟩, ⟨areaIndex (0,1,9),true,(50038367569/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(5732917757/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(30243928269/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (140250367897/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (35630521/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (89988893563/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (19955077701/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (614358919621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (108260461569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239540941/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (11954973163/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (44267082243/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (21578914687/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (14244029697/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (121732628607/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (33063812051/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (551256707101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (842222021621/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (18476716041/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (109267074119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (8327783757/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (7568872237/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (960495169/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (14963314613/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (373979543557/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (63330260673/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (50038367569/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (5732917757/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (30243928269/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,7) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 0 3 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 8 0 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 8 1 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 3 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 9 1 3 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 1 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 3 4 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (4,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation38 : Relation := .fan (1,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,4,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,0,3,5,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 8 4 5 7 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 5 0 3 7 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (0,3,5) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,4,5)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,7,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (1,3,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,5,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (4,7,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (2,5,9) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 8 0 1 3 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,2,3,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,3,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,5,8,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,3,4,5)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,4,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,5,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,5,8,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,3,4,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def terms79 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms80 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   clause79_holds S hbox hs,
   clause80_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 62, 39],⟨areaIndex (0,4,7),false,(160149/250000)⟩⟩, .regular ⟨.polynomial 1,[18, 61, 30],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 58, 30],⟨areaIndex (0,5,7),true,(307101/1000000)⟩⟩, .regular ⟨.polynomial 3,[14, 55, 42],⟨areaIndex (1,4,7),false,(677157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 60, 66, 63, 3],⟨areaIndex (0,3,8),true,(57127/500000)⟩⟩, .regular ⟨.polynomial 5,[60, 56, 59, 58, 13],⟨areaIndex (1,2,3),true,(1597/15625)⟩⟩,
   .regular ⟨.polynomial 6,[73, 40, 69, 50, 12],⟨areaIndex (0,3,9),true,(70561/500000)⟩⟩, .regular ⟨.polynomial 7,[71, 40, 2, 46, 10],⟨areaIndex (0,3,7),true,(150673/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[79, 46, 72, 56, 19],⟨areaIndex (0,4,8),true,(22367/200000)⟩⟩, .regular ⟨.polynomial 9,[73, 38, 69, 46, 26],⟨areaIndex (3,4,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 45, 73, 51, 16],⟨areaIndex (0,5,8),true,(8567/62500)⟩⟩, .regular ⟨.polynomial 11,[71, 38, 8, 40, 9],⟨areaIndex (4,5,7),true,(107269/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(107269/1000000)⟩, ⟨areaIndex (0,5,8),true,(8567/62500)⟩, ⟨areaIndex (3,4,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,4,8),true,(22367/200000)⟩, ⟨areaIndex (0,3,7),true,(150673/1000000)⟩, ⟨areaIndex (0,3,9),true,(70561/500000)⟩,
   ⟨areaIndex (1,2,3),true,(1597/15625)⟩, ⟨areaIndex (0,3,8),true,(57127/500000)⟩, ⟨areaIndex (1,4,7),false,(677157/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(307101/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(160149/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 68, 50, 81, 60, 4, 11],⟨areaIndex (1,3,8),true,(163131/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 61, 46, 84, 69, 66, 9],⟨areaIndex (0,3,8),true,(131753/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[74, 45, 43, 0, 72, 47, 17],⟨areaIndex (0,7,9),true,(102973/500000)⟩⟩, .regular ⟨.polynomial 15,[64, 46, 44, 2, 62, 48, 18],⟨areaIndex (1,7,9),true,(52949/250000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 74, 72, 53, 2, 45, 16],⟨areaIndex (0,3,7),true,(76153/500000)⟩⟩, .regular ⟨.polynomial 17,[50, 64, 63, 54, 4, 46, 17],⟨areaIndex (1,3,7),true,(157507/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[90, 48, 71, 74, 89, 51, 38],⟨areaIndex (1,7,8),true,(21599/200000)⟩⟩, .regular ⟨.polynomial 19,[86, 47, 64, 75, 84, 52, 38],⟨areaIndex (2,7,8),true,(31349/250000)⟩⟩,
   .regular ⟨.polynomial 20,[57, 76, 78, 53, 13, 50, 40],⟨areaIndex (7,8,9),true,(52211/500000)⟩⟩, .regular ⟨.polynomial 21,[41, 4, 11],⟨areaIndex (0,4,7),false,(285739/500000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 5, 58],⟨areaIndex (0,5,7),false,(634831/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 79, 53],⟨areaIndex (0,4,7),true,(59567/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(59567/200000)⟩, ⟨areaIndex (0,5,7),false,(634831/1000000)⟩, ⟨areaIndex (0,4,7),false,(285739/500000)⟩,
   ⟨areaIndex (7,8,9),true,(52211/500000)⟩, ⟨areaIndex (2,7,8),true,(31349/250000)⟩, ⟨areaIndex (1,7,8),true,(21599/200000)⟩,
   ⟨areaIndex (1,3,7),true,(157507/1000000)⟩, ⟨areaIndex (0,3,7),true,(76153/500000)⟩, ⟨areaIndex (1,7,9),true,(52949/250000)⟩,
   ⟨areaIndex (0,7,9),true,(102973/500000)⟩, ⟨areaIndex (0,3,8),true,(131753/1000000)⟩, ⟨areaIndex (1,3,8),true,(163131/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[13, 80, 52],⟨areaIndex (0,5,7),true,(5048/15625)⟩⟩, .regular ⟨.polynomial 25,[73, 6, 55],⟨areaIndex (1,4,7),true,(58799/200000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 59, 56],⟨areaIndex (3,4,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 27,[15, 56, 54],⟨areaIndex (4,5,9),true,(293269/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[92],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(706731/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[70],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 31,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[77],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[53, 23, 9, 16, 106, 27, 88],⟨areaIndex (1,2,7),true,(130589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[53, 70, 9, 17, 101, 79],⟨areaIndex (2,3,7),true,(73431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[13, 65, 91, 26, 99, 18],⟨areaIndex (0,3,8),true,(17843/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(17843/125000)⟩, ⟨areaIndex (2,3,7),true,(73431/500000)⟩, ⟨areaIndex (1,2,7),true,(130589/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(706731/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(293269/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(72203/250000)⟩, ⟨areaIndex (1,4,7),true,(58799/200000)⟩, ⟨areaIndex (0,5,7),true,(5048/15625)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,9, false⟩,[14, 66, 92, 27, 94, 21],⟨areaIndex (0,8,9),true,(153241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[15, 67, 93, 28, 110, 92, 3],⟨areaIndex (1,2,8),true,(2041/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[16, 68, 94, 29, 110, 91, 20],⟨areaIndex (1,3,8),true,(240779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[56, 68, 24, 15, 104, 43, 9],⟨areaIndex (2,5,7),false,(292571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[57, 69, 25, 16, 104, 77],⟨areaIndex (3,4,7),true,(52401/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[18, 69, 97, 30, 108, 86, 6],⟨areaIndex (2,3,8),true,(242611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[53, 15, 90, 3, 113, 106],⟨areaIndex (0,4,8),true,(113139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[54, 16, 91, 4, 113, 106, 104],⟨areaIndex (0,5,8),true,(39651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[55, 17, 92, 5, 52, 81],⟨areaIndex (4,8,9),false,(133241/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[53, 74, 29, 19, 117, 65, 38],⟨areaIndex (0,3,7),false,(402533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[54, 75, 30, 20, 114, 63],⟨areaIndex (0,7,9),false,(96981/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,4,5, false⟩,[55, 76, 31, 21, 97, 19],⟨areaIndex (4,5,7),true,(114881/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(114881/1000000)⟩, ⟨areaIndex (0,7,9),false,(96981/200000)⟩, ⟨areaIndex (0,3,7),false,(402533/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(133241/250000)⟩, ⟨areaIndex (0,5,8),true,(39651/250000)⟩, ⟨areaIndex (0,4,8),true,(113139/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(242611/1000000)⟩, ⟨areaIndex (3,4,7),true,(52401/500000)⟩, ⟨areaIndex (2,5,7),false,(292571/500000)⟩,
   ⟨areaIndex (1,3,8),true,(240779/1000000)⟩, ⟨areaIndex (1,2,8),true,(2041/15625)⟩, ⟨areaIndex (0,8,9),true,(153241/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 83, 89, 6, 121, 120, 118],⟨areaIndex (0,1,8),true,(98969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[9, 77, 29, 90, 93, 83, 81],⟨areaIndex (3,8,9),true,(132859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[53, 80, 83, 9, 114, 14],⟨areaIndex (0,3,7),true,(159361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[54, 81, 84, 10, 44, 109, 14],⟨areaIndex (0,7,9),true,(123367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[55, 82, 85, 11, 19, 54],⟨areaIndex (4,5,7),false,(56559/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[54, 80, 82, 5, 57, 23],⟨areaIndex (2,5,7),false,(144093/250000)⟩⟩,
   .regular ⟨.polynomial 32,[110, 33],⟨areaIndex (0,4,9),true,(44017/62500)⟩⟩, .regular ⟨.polynomial 33,[36, 88],⟨areaIndex (1,3,4),true,(141569/200000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 89],⟨areaIndex (1,3,5),true,(141569/200000)⟩⟩, .regular ⟨.polynomial 35,[38, 36],⟨areaIndex (1,4,9),true,(719267/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 91],⟨areaIndex (2,3,5),true,(362623/500000)⟩⟩, .regular ⟨.polynomial 37,[16, 115, 89],⟨areaIndex (0,4,7),true,(299139/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(299139/1000000)⟩, ⟨areaIndex (2,3,5),true,(362623/500000)⟩, ⟨areaIndex (1,4,9),true,(719267/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(141569/200000)⟩, ⟨areaIndex (1,3,4),true,(141569/200000)⟩, ⟨areaIndex (0,4,9),true,(44017/62500)⟩,
   ⟨areaIndex (2,5,7),false,(144093/250000)⟩, ⟨areaIndex (4,5,7),false,(56559/200000)⟩, ⟨areaIndex (0,7,9),true,(123367/500000)⟩,
   ⟨areaIndex (0,3,7),true,(159361/1000000)⟩, ⟨areaIndex (3,8,9),true,(132859/1000000)⟩, ⟨areaIndex (0,1,8),true,(98969/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[77, 8, 89],⟨areaIndex (0,4,7),false,(540403/1000000)⟩⟩, .regular ⟨.polynomial 2,[17, 117, 89],⟨areaIndex (0,5,7),true,(86151/250000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 110, 104],⟨areaIndex (1,2,4),true,(19789/62500)⟩⟩, .regular ⟨.polynomial 39,[22, 96, 93],⟨areaIndex (3,4,8),true,(145401/500000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 93, 91],⟨areaIndex (4,5,9),true,(300881/1000000)⟩⟩, .regular ⟨.polynomial 41,[138, 128, 135, 132, 36],⟨areaIndex (0,2,5),true,(287911/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[130, 122, 15, 23, 5],⟨areaIndex (0,3,8),true,(38199/250000)⟩⟩, .regular ⟨.polynomial 42,[140, 10, 137, 61, 38],⟨areaIndex (1,2,5),true,(15387/62500)⟩⟩,
   .regular ⟨.polynomial 43,[0, 112, 122, 9, 38],⟨areaIndex (1,2,3),true,(127833/1000000)⟩⟩, .regular ⟨.polynomial 6,[136, 103, 132, 113, 37],⟨areaIndex (0,3,9),true,(149083/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[134, 103, 3, 29, 73],⟨areaIndex (0,3,7),true,(161473/1000000)⟩⟩, .regular ⟨.polynomial 8,[142, 7, 135, 119, 82],⟨areaIndex (0,4,8),true,(113403/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(113403/1000000)⟩, ⟨areaIndex (0,3,7),true,(161473/1000000)⟩, ⟨areaIndex (0,3,9),true,(149083/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(127833/1000000)⟩, ⟨areaIndex (1,2,5),true,(15387/62500)⟩, ⟨areaIndex (0,3,8),true,(38199/250000)⟩,
   ⟨areaIndex (0,2,5),true,(287911/1000000)⟩, ⟨areaIndex (4,5,9),true,(300881/1000000)⟩, ⟨areaIndex (3,4,8),true,(145401/500000)⟩,
   ⟨areaIndex (1,2,4),true,(19789/62500)⟩, ⟨areaIndex (0,5,7),true,(86151/250000)⟩, ⟨areaIndex (0,4,7),false,(540403/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[16, 101, 46, 109, 80],⟨areaIndex (3,4,7),true,(105237/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 108, 136, 114, 41],⟨areaIndex (0,5,8),true,(159723/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 107, 130, 1, 28],⟨areaIndex (4,7,8),true,(3737/40000)⟩⟩, .regular ⟨.polynomial 46,[13, 108, 131, 111, 29],⟨areaIndex (5,7,8),true,(50551/500000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 103, 14, 105, 29],⟨areaIndex (4,5,7),true,(123463/1000000)⟩⟩, .regular ⟨.polynomial 47,[104, 5, 106, 3, 12, 133, 24],⟨areaIndex (0,8,9),true,(5899/31250)⟩⟩,
   .regular ⟨.polynomial 48,[7, 119, 111, 12, 134, 19, 24],⟨areaIndex (0,3,8),true,(189531/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 29, 108, 40, 21, 112, 82],⟨areaIndex (1,7,9),true,(128633/500000)⟩⟩,
   .regular ⟨.polynomial 16,[113, 25, 136, 117, 1, 109, 35],⟨areaIndex (0,3,7),true,(172193/1000000)⟩⟩, .regular ⟨.polynomial 17,[114, 23, 62, 118, 42, 110, 36],⟨areaIndex (1,3,7),true,(2912/15625)⟩⟩,
   .regular ⟨.polynomial 18,[154, 7, 26, 138, 153, 115, 102],⟨areaIndex (1,7,8),true,(109631/1000000)⟩⟩, .regular ⟨.polynomial 19,[150, 7, 24, 139, 17, 116, 102],⟨areaIndex (2,7,8),true,(68077/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(68077/500000)⟩, ⟨areaIndex (1,7,8),true,(109631/1000000)⟩, ⟨areaIndex (1,3,7),true,(2912/15625)⟩,
   ⟨areaIndex (0,3,7),true,(172193/1000000)⟩, ⟨areaIndex (1,7,9),true,(128633/500000)⟩, ⟨areaIndex (0,3,8),true,(189531/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(5899/31250)⟩, ⟨areaIndex (4,5,7),true,(123463/1000000)⟩, ⟨areaIndex (5,7,8),true,(50551/500000)⟩,
   ⟨areaIndex (4,7,8),true,(3737/40000)⟩, ⟨areaIndex (0,5,8),true,(159723/1000000)⟩, ⟨areaIndex (3,4,7),true,(105237/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[121, 140, 29, 117, 14, 9, 104],⟨areaIndex (7,8,9),true,(2131/20000)⟩⟩, .regular ⟨.polynomial 22,[104, 4, 121],⟨areaIndex (0,5,7),false,(19217/31250)⟩⟩,
   .regular ⟨.polynomial 23,[14, 142, 11],⟨areaIndex (0,4,7),true,(74957/250000)⟩⟩, .regular ⟨.polynomial 24,[13, 143, 11],⟨areaIndex (0,5,7),true,(14153/40000)⟩⟩,
   .regular ⟨.polynomial 25,[136, 5, 13],⟨areaIndex (1,4,7),true,(37007/125000)⟩⟩, .regular ⟨.polynomial 26,[16, 122, 14],⟨areaIndex (3,4,8),true,(145831/500000)⟩⟩,
   .regular ⟨.polynomial 49,[126, 123, 14],⟨areaIndex (3,5,8),true,(143551/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 120, 118],⟨areaIndex (4,5,9),true,(309463/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(690537/1000000)⟩⟩, .regular ⟨.polynomial 31,[34],⟨areaIndex (3,4,5),false,(137377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[114, 4, 22, 15, 167, 25, 31],⟨areaIndex (1,2,8),true,(149053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[114, 131, 7, 14, 162, 36],⟨areaIndex (2,3,7),true,(10541/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(10541/62500)⟩, ⟨areaIndex (1,2,8),true,(149053/1000000)⟩, ⟨areaIndex (3,4,5),false,(137377/500000)⟩,
   ⟨areaIndex (2,5,9),false,(690537/1000000)⟩, ⟨areaIndex (4,5,9),true,(309463/1000000)⟩, ⟨areaIndex (3,5,8),true,(143551/500000)⟩,
   ⟨areaIndex (3,4,8),true,(145831/500000)⟩, ⟨areaIndex (1,4,7),true,(37007/125000)⟩, ⟨areaIndex (0,5,7),true,(14153/40000)⟩,
   ⟨areaIndex (0,4,7),true,(74957/250000)⟩, ⟨areaIndex (0,5,7),false,(19217/31250)⟩, ⟨areaIndex (7,8,9),true,(2131/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[115, 5, 22, 17, 114, 2],⟨areaIndex (4,5,8),false,(343569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[36, 22, 153, 25, 169, 41, 15],⟨areaIndex (1,3,8),true,(254387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[115, 127, 46, 11, 32, 102, 5],⟨areaIndex (2,5,7),false,(282897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 23, 155, 25, 166, 40, 3],⟨areaIndex (2,3,8),true,(1067/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[111, 10, 148, 2, 171, 164],⟨areaIndex (0,4,8),true,(113517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[112, 11, 149, 3, 109, 138],⟨areaIndex (4,8,9),false,(259503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[110, 131, 22, 13, 174, 122, 32],⟨areaIndex (0,3,7),false,(198809/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[111, 132, 23, 14, 171, 120],⟨areaIndex (0,7,9),false,(60357/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[112, 133, 24, 15, 48, 141],⟨areaIndex (3,4,7),true,(105453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[73, 14, 146, 5, 39, 168],⟨areaIndex (0,5,8),true,(32459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[7, 30, 22, 147, 150, 140, 138],⟨areaIndex (3,8,9),true,(137759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[110, 32, 140, 2, 37, 52, 29],⟨areaIndex (0,7,9),true,(260969/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(260969/1000000)⟩, ⟨areaIndex (3,8,9),true,(137759/1000000)⟩, ⟨areaIndex (0,5,8),true,(32459/200000)⟩,
   ⟨areaIndex (3,4,7),true,(105453/1000000)⟩, ⟨areaIndex (0,7,9),false,(60357/125000)⟩, ⟨areaIndex (0,3,7),false,(198809/500000)⟩,
   ⟨areaIndex (4,8,9),false,(259503/500000)⟩, ⟨areaIndex (0,4,8),true,(113517/1000000)⟩, ⟨areaIndex (2,3,8),true,(1067/4000)⟩,
   ⟨areaIndex (2,5,7),false,(282897/500000)⟩, ⟨areaIndex (1,3,8),true,(254387/1000000)⟩, ⟨areaIndex (4,5,8),false,(343569/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[111, 33, 141, 3, 14, 11],⟨areaIndex (4,5,7),false,(53327/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, false⟩,[110, 136, 138, 32, 113, 16],⟨areaIndex (2,5,7),false,(565461/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[166, 25],⟨areaIndex (0,4,9),true,(883/1250)⟩⟩, .regular ⟨.polynomial 33,[28, 144],⟨areaIndex (1,3,4),true,(709481/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 145],⟨areaIndex (1,3,5),true,(709481/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 28],⟨areaIndex (1,4,9),true,(723031/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 147],⟨areaIndex (2,3,5),true,(184001/250000)⟩⟩, .regular ⟨.polynomial 50,[134, 36, 9],⟨areaIndex (3,5,8),false,(528311/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 172, 41],⟨areaIndex (0,4,7),true,(149971/500000)⟩⟩, .regular ⟨.polynomial 1,[134, 9, 146],⟨areaIndex (0,4,7),false,(65771/125000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 174, 42],⟨areaIndex (0,5,7),true,(356397/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 167, 161],⟨areaIndex (1,2,4),true,(335053/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(335053/1000000)⟩, ⟨areaIndex (0,5,7),true,(356397/1000000)⟩, ⟨areaIndex (0,4,7),false,(65771/125000)⟩,
   ⟨areaIndex (0,4,7),true,(149971/500000)⟩, ⟨areaIndex (3,5,8),false,(528311/1000000)⟩, ⟨areaIndex (2,3,5),true,(184001/250000)⟩,
   ⟨areaIndex (1,4,9),true,(723031/1000000)⟩, ⟨areaIndex (1,3,5),true,(709481/1000000)⟩, ⟨areaIndex (1,3,4),true,(709481/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(883/1250)⟩, ⟨areaIndex (2,5,7),false,(565461/1000000)⟩, ⟨areaIndex (4,5,7),false,(53327/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[15, 153, 45],⟨areaIndex (3,4,8),true,(145939/500000)⟩⟩, .regular ⟨.polynomial 42,[194, 8, 191, 52, 92],⟨areaIndex (1,2,5),true,(254477/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[195, 8, 193, 176, 136],⟨areaIndex (0,1,9),true,(12551/125000)⟩⟩, .regular ⟨.polynomial 43,[1, 167, 177, 8, 30],⟨areaIndex (1,2,3),true,(26679/200000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 157, 24, 160, 8],⟨areaIndex (2,3,7),true,(176517/1000000)⟩⟩, .regular ⟨.polynomial 8,[196, 4, 189, 173, 136],⟨areaIndex (0,4,8),true,(56773/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 155, 37, 163, 134],⟨areaIndex (3,4,7),true,(169/1600)⟩⟩, .regular ⟨.polynomial 45,[10, 160, 183, 0, 24],⟨areaIndex (4,7,8),true,(94859/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 161, 184, 164, 25],⟨areaIndex (5,7,8),true,(10511/100000)⟩⟩, .regular ⟨.polynomial 11,[12, 156, 10, 158, 25],⟨areaIndex (4,5,7),true,(126413/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[157, 4, 159, 24, 38, 186, 21],⟨areaIndex (0,8,9),true,(204149/1000000)⟩⟩, .regular ⟨.polynomial 48,[50, 172, 164, 65, 187, 16, 21],⟨areaIndex (0,3,8),true,(2459/12500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(2459/12500)⟩, ⟨areaIndex (0,8,9),true,(204149/1000000)⟩, ⟨areaIndex (4,5,7),true,(126413/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10511/100000)⟩, ⟨areaIndex (4,7,8),true,(94859/1000000)⟩, ⟨areaIndex (3,4,7),true,(169/1600)⟩,
   ⟨areaIndex (0,4,8),true,(56773/500000)⟩, ⟨areaIndex (2,3,7),true,(176517/1000000)⟩, ⟨areaIndex (1,2,3),true,(26679/200000)⟩,
   ⟨areaIndex (0,1,9),true,(12551/125000)⟩, ⟨areaIndex (1,2,5),true,(254477/1000000)⟩, ⟨areaIndex (3,4,8),true,(145939/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 15,[43, 25, 161, 34, 18, 165, 135],⟨areaIndex (1,7,9),true,(263961/1000000)⟩⟩, .regular ⟨.polynomial 16,[166, 22, 189, 170, 1, 162, 31],⟨areaIndex (0,3,7),true,(178493/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[167, 20, 51, 171, 36, 163, 32],⟨areaIndex (1,3,7),true,(97393/500000)⟩⟩, .regular ⟨.polynomial 18,[207, 7, 23, 191, 206, 168, 155],⟨areaIndex (1,7,8),true,(110077/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[203, 7, 21, 192, 70, 169, 155],⟨areaIndex (2,7,8),true,(27689/200000)⟩⟩, .regular ⟨.polynomial 20,[174, 193, 26, 170, 67, 9, 157],⟨areaIndex (7,8,9),true,(13381/125000)⟩⟩,
   .regular ⟨.polynomial 53,[202, 157, 44],⟨areaIndex (0,4,5),false,(460891/1000000)⟩⟩, .regular ⟨.polynomial 22,[158, 5, 175],⟨areaIndex (0,5,7),false,(152161/250000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 196, 12],⟨areaIndex (0,4,7),true,(60281/200000)⟩⟩, .regular ⟨.polynomial 25,[189, 5, 13],⟨areaIndex (1,4,7),true,(18621/62500)⟩⟩,
   .regular ⟨.polynomial 26,[15, 175, 14],⟨areaIndex (3,4,8),true,(73371/250000)⟩⟩, .regular ⟨.polynomial 49,[179, 176, 14],⟨areaIndex (3,5,8),true,(29111/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(29111/100000)⟩, ⟨areaIndex (3,4,8),true,(73371/250000)⟩, ⟨areaIndex (1,4,7),true,(18621/62500)⟩,
   ⟨areaIndex (0,4,7),true,(60281/200000)⟩, ⟨areaIndex (0,5,7),false,(152161/250000)⟩, ⟨areaIndex (0,4,5),false,(460891/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(13381/125000)⟩, ⟨areaIndex (2,7,8),true,(27689/200000)⟩, ⟨areaIndex (1,7,8),true,(110077/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(97393/500000)⟩, ⟨areaIndex (0,3,7),true,(178493/1000000)⟩, ⟨areaIndex (1,7,9),true,(263961/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[14, 173, 171],⟨areaIndex (4,5,9),true,(312413/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(687587/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[31],⟨areaIndex (3,4,5),false,(65999/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[167, 4, 21, 15, 220, 23, 27],⟨areaIndex (1,2,8),true,(78077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[167, 4, 42, 16, 9, 1],⟨areaIndex (4,5,8),false,(321571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[31, 21, 205, 23, 221, 37, 14],⟨areaIndex (1,3,8),true,(259293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[167, 179, 42, 9, 84, 154, 4],⟨areaIndex (2,5,7),false,(281399/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[11, 22, 207, 45, 218, 36, 26],⟨areaIndex (2,3,8),true,(275269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[163, 9, 200, 2, 223, 216],⟨areaIndex (0,4,8),true,(113759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[164, 10, 201, 3, 161, 190],⟨areaIndex (4,8,9),false,(256987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[162, 183, 21, 12, 226, 174, 84],⟨areaIndex (0,3,7),false,(197773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[163, 184, 22, 13, 32, 172],⟨areaIndex (0,7,9),false,(60119/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(60119/125000)⟩, ⟨areaIndex (0,3,7),false,(197773/500000)⟩, ⟨areaIndex (4,8,9),false,(256987/500000)⟩,
   ⟨areaIndex (0,4,8),true,(113759/1000000)⟩, ⟨areaIndex (2,3,8),true,(275269/1000000)⟩, ⟨areaIndex (2,5,7),false,(281399/500000)⟩,
   ⟨areaIndex (1,3,8),true,(259293/1000000)⟩, ⟨areaIndex (4,5,8),false,(321571/1000000)⟩, ⟨areaIndex (1,2,8),true,(78077/500000)⟩,
   ⟨areaIndex (3,4,5),false,(65999/250000)⟩, ⟨areaIndex (2,5,9),false,(687587/1000000)⟩, ⟨areaIndex (4,5,9),true,(312413/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[164, 185, 23, 14, 44, 193],⟨areaIndex (3,4,7),true,(105823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[125, 13, 198, 5, 91, 220],⟨areaIndex (0,5,8),true,(163567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[7, 29, 21, 199, 202, 192, 190],⟨areaIndex (3,8,9),true,(69377/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[162, 31, 192, 2, 89, 48, 28],⟨areaIndex (0,7,9),true,(132329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[163, 32, 193, 3, 13, 11],⟨areaIndex (4,5,7),false,(250677/1000000)⟩⟩, .regular ⟨.polynomial 32,[217, 23],⟨areaIndex (0,4,9),true,(353449/500000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 195],⟨areaIndex (1,3,4),true,(709927/1000000)⟩⟩, .regular ⟨.polynomial 34,[27, 196],⟨areaIndex (1,3,5),true,(709927/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[28, 26],⟨areaIndex (1,4,9),true,(28959/40000)⟩⟩, .regular ⟨.polynomial 36,[28, 198],⟨areaIndex (2,3,5),true,(147659/200000)⟩⟩,
   .regular ⟨.polynomial 50,[185, 34, 8],⟨areaIndex (3,5,8),false,(10397/20000)⟩⟩, .regular ⟨.polynomial 37,[14, 223, 39],⟨areaIndex (0,4,7),true,(150809/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(150809/500000)⟩, ⟨areaIndex (3,5,8),false,(10397/20000)⟩, ⟨areaIndex (2,3,5),true,(147659/200000)⟩,
   ⟨areaIndex (1,4,9),true,(28959/40000)⟩, ⟨areaIndex (1,3,5),true,(709927/1000000)⟩, ⟨areaIndex (1,3,4),true,(709927/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(353449/500000)⟩, ⟨areaIndex (4,5,7),false,(250677/1000000)⟩, ⟨areaIndex (0,7,9),true,(132329/500000)⟩,
   ⟨areaIndex (3,8,9),true,(69377/500000)⟩, ⟨areaIndex (0,5,8),true,(163567/1000000)⟩, ⟨areaIndex (3,4,7),true,(105823/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[185, 8, 197],⟨areaIndex (0,4,7),false,(522479/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 225, 40],⟨areaIndex (0,5,7),true,(361677/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 218, 212],⟨areaIndex (1,2,4),true,(171077/500000)⟩⟩, .regular ⟨.polynomial 39,[14, 204, 43],⟨areaIndex (3,4,8),true,(146841/500000)⟩⟩,
   .regular ⟨.polynomial 42,[245, 8, 242, 48, 143],⟨areaIndex (1,2,5),true,(256303/1000000)⟩⟩, .regular ⟨.polynomial 51,[246, 8, 244, 227, 187],⟨areaIndex (0,1,9),true,(100521/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 218, 228, 8, 28],⟨areaIndex (1,2,3),true,(33631/250000)⟩⟩, .regular ⟨.polynomial 52,[9, 208, 23, 211, 8],⟨areaIndex (2,3,7),true,(45331/250000)⟩⟩,
   .regular ⟨.polynomial 8,[247, 4, 240, 224, 187],⟨areaIndex (0,4,8),true,(22757/200000)⟩⟩, .regular ⟨.polynomial 44,[14, 206, 35, 214, 185],⟨areaIndex (3,4,7),true,(10587/100000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 211, 234, 0, 23],⟨areaIndex (4,7,8),true,(95807/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 212, 235, 215, 24],⟨areaIndex (5,7,8),true,(53451/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(53451/500000)⟩, ⟨areaIndex (4,7,8),true,(95807/1000000)⟩, ⟨areaIndex (3,4,7),true,(10587/100000)⟩,
   ⟨areaIndex (0,4,8),true,(22757/200000)⟩, ⟨areaIndex (2,3,7),true,(45331/250000)⟩, ⟨areaIndex (1,2,3),true,(33631/250000)⟩,
   ⟨areaIndex (0,1,9),true,(100521/1000000)⟩, ⟨areaIndex (1,2,5),true,(256303/1000000)⟩, ⟨areaIndex (3,4,8),true,(146841/500000)⟩,
   ⟨areaIndex (1,2,4),true,(171077/500000)⟩, ⟨areaIndex (0,5,7),true,(361677/1000000)⟩, ⟨areaIndex (0,4,7),false,(522479/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[12, 207, 10, 209, 24],⟨areaIndex (4,5,7),true,(128259/1000000)⟩⟩, .regular ⟨.polynomial 47,[208, 4, 210, 23, 36, 237, 20],⟨areaIndex (0,8,9),true,(547/2500)⟩⟩,
   .regular ⟨.polynomial 48,[48, 223, 215, 116, 238, 16, 31],⟨areaIndex (0,3,8),true,(199071/1000000)⟩⟩, .regular ⟨.polynomial 15,[41, 24, 212, 33, 18, 216, 186],⟨areaIndex (1,7,9),true,(53233/200000)⟩⟩,
   .regular ⟨.polynomial 16,[217, 22, 240, 221, 1, 213, 30],⟨areaIndex (0,3,7),true,(45189/250000)⟩⟩, .regular ⟨.polynomial 17,[218, 20, 49, 222, 35, 214, 31],⟨areaIndex (1,3,7),true,(197833/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[258, 7, 23, 242, 257, 219, 206],⟨areaIndex (1,7,8),true,(110301/1000000)⟩⟩, .regular ⟨.polynomial 19,[254, 7, 21, 243, 121, 220, 206],⟨areaIndex (2,7,8),true,(69601/500000)⟩⟩,
   .regular ⟨.polynomial 20,[225, 244, 26, 221, 118, 9, 208],⟨areaIndex (7,8,9),true,(4291/40000)⟩⟩, .regular ⟨.polynomial 53,[253, 208, 42],⟨areaIndex (0,4,5),false,(450133/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[209, 5, 226],⟨areaIndex (0,5,7),false,(606381/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 247, 12],⟨areaIndex (0,4,7),true,(4728/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(4728/15625)⟩, ⟨areaIndex (0,5,7),false,(606381/1000000)⟩, ⟨areaIndex (0,4,5),false,(450133/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(4291/40000)⟩, ⟨areaIndex (2,7,8),true,(69601/500000)⟩, ⟨areaIndex (1,7,8),true,(110301/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(197833/1000000)⟩, ⟨areaIndex (0,3,7),true,(45189/250000)⟩, ⟨areaIndex (1,7,9),true,(53233/200000)⟩,
   ⟨areaIndex (0,3,8),true,(199071/1000000)⟩, ⟨areaIndex (0,8,9),true,(547/2500)⟩, ⟨areaIndex (4,5,7),true,(128259/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[240, 5, 13],⟨areaIndex (1,4,7),true,(74777/250000)⟩⟩, .regular ⟨.polynomial 26,[15, 226, 14],⟨areaIndex (3,4,8),true,(294677/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[230, 227, 14],⟨areaIndex (3,5,8),true,(146451/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 224, 222],⟨areaIndex (4,5,9),true,(314259/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(685741/1000000)⟩⟩, .regular ⟨.polynomial 54,[1],⟨areaIndex (3,4,9),false,(282939/500000)⟩⟩,
   .regular ⟨.polynomial 31,[32],⟨areaIndex (3,4,5),false,(52341/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[219, 5, 22, 16, 272, 24, 28],⟨areaIndex (1,2,8),true,(496/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[219, 5, 42, 17, 10, 1],⟨areaIndex (4,5,8),false,(39163/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[32, 22, 257, 24, 273, 38, 15],⟨areaIndex (1,3,8),true,(260819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[219, 231, 42, 10, 136, 206, 5],⟨areaIndex (2,5,7),false,(140349/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 23, 259, 45, 270, 37, 27],⟨areaIndex (2,3,8),true,(139719/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(139719/500000)⟩, ⟨areaIndex (2,5,7),false,(140349/250000)⟩, ⟨areaIndex (1,3,8),true,(260819/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(39163/125000)⟩, ⟨areaIndex (1,2,8),true,(496/3125)⟩, ⟨areaIndex (3,4,5),false,(52341/200000)⟩,
   ⟨areaIndex (3,4,9),false,(282939/500000)⟩, ⟨areaIndex (2,5,9),false,(685741/1000000)⟩, ⟨areaIndex (4,5,9),true,(314259/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(146451/500000)⟩, ⟨areaIndex (3,4,8),true,(294677/1000000)⟩, ⟨areaIndex (1,4,7),true,(74777/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[215, 10, 252, 2, 275, 268],⟨areaIndex (0,4,8),true,(56959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[216, 11, 253, 3, 213, 242],⟨areaIndex (4,8,9),false,(512409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[214, 235, 22, 13, 278, 226, 136],⟨areaIndex (0,3,7),false,(197127/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[215, 236, 23, 14, 33, 224],⟨areaIndex (0,7,9),false,(19191/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[216, 237, 24, 15, 45, 245],⟨areaIndex (3,4,7),true,(105993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, false⟩,[217, 238, 25, 16, 218, 11],⟨areaIndex (3,7,9),false,(106153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[178, 15, 251, 6, 144, 273],⟨areaIndex (0,5,8),true,(20517/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[179, 16, 252, 7, 179],⟨areaIndex (2,3,8),false,(260549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[9, 32, 24, 253, 256, 246, 244],⟨areaIndex (3,8,9),true,(139119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[216, 34, 246, 4, 143, 51, 31],⟨areaIndex (0,7,9),true,(133941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[217, 35, 247, 5, 15, 13],⟨areaIndex (4,5,7),false,(244989/1000000)⟩⟩, .regular ⟨.polynomial 32,[271, 26],⟨areaIndex (0,4,9),true,(5657/8000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(5657/8000)⟩, ⟨areaIndex (4,5,7),false,(244989/1000000)⟩, ⟨areaIndex (0,7,9),true,(133941/500000)⟩,
   ⟨areaIndex (3,8,9),true,(139119/1000000)⟩, ⟨areaIndex (2,3,8),false,(260549/500000)⟩, ⟨areaIndex (0,5,8),true,(20517/125000)⟩,
   ⟨areaIndex (3,7,9),false,(106153/250000)⟩, ⟨areaIndex (3,4,7),true,(105993/1000000)⟩, ⟨areaIndex (0,7,9),false,(19191/40000)⟩,
   ⟨areaIndex (0,3,7),false,(197127/500000)⟩, ⟨areaIndex (4,8,9),false,(512409/1000000)⟩, ⟨areaIndex (0,4,8),true,(56959/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[29, 249],⟨areaIndex (1,3,4),true,(710151/1000000)⟩⟩, .regular ⟨.polynomial 34,[30, 250],⟨areaIndex (1,3,5),true,(710151/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 29],⟨areaIndex (1,4,9),true,(362213/500000)⟩⟩, .regular ⟨.polynomial 36,[31, 252],⟨areaIndex (2,3,5),true,(184763/250000)⟩⟩,
   .regular ⟨.polynomial 50,[239, 37, 9],⟨areaIndex (3,5,8),false,(51693/100000)⟩⟩, .regular ⟨.polynomial 37,[16, 277, 42],⟨areaIndex (0,4,7),true,(12109/40000)⟩⟩,
   .regular ⟨.polynomial 1,[239, 8, 251],⟨areaIndex (0,4,7),false,(103851/200000)⟩⟩, .regular ⟨.polynomial 2,[12, 279, 43],⟨areaIndex (0,5,7),true,(182019/500000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 272, 266],⟨areaIndex (1,2,4),true,(4309/12500)⟩⟩, .regular ⟨.polynomial 39,[16, 258, 46],⟨areaIndex (3,4,8),true,(737/2500)⟩⟩,
   .regular ⟨.polynomial 42,[299, 8, 296, 51, 197],⟨areaIndex (1,2,5),true,(128357/500000)⟩⟩, .regular ⟨.polynomial 51,[300, 8, 298, 281, 241],⟨areaIndex (0,1,9),true,(4023/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(4023/40000)⟩, ⟨areaIndex (1,2,5),true,(128357/500000)⟩, ⟨areaIndex (3,4,8),true,(737/2500)⟩,
   ⟨areaIndex (1,2,4),true,(4309/12500)⟩, ⟨areaIndex (0,5,7),true,(182019/500000)⟩, ⟨areaIndex (0,4,7),false,(103851/200000)⟩,
   ⟨areaIndex (0,4,7),true,(12109/40000)⟩, ⟨areaIndex (3,5,8),false,(51693/100000)⟩, ⟨areaIndex (2,3,5),true,(184763/250000)⟩,
   ⟨areaIndex (1,4,9),true,(362213/500000)⟩, ⟨areaIndex (1,3,5),true,(710151/1000000)⟩, ⟨areaIndex (1,3,4),true,(710151/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[1, 272, 282, 8, 31],⟨areaIndex (1,2,3),true,(27009/200000)⟩⟩, .regular ⟨.polynomial 52,[9, 262, 25, 265, 8],⟨areaIndex (2,3,7),true,(91617/500000)⟩⟩,
   .regular ⟨.polynomial 8,[301, 4, 294, 278, 241],⟨areaIndex (0,4,8),true,(56967/500000)⟩⟩, .regular ⟨.polynomial 44,[14, 260, 38, 268, 239],⟨areaIndex (3,4,7),true,(3313/31250)⟩⟩,
   .regular ⟨.polynomial 45,[10, 265, 288, 0, 25],⟨areaIndex (4,7,8),true,(96417/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 266, 289, 269, 26],⟨areaIndex (5,7,8),true,(10781/100000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 261, 10, 263, 26],⟨areaIndex (4,5,7),true,(25849/200000)⟩⟩, .regular ⟨.polynomial 55,[277, 40, 276, 9, 23],⟨areaIndex (4,5,8),true,(52443/500000)⟩⟩,
   .regular ⟨.polynomial 47,[263, 5, 265, 25, 40, 292, 21],⟨areaIndex (0,8,9),true,(224853/1000000)⟩⟩, .regular ⟨.polynomial 48,[52, 278, 270, 171, 293, 17, 34],⟨areaIndex (0,3,8),true,(50017/250000)⟩⟩,
   .regular ⟨.polynomial 15,[45, 25, 267, 36, 19, 271, 241],⟨areaIndex (1,7,9),true,(133539/500000)⟩⟩, .regular ⟨.polynomial 16,[272, 23, 295, 276, 1, 268, 33],⟨areaIndex (0,3,7),true,(18153/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(18153/100000)⟩, ⟨areaIndex (1,7,9),true,(133539/500000)⟩, ⟨areaIndex (0,3,8),true,(50017/250000)⟩,
   ⟨areaIndex (0,8,9),true,(224853/1000000)⟩, ⟨areaIndex (4,5,8),true,(52443/500000)⟩, ⟨areaIndex (4,5,7),true,(25849/200000)⟩,
   ⟨areaIndex (5,7,8),true,(10781/100000)⟩, ⟨areaIndex (4,7,8),true,(96417/1000000)⟩, ⟨areaIndex (3,4,7),true,(3313/31250)⟩,
   ⟨areaIndex (0,4,8),true,(56967/500000)⟩, ⟨areaIndex (2,3,7),true,(91617/500000)⟩, ⟨areaIndex (1,2,3),true,(27009/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[273, 21, 53, 277, 38, 269, 34],⟨areaIndex (1,3,7),true,(49709/250000)⟩⟩, .regular ⟨.polynomial 18,[313, 8, 24, 297, 312, 274, 261],⟨areaIndex (1,7,8),true,(110437/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[309, 8, 22, 298, 176, 275, 261],⟨areaIndex (2,7,8),true,(17443/125000)⟩⟩, .regular ⟨.polynomial 20,[280, 299, 27, 276, 173, 10, 263],⟨areaIndex (7,8,9),true,(107411/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[308, 263, 45],⟨areaIndex (0,4,5),false,(223921/500000)⟩⟩, .regular ⟨.polynomial 22,[264, 5, 281],⟨areaIndex (0,5,7),false,(605607/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 38, 36],⟨areaIndex (0,3,9),false,(722857/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 303, 14],⟨areaIndex (0,4,7),true,(303351/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[296, 6, 15],⟨areaIndex (1,4,7),true,(149927/500000)⟩⟩, .regular ⟨.polynomial 57,[291, 290, 13],⟨areaIndex (2,4,5),true,(145443/500000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 283, 17],⟨areaIndex (3,4,8),true,(295433/1000000)⟩⟩, .regular ⟨.polynomial 49,[287, 284, 17],⟨areaIndex (3,5,8),true,(29381/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(29381/100000)⟩, ⟨areaIndex (3,4,8),true,(295433/1000000)⟩, ⟨areaIndex (2,4,5),true,(145443/500000)⟩,
   ⟨areaIndex (1,4,7),true,(149927/500000)⟩, ⟨areaIndex (0,4,7),true,(303351/1000000)⟩, ⟨areaIndex (0,3,9),false,(722857/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(605607/1000000)⟩, ⟨areaIndex (0,4,5),false,(223921/500000)⟩, ⟨areaIndex (7,8,9),true,(107411/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(17443/125000)⟩, ⟨areaIndex (1,7,8),true,(110437/1000000)⟩, ⟨areaIndex (1,3,7),true,(49709/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[17, 281, 279],⟨areaIndex (4,5,9),true,(63049/200000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(136951/200000)⟩⟩,
   .regular ⟨.polynomial 54,[1],⟨areaIndex (3,4,9),false,(141223/250000)⟩⟩, .regular ⟨.polynomial 31,[35],⟨areaIndex (3,4,5),false,(65237/250000)⟩⟩,
   .regular ⟨.polynomial 58,[6],⟨areaIndex (2,3,4),false,(354557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[277, 25, 9, 17, 10, 2],⟨areaIndex (3,7,9),false,(211443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[278, 7, 27, 20, 331, 29, 33],⟨areaIndex (1,2,8),true,(159721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[278, 7, 48, 21, 14, 3],⟨areaIndex (4,5,8),false,(77797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[37, 27, 316, 29, 332, 43, 19],⟨areaIndex (1,3,8),true,(261773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[278, 290, 47, 13, 195, 265, 7],⟨areaIndex (2,5,7),false,(70069/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[16, 28, 318, 51, 329, 42, 32],⟨areaIndex (2,3,8),true,(56213/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[274, 12, 311, 2, 334, 327],⟨areaIndex (0,4,8),true,(57009/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(57009/500000)⟩, ⟨areaIndex (2,3,8),true,(56213/200000)⟩, ⟨areaIndex (2,5,7),false,(70069/125000)⟩,
   ⟨areaIndex (1,3,8),true,(261773/1000000)⟩, ⟨areaIndex (4,5,8),false,(77797/250000)⟩, ⟨areaIndex (1,2,8),true,(159721/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(211443/500000)⟩, ⟨areaIndex (2,3,4),false,(354557/500000)⟩, ⟨areaIndex (3,4,5),false,(65237/250000)⟩,
   ⟨areaIndex (3,4,9),false,(141223/250000)⟩, ⟨areaIndex (2,5,9),false,(136951/200000)⟩, ⟨areaIndex (4,5,9),true,(63049/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[275, 13, 312, 3, 272, 301],⟨areaIndex (4,8,9),false,(51143/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[273, 294, 26, 16, 337, 285, 195],⟨areaIndex (0,3,7),false,(49179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[274, 295, 27, 17, 38, 283],⟨areaIndex (0,7,9),false,(119757/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[275, 296, 28, 18, 50, 304],⟨areaIndex (3,4,7),true,(21219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[236, 16, 309, 5, 202, 331],⟨areaIndex (0,5,8),true,(20553/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[237, 17, 310, 6, 42, 51],⟨areaIndex (1,5,8),true,(77987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[238, 18, 311, 7, 238],⟨areaIndex (2,3,8),false,(52019/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[239, 19, 312, 8, 14, 15],⟨areaIndex (3,4,8),false,(19901/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[10, 38, 29, 313, 316, 306, 304],⟨areaIndex (3,8,9),true,(69651/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 40, 306, 5, 203, 57, 36],⟨areaIndex (0,7,9),true,(16847/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 41, 307, 6, 18, 14],⟨areaIndex (4,5,7),false,(243283/1000000)⟩⟩, .regular ⟨.polynomial 32,[331, 31],⟨areaIndex (0,4,9),true,(707261/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(707261/1000000)⟩, ⟨areaIndex (4,5,7),false,(243283/1000000)⟩, ⟨areaIndex (0,7,9),true,(16847/62500)⟩,
   ⟨areaIndex (3,8,9),true,(69651/500000)⟩, ⟨areaIndex (3,4,8),false,(19901/40000)⟩, ⟨areaIndex (2,3,8),false,(52019/100000)⟩,
   ⟨areaIndex (1,5,8),true,(77987/500000)⟩, ⟨areaIndex (0,5,8),true,(20553/125000)⟩, ⟨areaIndex (3,4,7),true,(21219/200000)⟩,
   ⟨areaIndex (0,7,9),false,(119757/250000)⟩, ⟨areaIndex (0,3,7),false,(49179/125000)⟩, ⟨areaIndex (4,8,9),false,(51143/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[34, 309],⟨areaIndex (1,3,4),true,(710287/1000000)⟩⟩, .regular ⟨.polynomial 35,[35, 33],⟨areaIndex (1,4,9),true,(362349/500000)⟩⟩,
   .regular ⟨.polynomial 36,[35, 311],⟨areaIndex (2,3,5),true,(369697/500000)⟩⟩, .regular ⟨.polynomial 50,[298, 41, 10],⟨areaIndex (3,5,8),false,(103129/200000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 336, 47],⟨areaIndex (0,4,7),true,(60687/200000)⟩⟩, .regular ⟨.polynomial 1,[298, 7, 310],⟨areaIndex (0,4,7),false,(103517/200000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 338, 48],⟨areaIndex (0,5,7),true,(182617/500000)⟩⟩, .regular ⟨.polynomial 38,[24, 331, 325],⟨areaIndex (1,2,4),true,(345721/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 14, 32],⟨areaIndex (1,3,5),true,(711557/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 318, 52],⟨areaIndex (3,4,8),true,(36939/125000)⟩⟩,
   .regular ⟨.polynomial 42,[359, 1, 356, 57, 257],⟨areaIndex (1,2,5),true,(2573/10000)⟩⟩, .regular ⟨.polynomial 51,[360, 9, 358, 341, 301],⟨areaIndex (0,1,9),true,(1572/15625)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(1572/15625)⟩, ⟨areaIndex (1,2,5),true,(2573/10000)⟩, ⟨areaIndex (3,4,8),true,(36939/125000)⟩,
   ⟨areaIndex (1,3,5),true,(711557/1000000)⟩, ⟨areaIndex (1,2,4),true,(345721/1000000)⟩, ⟨areaIndex (0,5,7),true,(182617/500000)⟩,
   ⟨areaIndex (0,4,7),false,(103517/200000)⟩, ⟨areaIndex (0,4,7),true,(60687/200000)⟩, ⟨areaIndex (3,5,8),false,(103129/200000)⟩,
   ⟨areaIndex (2,3,5),true,(369697/500000)⟩, ⟨areaIndex (1,4,9),true,(362349/500000)⟩, ⟨areaIndex (1,3,4),true,(710287/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[1, 332, 342, 9, 34],⟨areaIndex (1,2,3),true,(27073/200000)⟩⟩, .regular ⟨.polynomial 52,[10, 322, 26, 325, 9],⟨areaIndex (2,3,7),true,(92023/500000)⟩⟩,
   .regular ⟨.polynomial 8,[361, 4, 354, 338, 301],⟨areaIndex (0,4,8),true,(114029/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 320, 42, 328, 299],⟨areaIndex (3,4,7),true,(106109/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 40, 7, 333, 260],⟨areaIndex (1,5,8),true,(39077/250000)⟩⟩, .regular ⟨.polynomial 45,[12, 326, 349, 1, 27],⟨areaIndex (4,7,8),true,(12101/125000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 327, 350, 330, 28],⟨areaIndex (5,7,8),true,(108317/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 322, 12, 324, 28],⟨areaIndex (4,5,7),true,(129817/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[338, 44, 337, 10, 25],⟨areaIndex (4,5,8),true,(105359/1000000)⟩⟩, .regular ⟨.polynomial 47,[324, 6, 326, 28, 44, 353, 22],⟨areaIndex (0,8,9),true,(226953/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[58, 339, 331, 232, 354, 19, 36],⟨areaIndex (0,3,8),true,(40111/200000)⟩⟩, .regular ⟨.polynomial 15,[50, 26, 328, 38, 21, 332, 27],⟨areaIndex (1,7,9),true,(4193/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(4193/15625)⟩, ⟨areaIndex (0,3,8),true,(40111/200000)⟩, ⟨areaIndex (0,8,9),true,(226953/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(105359/1000000)⟩, ⟨areaIndex (4,5,7),true,(129817/1000000)⟩, ⟨areaIndex (5,7,8),true,(108317/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12101/125000)⟩, ⟨areaIndex (1,5,8),true,(39077/250000)⟩, ⟨areaIndex (3,4,7),true,(106109/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(114029/1000000)⟩, ⟨areaIndex (2,3,7),true,(92023/500000)⟩, ⟨areaIndex (1,2,3),true,(27073/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[333, 24, 356, 337, 1, 329, 35],⟨areaIndex (0,3,7),true,(181991/1000000)⟩⟩, .regular ⟨.polynomial 17,[334, 23, 59, 338, 40, 330, 36],⟨areaIndex (1,3,7),true,(39893/200000)⟩⟩,
   .regular ⟨.polynomial 18,[374, 8, 25, 358, 373, 335, 322],⟨areaIndex (1,7,8),true,(27631/250000)⟩⟩, .regular ⟨.polynomial 19,[370, 8, 24, 359, 237, 336, 322],⟨areaIndex (2,7,8),true,(69863/500000)⟩⟩,
   .regular ⟨.polynomial 20,[341, 360, 28, 337, 234, 10, 324],⟨areaIndex (7,8,9),true,(107497/1000000)⟩⟩, .regular ⟨.polynomial 53,[369, 324, 49],⟨areaIndex (0,4,5),false,(89417/200000)⟩⟩,
   .regular ⟨.polynomial 22,[325, 5, 342],⟨areaIndex (0,5,7),false,(302573/500000)⟩⟩, .regular ⟨.polynomial 56,[6, 40, 49],⟨areaIndex (0,3,9),false,(719923/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 364, 14],⟨areaIndex (0,4,7),true,(303837/1000000)⟩⟩, .regular ⟨.polynomial 61,[48, 16, 57],⟨areaIndex (1,3,5),true,(711891/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[358, 7, 16],⟨areaIndex (1,4,7),true,(75083/250000)⟩⟩, .regular ⟨.polynomial 57,[353, 352, 14],⟨areaIndex (2,4,5),true,(291359/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(291359/1000000)⟩, ⟨areaIndex (1,4,7),true,(75083/250000)⟩, ⟨areaIndex (1,3,5),true,(711891/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(303837/1000000)⟩, ⟨areaIndex (0,3,9),false,(719923/1000000)⟩, ⟨areaIndex (0,5,7),false,(302573/500000)⟩,
   ⟨areaIndex (0,4,5),false,(89417/200000)⟩, ⟨areaIndex (7,8,9),true,(107497/1000000)⟩, ⟨areaIndex (2,7,8),true,(69863/500000)⟩,
   ⟨areaIndex (1,7,8),true,(27631/250000)⟩, ⟨areaIndex (1,3,7),true,(39893/200000)⟩, ⟨areaIndex (0,3,7),true,(181991/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[20, 345, 18],⟨areaIndex (3,4,8),true,(295917/1000000)⟩⟩, .regular ⟨.polynomial 49,[349, 346, 18],⟨areaIndex (3,5,8),true,(294317/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 343, 341],⟨areaIndex (4,5,9),true,(315817/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(684183/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[1],⟨areaIndex (3,4,9),false,(3527/6250)⟩⟩, .regular ⟨.polynomial 31,[38],⟨areaIndex (3,4,5),false,(130303/500000)⟩⟩,
   .regular ⟨.polynomial 58,[6],⟨areaIndex (2,3,4),false,(708641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[339, 27, 10, 18, 11, 2],⟨areaIndex (3,7,9),false,(210519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[340, 7, 29, 21, 393, 31, 36],⟨areaIndex (1,2,8),true,(160161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[340, 7, 52, 22, 15, 3],⟨areaIndex (4,5,8),false,(77593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[40, 28, 378, 31, 394, 45, 20],⟨areaIndex (1,3,8),true,(131151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[340, 352, 49, 14, 257, 327, 7],⟨areaIndex (2,5,7),false,(280041/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(280041/500000)⟩, ⟨areaIndex (1,3,8),true,(131151/500000)⟩, ⟨areaIndex (4,5,8),false,(77593/250000)⟩,
   ⟨areaIndex (1,2,8),true,(160161/1000000)⟩, ⟨areaIndex (3,7,9),false,(210519/500000)⟩, ⟨areaIndex (2,3,4),false,(708641/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(130303/500000)⟩, ⟨areaIndex (3,4,9),false,(3527/6250)⟩, ⟨areaIndex (2,5,9),false,(684183/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(315817/1000000)⟩, ⟨areaIndex (3,5,8),true,(294317/1000000)⟩, ⟨areaIndex (3,4,8),true,(295917/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[17, 29, 380, 55, 391, 45, 34],⟨areaIndex (2,3,8),true,(4403/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[336, 12, 373, 2, 396, 389],⟨areaIndex (0,4,8),true,(57041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[337, 13, 374, 3, 334, 363],⟨areaIndex (4,8,9),false,(63861/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[335, 356, 27, 16, 399, 347, 257],⟨areaIndex (0,3,7),false,(78581/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[336, 357, 28, 17, 40, 345],⟨areaIndex (0,7,9),false,(478549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[337, 358, 29, 18, 52, 366],⟨areaIndex (3,4,7),true,(106159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[298, 16, 371, 5, 264, 393],⟨areaIndex (0,5,8),true,(32917/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[299, 17, 372, 6, 44, 21],⟨areaIndex (1,5,8),true,(78243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[300, 18, 373, 7, 300],⟨areaIndex (2,3,8),false,(519683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[301, 19, 374, 8, 14, 15],⟨areaIndex (3,4,8),false,(248391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[10, 39, 30, 375, 378, 368, 366],⟨areaIndex (3,8,9),true,(69701/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 41, 368, 5, 265, 59, 37],⟨areaIndex (0,7,9),true,(33777/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(33777/125000)⟩, ⟨areaIndex (3,8,9),true,(69701/500000)⟩, ⟨areaIndex (3,4,8),false,(248391/500000)⟩,
   ⟨areaIndex (2,3,8),false,(519683/1000000)⟩, ⟨areaIndex (1,5,8),true,(78243/500000)⟩, ⟨areaIndex (0,5,8),true,(32917/200000)⟩,
   ⟨areaIndex (3,4,7),true,(106159/1000000)⟩, ⟨areaIndex (0,7,9),false,(478549/1000000)⟩, ⟨areaIndex (0,3,7),false,(78581/200000)⟩,
   ⟨areaIndex (4,8,9),false,(63861/125000)⟩, ⟨areaIndex (0,4,8),true,(57041/500000)⟩, ⟨areaIndex (2,3,8),true,(4403/15625)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 42, 369, 6, 18, 14],⟨areaIndex (4,5,7),false,(242571/1000000)⟩⟩, .regular ⟨.polynomial 32,[393, 32],⟨areaIndex (0,4,9),true,(707347/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 371],⟨areaIndex (1,3,4),true,(355187/500000)⟩⟩, .regular ⟨.polynomial 35,[36, 34],⟨areaIndex (1,4,9),true,(724871/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 373],⟨areaIndex (2,3,5),true,(92447/125000)⟩⟩, .regular ⟨.polynomial 50,[360, 42, 10],⟨areaIndex (3,5,8),false,(514997/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 398, 48],⟨areaIndex (0,4,7),true,(30389/100000)⟩⟩, .regular ⟨.polynomial 1,[360, 7, 372],⟨areaIndex (0,4,7),false,(516921/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 400, 49],⟨areaIndex (0,5,7),true,(182951/500000)⟩⟩, .regular ⟨.polynomial 38,[24, 393, 387],⟨areaIndex (1,2,4),true,(346161/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 14, 32],⟨areaIndex (1,3,5),true,(142621/200000)⟩⟩, .regular ⟨.polynomial 39,[17, 380, 53],⟨areaIndex (3,4,8),true,(295967/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(295967/1000000)⟩, ⟨areaIndex (1,3,5),true,(142621/200000)⟩, ⟨areaIndex (1,2,4),true,(346161/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(182951/500000)⟩, ⟨areaIndex (0,4,7),false,(516921/1000000)⟩, ⟨areaIndex (0,4,7),true,(30389/100000)⟩,
   ⟨areaIndex (3,5,8),false,(514997/1000000)⟩, ⟨areaIndex (2,3,5),true,(92447/125000)⟩, ⟨areaIndex (1,4,9),true,(724871/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(355187/500000)⟩, ⟨areaIndex (0,4,9),true,(707347/1000000)⟩, ⟨areaIndex (4,5,7),false,(242571/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 42,[421, 1, 418, 59, 319],⟨areaIndex (1,2,5),true,(64467/250000)⟩⟩, .regular ⟨.polynomial 51,[422, 9, 420, 403, 363],⟨areaIndex (0,1,9),true,(100629/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 394, 404, 9, 34],⟨areaIndex (1,2,3),true,(135581/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 384, 26, 387, 9],⟨areaIndex (2,3,7),true,(92221/500000)⟩⟩,
   .regular ⟨.polynomial 8,[423, 4, 416, 400, 363],⟨areaIndex (0,4,8),true,(114089/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 382, 42, 390, 361],⟨areaIndex (3,4,7),true,(13271/125000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 40, 7, 395, 322],⟨areaIndex (1,5,8),true,(31359/200000)⟩⟩, .regular ⟨.polynomial 45,[12, 388, 411, 1, 27],⟨areaIndex (4,7,8),true,(4853/50000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 389, 412, 392, 28],⟨areaIndex (5,7,8),true,(108621/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 384, 12, 386, 28],⟨areaIndex (4,5,7),true,(26033/200000)⟩⟩,
   .regular ⟨.polynomial 55,[400, 44, 399, 10, 25],⟨areaIndex (4,5,8),true,(52817/500000)⟩⟩, .regular ⟨.polynomial 47,[386, 6, 388, 28, 44, 415, 22],⟨areaIndex (0,8,9),true,(227923/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(227923/1000000)⟩, ⟨areaIndex (4,5,8),true,(52817/500000)⟩, ⟨areaIndex (4,5,7),true,(26033/200000)⟩,
   ⟨areaIndex (5,7,8),true,(108621/1000000)⟩, ⟨areaIndex (4,7,8),true,(4853/50000)⟩, ⟨areaIndex (1,5,8),true,(31359/200000)⟩,
   ⟨areaIndex (3,4,7),true,(13271/125000)⟩, ⟨areaIndex (0,4,8),true,(114089/1000000)⟩, ⟨areaIndex (2,3,7),true,(92221/500000)⟩,
   ⟨areaIndex (1,2,3),true,(135581/1000000)⟩, ⟨areaIndex (0,1,9),true,(100629/1000000)⟩, ⟨areaIndex (1,2,5),true,(64467/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 48,[59, 401, 393, 294, 416, 19, 36],⟨areaIndex (0,3,8),true,(20083/100000)⟩⟩, .regular ⟨.polynomial 15,[50, 26, 390, 38, 21, 394, 27],⟨areaIndex (1,7,9),true,(269079/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[395, 24, 418, 399, 1, 391, 35],⟨areaIndex (0,3,7),true,(729/4000)⟩⟩, .regular ⟨.polynomial 17,[396, 23, 60, 400, 40, 392, 36],⟨areaIndex (1,3,7),true,(9991/50000)⟩⟩,
   .regular ⟨.polynomial 18,[436, 8, 25, 420, 435, 397, 384],⟨areaIndex (1,7,8),true,(5529/50000)⟩⟩, .regular ⟨.polynomial 19,[432, 8, 24, 421, 299, 398, 384],⟨areaIndex (2,7,8),true,(139833/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[403, 422, 28, 399, 296, 10, 386],⟨areaIndex (7,8,9),true,(3361/31250)⟩⟩, .regular ⟨.polynomial 53,[431, 386, 49],⟨areaIndex (0,4,5),false,(446743/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[387, 5, 404],⟨areaIndex (0,5,7),false,(604887/1000000)⟩⟩, .regular ⟨.polynomial 56,[6, 40, 49],⟨areaIndex (0,3,9),false,(717337/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 426, 14],⟨areaIndex (0,4,7),true,(304149/1000000)⟩⟩, .regular ⟨.polynomial 61,[48, 16, 57],⟨areaIndex (1,3,5),true,(356707/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(356707/500000)⟩, ⟨areaIndex (0,4,7),true,(304149/1000000)⟩, ⟨areaIndex (0,3,9),false,(717337/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(604887/1000000)⟩, ⟨areaIndex (0,4,5),false,(446743/1000000)⟩, ⟨areaIndex (7,8,9),true,(3361/31250)⟩,
   ⟨areaIndex (2,7,8),true,(139833/1000000)⟩, ⟨areaIndex (1,7,8),true,(5529/50000)⟩, ⟨areaIndex (1,3,7),true,(9991/50000)⟩,
   ⟨areaIndex (0,3,7),true,(729/4000)⟩, ⟨areaIndex (1,7,9),true,(269079/1000000)⟩, ⟨areaIndex (0,3,8),true,(20083/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 25,[420, 7, 16],⟨areaIndex (1,4,7),true,(1879/6250)⟩⟩, .regular ⟨.polynomial 57,[415, 414, 14],⟨areaIndex (2,4,5),true,(145817/500000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 407, 18],⟨areaIndex (3,4,8),true,(74057/250000)⟩⟩, .regular ⟨.polynomial 49,[411, 408, 18],⟨areaIndex (3,5,8),true,(294621/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 405, 403],⟨areaIndex (4,5,9),true,(63233/200000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(136767/200000)⟩⟩,
   .regular ⟨.polynomial 54,[1],⟨areaIndex (3,4,9),false,(140993/250000)⟩⟩, .regular ⟨.polynomial 31,[38],⟨areaIndex (3,4,5),false,(32553/125000)⟩⟩,
   .regular ⟨.polynomial 58,[6],⟨areaIndex (2,3,4),false,(354183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[401, 27, 10, 18, 11, 2],⟨areaIndex (3,7,9),false,(52447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[402, 7, 29, 21, 455, 31, 36],⟨areaIndex (1,2,8),true,(32077/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[402, 7, 52, 22, 15, 3],⟨areaIndex (4,5,8),false,(77491/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(77491/250000)⟩, ⟨areaIndex (1,2,8),true,(32077/200000)⟩, ⟨areaIndex (3,7,9),false,(52447/125000)⟩,
   ⟨areaIndex (2,3,4),false,(354183/500000)⟩, ⟨areaIndex (3,4,5),false,(32553/125000)⟩, ⟨areaIndex (3,4,9),false,(140993/250000)⟩,
   ⟨areaIndex (2,5,9),false,(136767/200000)⟩, ⟨areaIndex (4,5,9),true,(63233/200000)⟩, ⟨areaIndex (3,5,8),true,(294621/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(74057/250000)⟩, ⟨areaIndex (2,4,5),true,(145817/500000)⟩, ⟨areaIndex (1,4,7),true,(1879/6250)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[40, 28, 440, 31, 456, 45, 20],⟨areaIndex (1,3,8),true,(16409/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[402, 414, 49, 14, 319, 389, 7],⟨areaIndex (2,5,7),false,(22393/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[17, 29, 442, 55, 453, 45, 34],⟨areaIndex (2,3,8),true,(282161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[398, 12, 435, 2, 458, 451],⟨areaIndex (0,4,8),true,(28531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[399, 13, 436, 3, 396, 425],⟨areaIndex (4,8,9),false,(6383/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[397, 418, 27, 16, 461, 409, 319],⟨areaIndex (0,3,7),false,(196283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[398, 419, 28, 17, 40, 407],⟨areaIndex (0,7,9),false,(478241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[399, 420, 29, 18, 52, 428],⟨areaIndex (3,4,7),true,(106201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[360, 16, 433, 5, 326, 455],⟨areaIndex (0,5,8),true,(82341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[361, 17, 434, 6, 44, 21],⟨areaIndex (1,5,8),true,(156913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[362, 18, 435, 7, 362],⟨areaIndex (2,3,8),false,(519379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[363, 19, 436, 8, 14, 15],⟨areaIndex (3,4,8),false,(248191/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(248191/500000)⟩, ⟨areaIndex (2,3,8),false,(519379/1000000)⟩, ⟨areaIndex (1,5,8),true,(156913/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(82341/500000)⟩, ⟨areaIndex (3,4,7),true,(106201/1000000)⟩, ⟨areaIndex (0,7,9),false,(478241/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(196283/500000)⟩, ⟨areaIndex (4,8,9),false,(6383/12500)⟩, ⟨areaIndex (0,4,8),true,(28531/250000)⟩,
   ⟨areaIndex (2,3,8),true,(282161/1000000)⟩, ⟨areaIndex (2,5,7),false,(22393/40000)⟩, ⟨areaIndex (1,3,8),true,(16409/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[10, 39, 30, 437, 440, 430, 428],⟨areaIndex (3,8,9),true,(139459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 41, 430, 5, 327, 59, 37],⟨areaIndex (0,7,9),true,(16909/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 42, 431, 6, 18, 14],⟨areaIndex (4,5,7),false,(60551/250000)⟩⟩, .regular ⟨.polynomial 32,[455, 32],⟨areaIndex (0,4,9),true,(353701/500000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 433],⟨areaIndex (1,3,4),true,(71043/100000)⟩⟩, .regular ⟨.polynomial 35,[36, 34],⟨areaIndex (1,4,9),true,(362491/500000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 435],⟨areaIndex (2,3,5),true,(739683/1000000)⟩⟩, .regular ⟨.polynomial 50,[422, 42, 10],⟨areaIndex (3,5,8),false,(4117/8000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 460, 48],⟨areaIndex (0,4,7),true,(38023/125000)⟩⟩, .regular ⟨.polynomial 1,[422, 7, 434],⟨areaIndex (0,4,7),false,(516593/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 462, 49],⟨areaIndex (0,5,7),true,(366303/1000000)⟩⟩, .regular ⟨.polynomial 38,[24, 455, 449],⟨areaIndex (1,2,4),true,(69277/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(69277/200000)⟩, ⟨areaIndex (0,5,7),true,(366303/1000000)⟩, ⟨areaIndex (0,4,7),false,(516593/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(38023/125000)⟩, ⟨areaIndex (3,5,8),false,(4117/8000)⟩, ⟨areaIndex (2,3,5),true,(739683/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(362491/500000)⟩, ⟨areaIndex (1,3,4),true,(71043/100000)⟩, ⟨areaIndex (0,4,9),true,(353701/500000)⟩,
   ⟨areaIndex (4,5,7),false,(60551/250000)⟩, ⟨areaIndex (0,7,9),true,(16909/62500)⟩, ⟨areaIndex (3,8,9),true,(139459/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 59,[23, 14, 32],⟨areaIndex (1,3,5),true,(357039/500000)⟩⟩, .regular ⟨.polynomial 39,[17, 442, 53],⟨areaIndex (3,4,8),true,(296261/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[483, 1, 480, 59, 381],⟨areaIndex (1,2,5),true,(258229/1000000)⟩⟩, .regular ⟨.polynomial 51,[484, 9, 482, 465, 425],⟨areaIndex (0,1,9),true,(50321/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 456, 466, 9, 34],⟨areaIndex (1,2,3),true,(135713/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 446, 26, 449, 9],⟨areaIndex (2,3,7),true,(184661/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[485, 4, 478, 462, 425],⟨areaIndex (0,4,8),true,(7133/62500)⟩⟩, .regular ⟨.polynomial 44,[14, 444, 42, 452, 423],⟨areaIndex (3,4,7),true,(106207/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 40, 7, 457, 384],⟨areaIndex (1,5,8),true,(157099/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 450, 473, 1, 27],⟨areaIndex (4,7,8),true,(48611/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 451, 474, 454, 28],⟨areaIndex (5,7,8),true,(10881/100000)⟩⟩, .regular ⟨.polynomial 11,[14, 446, 12, 448, 28],⟨areaIndex (4,5,7),true,(8149/62500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(8149/62500)⟩, ⟨areaIndex (5,7,8),true,(10881/100000)⟩, ⟨areaIndex (4,7,8),true,(48611/500000)⟩,
   ⟨areaIndex (1,5,8),true,(157099/1000000)⟩, ⟨areaIndex (3,4,7),true,(106207/1000000)⟩, ⟨areaIndex (0,4,8),true,(7133/62500)⟩,
   ⟨areaIndex (2,3,7),true,(184661/1000000)⟩, ⟨areaIndex (1,2,3),true,(135713/1000000)⟩, ⟨areaIndex (0,1,9),true,(50321/500000)⟩,
   ⟨areaIndex (1,2,5),true,(258229/1000000)⟩, ⟨areaIndex (3,4,8),true,(296261/1000000)⟩, ⟨areaIndex (1,3,5),true,(357039/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 55,[462, 44, 461, 10, 25],⟨areaIndex (4,5,8),true,(105803/1000000)⟩⟩, .regular ⟨.polynomial 47,[448, 6, 450, 28, 44, 477, 22],⟨areaIndex (0,8,9),true,(114227/500000)⟩⟩,
   .regular ⟨.polynomial 48,[59, 463, 455, 356, 478, 19, 36],⟨areaIndex (0,3,8),true,(200983/1000000)⟩⟩, .regular ⟨.polynomial 15,[50, 26, 452, 38, 21, 456, 27],⟨areaIndex (1,7,9),true,(269483/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[457, 24, 480, 461, 1, 453, 35],⟨areaIndex (0,3,7),true,(22797/125000)⟩⟩, .regular ⟨.polynomial 17,[458, 23, 60, 462, 40, 454, 36],⟨areaIndex (1,3,7),true,(199991/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[498, 8, 25, 482, 497, 459, 446],⟨areaIndex (1,7,8),true,(13827/125000)⟩⟩, .regular ⟨.polynomial 19,[494, 8, 24, 483, 361, 460, 446],⟨areaIndex (2,7,8),true,(69949/500000)⟩⟩,
   .regular ⟨.polynomial 20,[465, 484, 28, 461, 358, 10, 448],⟨areaIndex (7,8,9),true,(107587/1000000)⟩⟩, .regular ⟨.polynomial 53,[493, 448, 49],⟨areaIndex (0,4,5),false,(446561/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[449, 5, 466],⟨areaIndex (0,5,7),false,(604761/1000000)⟩⟩, .regular ⟨.polynomial 56,[6, 40, 49],⟨areaIndex (0,3,9),false,(715441/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(715441/1000000)⟩, ⟨areaIndex (0,5,7),false,(604761/1000000)⟩, ⟨areaIndex (0,4,5),false,(446561/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(107587/1000000)⟩, ⟨areaIndex (2,7,8),true,(69949/500000)⟩, ⟨areaIndex (1,7,8),true,(13827/125000)⟩,
   ⟨areaIndex (1,3,7),true,(199991/1000000)⟩, ⟨areaIndex (0,3,7),true,(22797/125000)⟩, ⟨areaIndex (1,7,9),true,(269483/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(200983/1000000)⟩, ⟨areaIndex (0,8,9),true,(114227/500000)⟩, ⟨areaIndex (4,5,8),true,(105803/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 23,[17, 488, 14],⟨areaIndex (0,4,7),true,(6087/20000)⟩⟩, .regular ⟨.polynomial 61,[48, 16, 57],⟨areaIndex (1,3,5),true,(89283/125000)⟩⟩,
   .regular ⟨.polynomial 25,[482, 7, 16],⟨areaIndex (1,4,7),true,(150419/500000)⟩⟩, .regular ⟨.polynomial 57,[477, 476, 14],⟨areaIndex (2,4,5),true,(291803/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[477, 8, 17],⟨areaIndex (2,5,7),true,(85427/250000)⟩⟩, .regular ⟨.polynomial 26,[21, 470, 19],⟨areaIndex (3,4,8),true,(296429/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[474, 471, 19],⟨areaIndex (3,5,8),true,(29481/100000)⟩⟩, .regular ⟨.polynomial 27,[19, 468, 466],⟨areaIndex (4,5,9),true,(9887/31250)⟩⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(21363/31250)⟩⟩, .regular ⟨.polynomial 54,[1],⟨areaIndex (3,4,9),false,(563753/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[39],⟨areaIndex (3,4,5),false,(260317/1000000)⟩⟩, .regular ⟨.polynomial 58,[7],⟨areaIndex (2,3,4),false,(708197/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(708197/1000000)⟩, ⟨areaIndex (3,4,5),false,(260317/1000000)⟩, ⟨areaIndex (3,4,9),false,(563753/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(21363/31250)⟩, ⟨areaIndex (4,5,9),true,(9887/31250)⟩, ⟨areaIndex (3,5,8),true,(29481/100000)⟩,
   ⟨areaIndex (3,4,8),true,(296429/1000000)⟩, ⟨areaIndex (2,5,7),true,(85427/250000)⟩, ⟨areaIndex (2,4,5),true,(291803/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(150419/500000)⟩, ⟨areaIndex (1,3,5),true,(89283/125000)⟩, ⟨areaIndex (0,4,7),true,(6087/20000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[464, 28, 11, 19, 12, 2],⟨areaIndex (3,7,9),false,(8371/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[465, 7, 30, 22, 518, 32, 37],⟨areaIndex (1,2,8),true,(80253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[465, 7, 53, 23, 16, 3],⟨areaIndex (4,5,8),false,(309739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[41, 29, 503, 32, 519, 46, 21],⟨areaIndex (1,3,8),true,(131333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[465, 477, 50, 15, 382, 452, 7],⟨areaIndex (2,5,7),false,(559671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[18, 30, 505, 56, 516, 46, 35],⟨areaIndex (2,3,8),true,(56473/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[461, 12, 498, 2, 521, 514],⟨areaIndex (0,4,8),true,(2283/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[462, 13, 499, 3, 459, 488],⟨areaIndex (4,8,9),false,(102103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[460, 481, 28, 17, 524, 472, 382],⟨areaIndex (0,3,7),false,(98087/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[461, 482, 29, 18, 41, 470],⟨areaIndex (0,7,9),false,(478043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[462, 483, 30, 19, 53, 491],⟨areaIndex (3,4,7),true,(106227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[423, 16, 496, 5, 389, 518],⟨areaIndex (0,5,8),true,(82371/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(82371/500000)⟩, ⟨areaIndex (3,4,7),true,(106227/1000000)⟩, ⟨areaIndex (0,7,9),false,(478043/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(98087/250000)⟩, ⟨areaIndex (4,8,9),false,(102103/200000)⟩, ⟨areaIndex (0,4,8),true,(2283/20000)⟩,
   ⟨areaIndex (2,3,8),true,(56473/200000)⟩, ⟨areaIndex (2,5,7),false,(559671/1000000)⟩, ⟨areaIndex (1,3,8),true,(131333/500000)⟩,
   ⟨areaIndex (4,5,8),false,(309739/1000000)⟩, ⟨areaIndex (1,2,8),true,(80253/500000)⟩, ⟨areaIndex (3,7,9),false,(8371/20000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[424, 17, 497, 6, 45, 22],⟨areaIndex (1,5,8),true,(39293/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[425, 18, 498, 7, 425],⟨areaIndex (2,3,8),false,(51919/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[426, 19, 499, 8, 14, 15],⟨areaIndex (3,4,8),false,(496149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[10, 40, 31, 500, 503, 493, 491],⟨areaIndex (3,8,9),true,(139493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 42, 493, 5, 390, 60, 38],⟨areaIndex (0,7,9),true,(270729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 43, 494, 6, 18, 14],⟨areaIndex (4,5,7),false,(60499/250000)⟩⟩,
   .regular ⟨.polynomial 32,[518, 33],⟨areaIndex (0,4,9),true,(707437/1000000)⟩⟩, .regular ⟨.polynomial 33,[36, 496],⟨areaIndex (1,3,4),true,(355233/500000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 35],⟨areaIndex (1,4,9),true,(725053/1000000)⟩⟩, .regular ⟨.polynomial 36,[37, 498],⟨areaIndex (2,3,5),true,(184937/250000)⟩⟩,
   .regular ⟨.polynomial 50,[485, 43, 10],⟨areaIndex (3,5,8),false,(128603/250000)⟩⟩, .regular ⟨.polynomial 37,[16, 523, 49],⟨areaIndex (0,4,7),true,(76093/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(76093/250000)⟩, ⟨areaIndex (3,5,8),false,(128603/250000)⟩, ⟨areaIndex (2,3,5),true,(184937/250000)⟩,
   ⟨areaIndex (1,4,9),true,(725053/1000000)⟩, ⟨areaIndex (1,3,4),true,(355233/500000)⟩, ⟨areaIndex (0,4,9),true,(707437/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(60499/250000)⟩, ⟨areaIndex (0,7,9),true,(270729/1000000)⟩, ⟨areaIndex (3,8,9),true,(139493/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(496149/1000000)⟩, ⟨areaIndex (2,3,8),false,(51919/100000)⟩, ⟨areaIndex (1,5,8),true,(39293/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 1,[485, 7, 497],⟨areaIndex (0,4,7),false,(64551/125000)⟩⟩, .regular ⟨.polynomial 2,[13, 525, 50],⟨areaIndex (0,5,7),true,(45819/125000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 518, 512],⟨areaIndex (1,2,4),true,(173253/500000)⟩⟩, .regular ⟨.polynomial 59,[23, 14, 32],⟨areaIndex (1,3,5),true,(89331/125000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 505, 54],⟨areaIndex (3,4,8),true,(296449/1000000)⟩⟩, .regular ⟨.polynomial 42,[546, 1, 543, 60, 444],⟨areaIndex (1,2,5),true,(258443/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[547, 9, 545, 528, 488],⟨areaIndex (0,1,9),true,(2013/20000)⟩⟩, .regular ⟨.polynomial 43,[1, 519, 529, 9, 34],⟨areaIndex (1,2,3),true,(27159/200000)⟩⟩,
   .regular ⟨.polynomial 63,[0, 510, 4, 520, 444],⟨areaIndex (1,3,9),true,(14381/125000)⟩⟩, .regular ⟨.polynomial 52,[11, 510, 27, 513, 10],⟨areaIndex (2,3,7),true,(92393/500000)⟩⟩,
   .regular ⟨.polynomial 8,[549, 5, 542, 526, 489],⟨areaIndex (0,4,8),true,(114153/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 508, 44, 516, 487],⟨areaIndex (3,4,7),true,(106231/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(106231/1000000)⟩, ⟨areaIndex (0,4,8),true,(114153/1000000)⟩, ⟨areaIndex (2,3,7),true,(92393/500000)⟩,
   ⟨areaIndex (1,3,9),true,(14381/125000)⟩, ⟨areaIndex (1,2,3),true,(27159/200000)⟩, ⟨areaIndex (0,1,9),true,(2013/20000)⟩,
   ⟨areaIndex (1,2,5),true,(258443/1000000)⟩, ⟨areaIndex (3,4,8),true,(296449/1000000)⟩, ⟨areaIndex (1,3,5),true,(89331/125000)⟩,
   ⟨areaIndex (1,2,4),true,(173253/500000)⟩, ⟨areaIndex (0,5,7),true,(45819/125000)⟩, ⟨areaIndex (0,4,7),false,(64551/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 60,[6, 41, 8, 521, 448],⟨areaIndex (1,5,8),true,(983/6250)⟩⟩, .regular ⟨.polynomial 45,[13, 514, 537, 1, 28],⟨areaIndex (4,7,8),true,(97327/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 515, 538, 518, 29],⟨areaIndex (5,7,8),true,(108929/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 510, 13, 512, 29],⟨areaIndex (4,5,7),true,(130523/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[527, 511, 47, 513, 22],⟨areaIndex (2,7,9),true,(167059/1000000)⟩⟩, .regular ⟨.polynomial 55,[527, 46, 526, 12, 27],⟨areaIndex (4,5,8),true,(105909/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[513, 7, 515, 30, 46, 542, 24],⟨areaIndex (0,8,9),true,(7149/31250)⟩⟩, .regular ⟨.polynomial 48,[62, 528, 520, 421, 543, 21, 38],⟨areaIndex (0,3,8),true,(20107/100000)⟩⟩,
   .regular ⟨.polynomial 15,[53, 28, 517, 40, 23, 521, 29],⟨areaIndex (1,7,9),true,(134861/500000)⟩⟩, .regular ⟨.polynomial 16,[522, 26, 545, 526, 1, 518, 37],⟨areaIndex (0,3,7),true,(182443/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[523, 25, 63, 527, 42, 519, 38],⟨areaIndex (1,3,7),true,(100041/500000)⟩⟩, .regular ⟨.polynomial 18,[563, 9, 27, 547, 562, 524, 511],⟨areaIndex (1,7,8),true,(110639/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(110639/1000000)⟩, ⟨areaIndex (1,3,7),true,(100041/500000)⟩, ⟨areaIndex (0,3,7),true,(182443/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(134861/500000)⟩, ⟨areaIndex (0,3,8),true,(20107/100000)⟩, ⟨areaIndex (0,8,9),true,(7149/31250)⟩,
   ⟨areaIndex (4,5,8),true,(105909/1000000)⟩, ⟨areaIndex (2,7,9),true,(167059/1000000)⟩, ⟨areaIndex (4,5,7),true,(130523/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(108929/1000000)⟩, ⟨areaIndex (4,7,8),true,(97327/1000000)⟩, ⟨areaIndex (1,5,8),true,(983/6250)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 19,[559, 9, 26, 548, 426, 525, 511],⟨areaIndex (2,7,8),true,(139939/1000000)⟩⟩, .regular ⟨.polynomial 20,[530, 549, 30, 526, 423, 11, 513],⟨areaIndex (7,8,9),true,(10761/100000)⟩⟩,
   .regular ⟨.polynomial 53,[558, 513, 51],⟨areaIndex (0,4,5),false,(223227/500000)⟩⟩, .regular ⟨.polynomial 22,[514, 5, 531],⟨areaIndex (0,5,7),false,(302347/500000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 42, 51],⟨areaIndex (0,3,9),false,(14283/20000)⟩⟩, .regular ⟨.polynomial 23,[18, 553, 15],⟨areaIndex (0,4,7),true,(1903/6250)⟩⟩,
   .regular ⟨.polynomial 61,[50, 17, 59],⟨areaIndex (1,3,5),true,(178689/250000)⟩⟩, .regular ⟨.polynomial 25,[547, 7, 17],⟨areaIndex (1,4,7),true,(150483/500000)⟩⟩,
   .regular ⟨.polynomial 57,[542, 541, 14],⟨areaIndex (2,4,5),true,(291909/1000000)⟩⟩, .regular ⟨.polynomial 65,[544, 16, 530],⟨areaIndex (2,4,9),true,(353059/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[543, 9, 19],⟨areaIndex (2,5,7),true,(85467/250000)⟩⟩, .regular ⟨.polynomial 26,[23, 536, 21],⟨areaIndex (3,4,8),true,(148279/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(148279/500000)⟩, ⟨areaIndex (2,5,7),true,(85467/250000)⟩, ⟨areaIndex (2,4,9),true,(353059/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(291909/1000000)⟩, ⟨areaIndex (1,4,7),true,(150483/500000)⟩, ⟨areaIndex (1,3,5),true,(178689/250000)⟩,
   ⟨areaIndex (0,4,7),true,(1903/6250)⟩, ⟨areaIndex (0,3,9),false,(14283/20000)⟩, ⟨areaIndex (0,5,7),false,(302347/500000)⟩,
   ⟨areaIndex (0,4,5),false,(223227/500000)⟩, ⟨areaIndex (7,8,9),true,(10761/100000)⟩, ⟨areaIndex (2,7,8),true,(139939/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 49,[540, 537, 21],⟨areaIndex (3,5,8),true,(294929/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 534, 532],⟨areaIndex (4,5,9),true,(316523/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 535, 12],⟨areaIndex (4,8,9),true,(297937/1000000)⟩⟩, .regular ⟨.polynomial 29,[1],⟨areaIndex (2,5,9),false,(683477/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[2],⟨areaIndex (3,4,9),false,(281807/500000)⟩⟩, .regular ⟨.polynomial 31,[43],⟨areaIndex (3,4,5),false,(65063/250000)⟩⟩,
   .regular ⟨.polynomial 58,[9],⟨areaIndex (2,3,4),false,(708091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[531, 31, 13, 21, 14, 2],⟨areaIndex (3,7,9),false,(52233/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[532, 8, 33, 24, 585, 36, 41],⟨areaIndex (1,2,8),true,(6423/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[533, 9, 34, 25, 38, 36, 48],⟨areaIndex (1,8,9),true,(63631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[533, 9, 58, 26, 19, 4],⟨areaIndex (4,5,8),false,(38701/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[46, 33, 571, 36, 587, 51, 24],⟨areaIndex (1,3,8),true,(52547/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(52547/200000)⟩, ⟨areaIndex (4,5,8),false,(38701/125000)⟩, ⟨areaIndex (1,8,9),true,(63631/250000)⟩,
   ⟨areaIndex (1,2,8),true,(6423/40000)⟩, ⟨areaIndex (3,7,9),false,(52233/125000)⟩, ⟨areaIndex (2,3,4),false,(708091/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(65063/250000)⟩, ⟨areaIndex (3,4,9),false,(281807/500000)⟩, ⟨areaIndex (2,5,9),false,(683477/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(297937/1000000)⟩, ⟨areaIndex (4,5,9),true,(316523/1000000)⟩, ⟨areaIndex (3,5,8),true,(294929/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[533, 545, 55, 18, 450, 520, 8],⟨areaIndex (2,5,7),false,(22383/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[21, 34, 573, 61, 584, 51, 39],⟨areaIndex (2,3,8),true,(282483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[529, 14, 566, 2, 589, 582],⟨areaIndex (0,4,8),true,(114167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[530, 15, 567, 3, 573, 563, 17],⟨areaIndex (2,8,9),true,(86079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[531, 16, 568, 4, 528, 557],⟨areaIndex (4,8,9),false,(127611/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[529, 550, 32, 21, 593, 541, 451],⟨areaIndex (0,3,7),false,(392207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[530, 551, 33, 22, 47, 539],⟨areaIndex (0,7,9),false,(95583/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[531, 552, 34, 23, 59, 560],⟨areaIndex (3,4,7),true,(21249/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[532, 17, 10, 572, 597, 547, 545],⟨areaIndex (0,2,8),false,(99387/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[533, 18, 11, 573, 533],⟨areaIndex (1,8,9),false,(98881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[494, 21, 567, 8, 460, 589],⟨areaIndex (0,5,8),true,(164779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[495, 22, 568, 9, 53, 28],⟨areaIndex (1,5,8),true,(6293/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(6293/40000)⟩, ⟨areaIndex (0,5,8),true,(164779/1000000)⟩, ⟨areaIndex (1,8,9),false,(98881/200000)⟩,
   ⟨areaIndex (0,2,8),false,(99387/200000)⟩, ⟨areaIndex (3,4,7),true,(21249/200000)⟩, ⟨areaIndex (0,7,9),false,(95583/200000)⟩,
   ⟨areaIndex (0,3,7),false,(392207/1000000)⟩, ⟨areaIndex (4,8,9),false,(127611/250000)⟩, ⟨areaIndex (2,8,9),true,(86079/500000)⟩,
   ⟨areaIndex (0,4,8),true,(114167/1000000)⟩, ⟨areaIndex (2,3,8),true,(282483/1000000)⟩, ⟨areaIndex (2,5,7),false,(22383/40000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[496, 23, 569, 10, 496],⟨areaIndex (2,3,8),false,(519071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[497, 24, 570, 11, 18, 19],⟨areaIndex (3,4,8),false,(62001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[13, 47, 37, 571, 574, 564, 562],⟨areaIndex (3,8,9),true,(27903/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 49, 564, 7, 461, 68, 44],⟨areaIndex (0,7,9),true,(270841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 50, 565, 8, 22, 17],⟨areaIndex (4,5,7),false,(241873/1000000)⟩⟩, .regular ⟨.polynomial 32,[589, 39],⟨areaIndex (0,4,9),true,(35373/50000)⟩⟩,
   .regular ⟨.polynomial 33,[42, 567],⟨areaIndex (1,3,4),true,(710489/1000000)⟩⟩, .regular ⟨.polynomial 35,[43, 41],⟨areaIndex (1,4,9),true,(725099/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 569],⟨areaIndex (2,3,5),true,(739789/1000000)⟩⟩, .regular ⟨.polynomial 50,[556, 49, 10],⟨areaIndex (3,5,8),false,(32143/62500)⟩⟩,
   .regular ⟨.polynomial 37,[19, 594, 56],⟨areaIndex (0,4,7),true,(152247/500000)⟩⟩, .regular ⟨.polynomial 1,[556, 7, 568],⟨areaIndex (0,4,7),false,(64537/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(64537/125000)⟩, ⟨areaIndex (0,4,7),true,(152247/500000)⟩, ⟨areaIndex (3,5,8),false,(32143/62500)⟩,
   ⟨areaIndex (2,3,5),true,(739789/1000000)⟩, ⟨areaIndex (1,4,9),true,(725099/1000000)⟩, ⟨areaIndex (1,3,4),true,(710489/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(35373/50000)⟩, ⟨areaIndex (4,5,7),false,(241873/1000000)⟩, ⟨areaIndex (0,7,9),true,(270841/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(27903/200000)⟩, ⟨areaIndex (3,4,8),false,(62001/125000)⟩, ⟨areaIndex (2,3,8),false,(519071/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 2,[13, 596, 57],⟨areaIndex (0,5,7),true,(91677/250000)⟩⟩, .regular ⟨.polynomial 38,[28, 589, 583],⟨areaIndex (1,2,4),true,(13863/40000)⟩⟩,
   .regular ⟨.polynomial 59,[26, 14, 37],⟨areaIndex (1,3,5),true,(714989/1000000)⟩⟩, .regular ⟨.polynomial 67,[584, 23, 569],⟨areaIndex (2,5,9),true,(179079/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 577, 62],⟨areaIndex (3,4,8),true,(74143/250000)⟩⟩, .regular ⟨.polynomial 42,[618, 2, 615, 69, 516],⟨areaIndex (1,2,5),true,(258571/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[619, 10, 617, 600, 560],⟨areaIndex (0,1,9),true,(6291/62500)⟩⟩, .regular ⟨.polynomial 68,[518, 555, 618, 70, 12],⟨areaIndex (0,1,9),false,(362741/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 592, 602, 11, 40],⟨areaIndex (1,2,3),true,(27169/200000)⟩⟩, .regular ⟨.polynomial 63,[0, 583, 6, 593, 517],⟨areaIndex (1,3,9),true,(57549/500000)⟩⟩,
   .regular ⟨.polynomial 52,[13, 583, 32, 586, 12],⟨areaIndex (2,3,7),true,(9243/50000)⟩⟩, .regular ⟨.polynomial 8,[622, 6, 615, 599, 562],⟨areaIndex (0,4,8),true,(114169/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(114169/1000000)⟩, ⟨areaIndex (2,3,7),true,(9243/50000)⟩, ⟨areaIndex (1,3,9),true,(57549/500000)⟩,
   ⟨areaIndex (1,2,3),true,(27169/200000)⟩, ⟨areaIndex (0,1,9),false,(362741/1000000)⟩, ⟨areaIndex (0,1,9),true,(6291/62500)⟩,
   ⟨areaIndex (1,2,5),true,(258571/1000000)⟩, ⟨areaIndex (3,4,8),true,(74143/250000)⟩, ⟨areaIndex (2,5,9),true,(179079/500000)⟩,
   ⟨areaIndex (1,3,5),true,(714989/1000000)⟩, ⟨areaIndex (1,2,4),true,(13863/40000)⟩, ⟨areaIndex (0,5,7),true,(91677/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 44,[17, 581, 52, 589, 560],⟨areaIndex (3,4,7),true,(106247/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 48, 10, 594, 521],⟨areaIndex (1,5,8),true,(157391/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 587, 610, 1, 32],⟨areaIndex (4,7,8),true,(48697/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 588, 611, 591, 33],⟨areaIndex (5,7,8),true,(21801/200000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 583, 15, 585, 33],⟨areaIndex (4,5,7),true,(32653/250000)⟩⟩, .regular ⟨.polynomial 11,[34, 24, 18, 584, 16],⟨areaIndex (4,7,9),false,(238001/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[601, 585, 55, 587, 25],⟨areaIndex (2,7,9),true,(83603/500000)⟩⟩, .regular ⟨.polynomial 55,[601, 54, 600, 14, 30],⟨areaIndex (4,5,8),true,(105977/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 58, 26, 614, 568],⟨areaIndex (0,2,9),true,(57227/500000)⟩⟩, .regular ⟨.polynomial 47,[588, 9, 590, 34, 55, 617, 28],⟨areaIndex (0,8,9),true,(114479/500000)⟩⟩,
   .regular ⟨.polynomial 48,[72, 603, 595, 496, 618, 25, 45],⟨areaIndex (0,3,8),true,(100561/500000)⟩⟩, .regular ⟨.polynomial 70,[635, 604, 626, 50, 633, 45, 573],⟨areaIndex (0,2,8),true,(479/3125)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(479/3125)⟩, ⟨areaIndex (0,3,8),true,(100561/500000)⟩, ⟨areaIndex (0,8,9),true,(114479/500000)⟩,
   ⟨areaIndex (0,2,9),true,(57227/500000)⟩, ⟨areaIndex (4,5,8),true,(105977/1000000)⟩, ⟨areaIndex (2,7,9),true,(83603/500000)⟩,
   ⟨areaIndex (4,7,9),false,(238001/1000000)⟩, ⟨areaIndex (4,5,7),true,(32653/250000)⟩, ⟨areaIndex (5,7,8),true,(21801/200000)⟩,
   ⟨areaIndex (4,7,8),true,(48697/500000)⟩, ⟨areaIndex (1,5,8),true,(157391/1000000)⟩, ⟨areaIndex (3,4,7),true,(106247/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 14,[41, 34, 593, 1, 30, 597, 25],⟨areaIndex (3,8,9),false,(501001/1000000)⟩⟩, .regular ⟨.polynomial 15,[65, 34, 594, 49, 29, 598, 35],⟨areaIndex (1,7,9),true,(26987/100000)⟩⟩,
   .regular ⟨.polynomial 16,[599, 32, 622, 603, 3, 595, 45],⟨areaIndex (0,3,7),true,(91241/500000)⟩⟩, .regular ⟨.polynomial 17,[600, 31, 75, 604, 51, 596, 46],⟨areaIndex (1,3,7),true,(40027/200000)⟩⟩,
   .regular ⟨.polynomial 18,[640, 13, 33, 624, 639, 601, 588],⟨areaIndex (1,7,8),true,(55327/500000)⟩⟩, .regular ⟨.polynomial 19,[636, 13, 32, 625, 503, 602, 588],⟨areaIndex (2,7,8),true,(69983/500000)⟩⟩,
   .regular ⟨.polynomial 20,[607, 626, 36, 603, 500, 15, 590],⟨areaIndex (7,8,9),true,(861/8000)⟩⟩, .regular ⟨.polynomial 71,[46, 8, 42],⟨areaIndex (0,2,3),false,(203721/250000)⟩⟩,
   .regular ⟨.polynomial 53,[636, 591, 62],⟨areaIndex (0,4,5),false,(446389/1000000)⟩⟩, .regular ⟨.polynomial 22,[592, 6, 609],⟨areaIndex (0,5,7),false,(120931/200000)⟩⟩,
   .regular ⟨.polynomial 72,[593, 11, 47],⟨areaIndex (3,5,8),false,(128559/250000)⟩⟩, .regular ⟨.polynomial 56,[8, 52, 63],⟨areaIndex (0,3,9),false,(713297/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(713297/1000000)⟩, ⟨areaIndex (3,5,8),false,(128559/250000)⟩, ⟨areaIndex (0,5,7),false,(120931/200000)⟩,
   ⟨areaIndex (0,4,5),false,(446389/1000000)⟩, ⟨areaIndex (0,2,3),false,(203721/250000)⟩, ⟨areaIndex (7,8,9),true,(861/8000)⟩,
   ⟨areaIndex (2,7,8),true,(69983/500000)⟩, ⟨areaIndex (1,7,8),true,(55327/500000)⟩, ⟨areaIndex (1,3,7),true,(40027/200000)⟩,
   ⟨areaIndex (0,3,7),true,(91241/500000)⟩, ⟨areaIndex (1,7,9),true,(26987/100000)⟩, ⟨areaIndex (3,8,9),false,(501001/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 23,[24, 632, 21],⟨areaIndex (0,4,7),true,(304563/1000000)⟩⟩, .regular ⟨.polynomial 23,[37, 633, 22],⟨areaIndex (0,4,8),false,(162951/500000)⟩⟩,
   .regular ⟨.polynomial 24,[51, 634, 22],⟨areaIndex (0,5,7),true,(5731/15625)⟩⟩, .regular ⟨.polynomial 73,[52, 17, 605],⟨areaIndex (0,5,9),true,(486737/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[45, 590, 70],⟨areaIndex (1,4,5),false,(269967/500000)⟩⟩, .regular ⟨.polynomial 61,[65, 27, 76],⟨areaIndex (1,3,5),true,(143011/200000)⟩⟩,
   .regular ⟨.polynomial 25,[630, 13, 27],⟨areaIndex (1,4,7),true,(37631/125000)⟩⟩, .regular ⟨.polynomial 75,[0, 591, 612],⟨areaIndex (1,7,9),false,(245647/500000)⟩⟩,
   .regular ⟨.polynomial 76,[30, 15, 28],⟨areaIndex (1,5,7),true,(7541/20000)⟩⟩, .regular ⟨.polynomial 77,[31, 71, 611],⟨areaIndex (1,5,9),true,(100983/200000)⟩⟩,
   .regular ⟨.polynomial 78,[35, 629, 33],⟨areaIndex (2,3,4),true,(384107/1000000)⟩⟩, .regular ⟨.polynomial 57,[629, 628, 27],⟨areaIndex (2,4,5),true,(291977/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(291977/1000000)⟩, ⟨areaIndex (2,3,4),true,(384107/1000000)⟩, ⟨areaIndex (1,5,9),true,(100983/200000)⟩,
   ⟨areaIndex (1,5,7),true,(7541/20000)⟩, ⟨areaIndex (1,7,9),false,(245647/500000)⟩, ⟨areaIndex (1,4,7),true,(37631/125000)⟩,
   ⟨areaIndex (1,3,5),true,(143011/200000)⟩, ⟨areaIndex (1,4,5),false,(269967/500000)⟩, ⟨areaIndex (0,5,9),true,(486737/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(5731/15625)⟩, ⟨areaIndex (0,4,8),false,(162951/500000)⟩, ⟨areaIndex (0,4,7),true,(304563/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 65,[631, 29, 617],⟨areaIndex (2,4,9),true,(176603/500000)⟩⟩, .regular ⟨.polynomial 62,[630, 19, 33],⟨areaIndex (2,5,7),true,(341971/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 623, 35],⟨areaIndex (3,4,8),true,(296641/1000000)⟩⟩, .regular ⟨.polynomial 49,[627, 624, 35],⟨areaIndex (3,5,8),true,(59001/200000)⟩⟩,
   .regular ⟨.polynomial 27,[35, 621, 619],⟨areaIndex (4,5,9),true,(79153/250000)⟩⟩, .regular ⟨.polynomial 66,[38, 622, 22],⟨areaIndex (4,8,9),true,(298019/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[59],⟨areaIndex (0,1,4),false,(289511/1000000)⟩⟩, .regular ⟨.polynomial 80,[7],⟨areaIndex (2,4,9),false,(708023/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (2,5,9),false,(170847/250000)⟩⟩, .regular ⟨.polynomial 54,[4],⟨areaIndex (3,4,9),false,(22541/40000)⟩⟩,
   .regular ⟨.polynomial 31,[61],⟨areaIndex (3,4,5),false,(260211/1000000)⟩⟩, .regular ⟨.polynomial 58,[11],⟨areaIndex (2,3,4),false,(708023/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(708023/1000000)⟩, ⟨areaIndex (3,4,5),false,(260211/1000000)⟩, ⟨areaIndex (3,4,9),false,(22541/40000)⟩,
   ⟨areaIndex (2,5,9),false,(170847/250000)⟩, ⟨areaIndex (2,4,9),false,(708023/1000000)⟩, ⟨areaIndex (0,1,4),false,(289511/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(298019/1000000)⟩, ⟨areaIndex (4,5,9),true,(79153/250000)⟩, ⟨areaIndex (3,5,8),true,(59001/200000)⟩,
   ⟨areaIndex (3,4,8),true,(296641/1000000)⟩, ⟨areaIndex (2,5,7),true,(341971/1000000)⟩, ⟨areaIndex (2,4,9),true,(176603/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[620, 47, 23, 33, 571, 5],⟨areaIndex (0,1,7),false,(65757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[621, 48, 24, 34, 25, 3],⟨areaIndex (3,7,9),false,(52177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[622, 11, 50, 39, 573, 7],⟨areaIndex (0,1,8),false,(96087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[623, 12, 51, 40, 676, 54, 61],⟨areaIndex (1,2,8),true,(20077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[624, 13, 52, 41, 57, 54, 68],⟨areaIndex (1,8,9),true,(127293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[624, 641, 26, 38, 675, 615],⟨areaIndex (1,5,7),false,(335211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[625, 14, 79, 43, 625],⟨areaIndex (0,5,8),false,(38401/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[626, 15, 80, 44, 677, 617],⟨areaIndex (1,5,8),false,(400847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[627, 16, 81, 45, 542, 576],⟨areaIndex (2,5,8),false,(299229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[628, 17, 82, 46, 36, 10],⟨areaIndex (4,5,8),false,(38691/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[70, 55, 666, 58, 682, 75, 42],⟨areaIndex (1,3,8),true,(262777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[628, 640, 79, 34, 682, 619],⟨areaIndex (1,4,7),false,(253617/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(253617/500000)⟩, ⟨areaIndex (1,3,8),true,(262777/1000000)⟩, ⟨areaIndex (4,5,8),false,(38691/125000)⟩,
   ⟨areaIndex (2,5,8),false,(299229/1000000)⟩, ⟨areaIndex (1,5,8),false,(400847/1000000)⟩, ⟨areaIndex (0,5,8),false,(38401/100000)⟩,
   ⟨areaIndex (1,5,7),false,(335211/500000)⟩, ⟨areaIndex (1,8,9),true,(127293/500000)⟩, ⟨areaIndex (1,2,8),true,(20077/125000)⟩,
   ⟨areaIndex (0,1,8),false,(96087/500000)⟩, ⟨areaIndex (3,7,9),false,(52177/125000)⟩, ⟨areaIndex (0,1,7),false,(65757/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,8, false⟩,[629, 641, 80, 35, 563, 660, 86],⟨areaIndex (1,7,8),false,(250947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,4, false⟩,[630, 642, 81, 36, 679, 17],⟨areaIndex (2,4,7),false,(46977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[631, 643, 82, 37, 548, 618, 17],⟨areaIndex (2,5,7),false,(279757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[632, 644, 83, 38, 35, 616],⟨areaIndex (5,7,9),false,(52229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,4, false⟩,[42, 60, 672, 89, 687, 666, 4],⟨areaIndex (1,4,8),false,(291489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[43, 61, 673, 90, 684, 80, 66],⟨areaIndex (2,3,8),true,(282553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[629, 27, 666, 7, 689, 682],⟨areaIndex (0,4,8),true,(114179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[630, 28, 667, 8, 673, 663, 30],⟨areaIndex (2,8,9),true,(21527/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[631, 29, 668, 9, 628, 657],⟨areaIndex (4,8,9),false,(510401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[632, 30, 669, 10, 37, 653, 650],⟨areaIndex (7,8,9),false,(250459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,2, true⟩,[630, 651, 56, 39, 695, 645, 643],⟨areaIndex (0,2,7),false,(161261/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[631, 652, 57, 40, 695, 643, 553],⟨areaIndex (0,3,7),false,(98029/250000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(98029/250000)⟩, ⟨areaIndex (0,2,7),false,(161261/250000)⟩, ⟨areaIndex (7,8,9),false,(250459/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(510401/1000000)⟩, ⟨areaIndex (2,8,9),true,(21527/125000)⟩, ⟨areaIndex (0,4,8),true,(114179/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(282553/1000000)⟩, ⟨areaIndex (1,4,8),false,(291489/1000000)⟩, ⟨areaIndex (5,7,9),false,(52229/200000)⟩,
   ⟨areaIndex (2,5,7),false,(279757/500000)⟩, ⟨areaIndex (2,4,7),false,(46977/125000)⟩, ⟨areaIndex (1,7,8),false,(250947/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[632, 653, 58, 41, 77, 641],⟨areaIndex (0,7,9),false,(477833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,2, true⟩,[633, 654, 59, 42, 639, 637],⟨areaIndex (1,2,7),false,(73193/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[634, 655, 60, 43, 637, 76],⟨areaIndex (1,3,7),false,(219923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,3, true⟩,[635, 656, 61, 44, 642, 27, 671],⟨areaIndex (2,3,7),false,(217087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, true⟩,[636, 657, 62, 45, 640, 32],⟨areaIndex (2,7,9),false,(440777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[637, 658, 63, 46, 94, 666],⟨areaIndex (3,4,7),true,(6641/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,3,8, false⟩,[638, 659, 64, 47, 19, 100, 99],⟨areaIndex (3,7,8),false,(100101/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[639, 37, 26, 679, 704, 654, 652],⟨areaIndex (0,2,8),false,(496849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[640, 38, 27, 680, 704, 652, 562],⟨areaIndex (0,3,8),false,(4937/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[641, 39, 28, 681, 86, 650],⟨areaIndex (0,8,9),false,(91507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,2, true⟩,[642, 40, 29, 682, 648, 646],⟨areaIndex (1,2,8),false,(481087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[643, 41, 30, 683, 646, 85],⟨areaIndex (1,3,8),false,(234923/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(234923/500000)⟩, ⟨areaIndex (1,2,8),false,(481087/1000000)⟩, ⟨areaIndex (0,8,9),false,(91507/200000)⟩,
   ⟨areaIndex (0,3,8),false,(4937/12500)⟩, ⟨areaIndex (0,2,8),false,(496849/1000000)⟩, ⟨areaIndex (3,7,8),false,(100101/500000)⟩,
   ⟨areaIndex (3,4,7),true,(6641/62500)⟩, ⟨areaIndex (2,7,9),false,(440777/1000000)⟩, ⟨areaIndex (2,3,7),false,(217087/500000)⟩,
   ⟨areaIndex (1,3,7),false,(219923/500000)⟩, ⟨areaIndex (1,2,7),false,(73193/125000)⟩, ⟨areaIndex (0,7,9),false,(477833/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[644, 42, 31, 684, 644],⟨areaIndex (1,8,9),false,(494323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[605, 673, 47, 86, 710, 709, 707],⟨areaIndex (0,1,7),true,(2299/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[606, 46, 679, 20, 572, 701],⟨areaIndex (0,5,8),true,(164803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[607, 47, 680, 21, 93, 57],⟨areaIndex (1,5,8),true,(157419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[608, 48, 681, 22, 608],⟨areaIndex (2,3,8),false,(103799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[609, 49, 682, 23, 54, 645],⟨areaIndex (2,4,8),false,(156079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,7, true⟩,[610, 50, 683, 24, 91, 27],⟨areaIndex (2,7,8),false,(150603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[611, 51, 684, 25, 648, 46],⟨areaIndex (2,8,9),false,(87089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[612, 52, 685, 26, 44, 45],⟨areaIndex (3,4,8),false,(495921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[613, 53, 686, 27, 48, 679],⟨areaIndex (5,8,9),false,(371817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[31, 90, 76, 687, 690, 680, 678],⟨areaIndex (3,8,9),true,(139529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,7, false⟩,[50, 673, 27, 688, 33, 114, 676],⟨areaIndex (4,7,8),false,(278263/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(278263/1000000)⟩, ⟨areaIndex (3,8,9),true,(139529/1000000)⟩, ⟨areaIndex (5,8,9),false,(371817/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(495921/1000000)⟩, ⟨areaIndex (2,8,9),false,(87089/200000)⟩, ⟨areaIndex (2,7,8),false,(150603/500000)⟩,
   ⟨areaIndex (2,4,8),false,(156079/500000)⟩, ⟨areaIndex (2,3,8),false,(103799/200000)⟩, ⟨areaIndex (1,5,8),true,(157419/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(164803/1000000)⟩, ⟨areaIndex (0,1,7),true,(2299/20000)⟩, ⟨areaIndex (1,8,9),false,(494323/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[3, 93, 681, 18, 715, 714, 84],⟨areaIndex (0,2,7),true,(107157/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[4, 94, 682, 19, 16, 30],⟨areaIndex (0,7,8),false,(107429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[5, 95, 683, 20, 580, 116, 88],⟨areaIndex (0,7,9),true,(270909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[6, 96, 684, 21, 102, 109, 47],⟨areaIndex (1,2,7),true,(18067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[7, 97, 685, 22, 7],⟨areaIndex (3,4,7),false,(305527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[8, 98, 686, 23, 693, 78],⟨areaIndex (3,5,7),false,(299371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[9, 99, 687, 24, 55, 44],⟨areaIndex (4,5,7),false,(241797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[80, 99, 688, 691, 118, 37],⟨areaIndex (2,3,7),true,(184891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, true⟩,[35, 85, 685, 101, 46, 10],⟨areaIndex (5,7,8),false,(145467/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(145467/500000)⟩, ⟨areaIndex (2,3,7),true,(184891/1000000)⟩, ⟨areaIndex (4,5,7),false,(241797/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(299371/1000000)⟩, ⟨areaIndex (3,4,7),false,(305527/1000000)⟩, ⟨areaIndex (1,2,7),true,(18067/100000)⟩,
   ⟨areaIndex (0,7,9),true,(270909/1000000)⟩, ⟨areaIndex (0,7,8),false,(107429/500000)⟩, ⟨areaIndex (0,2,7),true,(107157/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(109267074119/500000000000)⟩, ⟨areaIndex (0,1,3),true,(30243928269/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(5732917757/50000000000)⟩, ⟨areaIndex (0,1,4),false,(289511/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(18476716041/62500000000)⟩, ⟨areaIndex (0,1,7),true,(2299/20000)⟩,
   ⟨areaIndex (0,1,7),false,(65757/250000)⟩, ⟨areaIndex (0,1,8),true,(98969/1000000)⟩, ⟨areaIndex (0,1,8),false,(96087/500000)⟩,
   ⟨areaIndex (0,1,9),true,(6291/62500)⟩, ⟨areaIndex (0,1,9),false,(362741/1000000)⟩, ⟨areaIndex (0,2,3),true,(63330260673/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(203721/250000)⟩, ⟨areaIndex (0,2,4),true,(373979543557/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(842222021621/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(287911/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(107157/500000)⟩,
   ⟨areaIndex (0,2,7),false,(161261/250000)⟩, ⟨areaIndex (0,2,8),true,(479/3125)⟩, ⟨areaIndex (0,2,8),false,(496849/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(57227/500000)⟩, ⟨areaIndex (0,2,9),false,(551256707101/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(33063812051/40000000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(91241/500000)⟩, ⟨areaIndex (0,3,7),false,(98029/250000)⟩, ⟨areaIndex (0,3,8),true,(100561/500000)⟩,
   ⟨areaIndex (0,3,8),false,(4937/12500)⟩, ⟨areaIndex (0,3,9),true,(149083/1000000)⟩, ⟨areaIndex (0,3,9),false,(713297/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(960495169/10000000000)⟩, ⟨areaIndex (0,4,5),false,(446389/1000000)⟩, ⟨areaIndex (0,4,7),true,(304563/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(64537/125000)⟩, ⟨areaIndex (0,4,8),true,(114179/1000000)⟩, ⟨areaIndex (0,4,8),false,(162951/500000)⟩,
   ⟨areaIndex (0,4,9),true,(35373/50000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(5731/15625)⟩,
   ⟨areaIndex (0,5,7),false,(120931/200000)⟩, ⟨areaIndex (0,5,8),true,(164803/1000000)⟩, ⟨areaIndex (0,5,8),false,(38401/100000)⟩,
   ⟨areaIndex (0,5,9),true,(486737/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(107429/500000)⟩, ⟨areaIndex (0,7,9),true,(270909/1000000)⟩, ⟨areaIndex (0,7,9),false,(477833/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(114479/500000)⟩, ⟨areaIndex (0,8,9),false,(91507/200000)⟩, ⟨areaIndex (1,2,3),true,(27169/200000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(13863/40000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(258571/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(18067/100000)⟩,
   ⟨areaIndex (1,2,7),false,(73193/125000)⟩, ⟨areaIndex (1,2,8),true,(20077/125000)⟩, ⟨areaIndex (1,2,8),false,(481087/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(14244029697/31250000000)⟩, ⟨areaIndex (1,3,4),true,(710489/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(21578914687/25000000000)⟩, ⟨areaIndex (1,3,5),true,(143011/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(40027/200000)⟩, ⟨areaIndex (1,3,7),false,(219923/500000)⟩, ⟨areaIndex (1,3,8),true,(262777/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(234923/500000)⟩, ⟨areaIndex (1,3,9),true,(57549/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(8327783757/50000000000)⟩, ⟨areaIndex (1,4,5),false,(269967/500000)⟩, ⟨areaIndex (1,4,7),true,(37631/125000)⟩,
   ⟨areaIndex (1,4,7),false,(253617/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(291489/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(725099/1000000)⟩, ⟨areaIndex (1,4,9),false,(44267082243/50000000000)⟩, ⟨areaIndex (1,5,7),true,(7541/20000)⟩,
   ⟨areaIndex (1,5,7),false,(335211/500000)⟩, ⟨areaIndex (1,5,8),true,(157419/1000000)⟩, ⟨areaIndex (1,5,8),false,(400847/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(100983/200000)⟩, ⟨areaIndex (1,5,9),false,(11954973163/12500000000)⟩, ⟨areaIndex (1,7,8),true,(55327/500000)⟩,
   ⟨areaIndex (1,7,8),false,(250947/1000000)⟩, ⟨areaIndex (1,7,9),true,(26987/100000)⟩, ⟨areaIndex (1,7,9),false,(245647/500000)⟩,
   ⟨areaIndex (1,8,9),true,(127293/500000)⟩, ⟨areaIndex (1,8,9),false,(494323/1000000)⟩, ⟨areaIndex (2,3,4),true,(384107/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(708023/1000000)⟩, ⟨areaIndex (2,3,5),true,(739789/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(184891/1000000)⟩, ⟨areaIndex (2,3,7),false,(217087/500000)⟩, ⟨areaIndex (2,3,8),true,(282553/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(103799/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(108260461569/250000000000)⟩,
   ⟨areaIndex (2,4,5),true,(291977/1000000)⟩, ⟨areaIndex (2,4,5),false,(614358919621/1000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(46977/125000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(156079/500000)⟩,
   ⟨areaIndex (2,4,9),true,(176603/500000)⟩, ⟨areaIndex (2,4,9),false,(708023/1000000)⟩, ⟨areaIndex (2,5,7),true,(341971/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(279757/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(299229/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(179079/500000)⟩, ⟨areaIndex (2,5,9),false,(170847/250000)⟩, ⟨areaIndex (2,7,8),true,(69983/500000)⟩,
   ⟨areaIndex (2,7,8),false,(150603/500000)⟩, ⟨areaIndex (2,7,9),true,(83603/500000)⟩, ⟨areaIndex (2,7,9),false,(440777/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(21527/125000)⟩, ⟨areaIndex (2,8,9),false,(87089/200000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(260211/1000000)⟩, ⟨areaIndex (3,4,7),true,(6641/62500)⟩, ⟨areaIndex (3,4,7),false,(305527/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(296641/1000000)⟩, ⟨areaIndex (3,4,8),false,(495921/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(22541/40000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(299371/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(59001/200000)⟩, ⟨areaIndex (3,5,8),false,(128559/250000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(100101/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(52177/125000)⟩, ⟨areaIndex (3,8,9),true,(139529/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(501001/1000000)⟩, ⟨areaIndex (4,5,7),true,(32653/250000)⟩, ⟨areaIndex (4,5,7),false,(241797/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(105977/1000000)⟩, ⟨areaIndex (4,5,8),false,(38691/125000)⟩, ⟨areaIndex (4,5,9),true,(79153/250000)⟩,
   ⟨areaIndex (4,5,9),false,(35630521/62500000)⟩, ⟨areaIndex (4,7,8),true,(48697/500000)⟩, ⟨areaIndex (4,7,8),false,(278263/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(238001/1000000)⟩, ⟨areaIndex (4,8,9),true,(298019/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(510401/1000000)⟩, ⟨areaIndex (5,7,8),true,(21801/200000)⟩, ⟨areaIndex (5,7,8),false,(145467/500000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),false,(52229/200000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(371817/1000000)⟩, ⟨areaIndex (7,8,9),true,(861/8000)⟩, ⟨areaIndex (7,8,9),false,(250459/1000000)⟩]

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
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmpmStage1
