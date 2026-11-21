module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(286651/1000000)), ((21139/200000),(370699/1000000)), ((496721/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((28237/200000),(584613/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((1407/3125),(907/1000)), ((346179/1000000),(389611/500000)), ((215833/1000000),(126631/200000)), ((241541/500000),(82747/100000)), ((71/100),(1)), ((119863/1000000),(107753/200000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(953804947/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(103218769/125000000)⟩, ⟨areaIndex (1,4,9),false,(89005106213/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(17590848043/20000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),false,(321849208517/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(83833183913/100000000000)⟩, ⟨areaIndex (0,2,4),false,(211495501017/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(40072203/125000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(13457899787/100000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(179544334059/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(65469317963/250000000000)⟩, ⟨areaIndex (0,2,4),true,(24675390629/62500000000)⟩, ⟨areaIndex (0,2,3),true,(133471540771/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10994893787/100000000000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953804947/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (103218769/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89005106213/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (17590848043/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (321849208517/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (83833183913/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (211495501017/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (40072203/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13457899787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (179544334059/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (65469317963/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (24675390629/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (133471540771/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10994893787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 1 2 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 1 4 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 2 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 4 5 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 3 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 3 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 0 3 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 9 0 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 9 1 3 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 0 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 3 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,5,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,5,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (1,2,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,4,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,5,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,8,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 4 0 2 3 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 0 3 4 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 8 0 3 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 7 9 0 2 3 4

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,3,5,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 1 4 3 5 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 4 0 3 7 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 4 1 3 7 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 5 1 3 8 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,2,4,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,4,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,2,4) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,4,7) 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 7 1 2 3 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (3,7,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,4,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def terms76 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   clause76_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 50, 25],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[46, 41, 45, 44, 5],⟨areaIndex (1,2,3),true,(101667/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 29, 52, 45, 15],⟨areaIndex (1,3,7),true,(93757/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 29, 55, 38, 6],⟨areaIndex (0,3,9),true,(84177/500000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 29, 54, 40, 16],⟨areaIndex (2,3,7),true,(50769/500000)⟩⟩, .regular ⟨.polynomial 5,[57, 29, 54, 33, 17],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 28, 56, 0, 17],⟨areaIndex (3,4,7),true,(115121/1000000)⟩⟩, .regular ⟨.polynomial 7,[58, 29, 57, 31, 18],⟨areaIndex (3,5,7),true,(113703/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 31, 39, 36, 10],⟨areaIndex (4,5,9),true,(54407/500000)⟩⟩, .regular ⟨.polynomial 9,[54, 58, 42, 69, 47, 65, 22],⟨areaIndex (1,2,8),true,(69617/500000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 59, 28, 70, 48, 61, 23],⟨areaIndex (1,5,8),true,(27709/200000)⟩⟩, .regular ⟨.polynomial 11,[0, 7, 26, 71, 48, 60, 23],⟨areaIndex (1,8,9),true,(28819/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(28819/200000)⟩, ⟨areaIndex (1,5,8),true,(27709/200000)⟩, ⟨areaIndex (1,2,8),true,(69617/500000)⟩,
   ⟨areaIndex (4,5,9),true,(54407/500000)⟩, ⟨areaIndex (3,5,7),true,(113703/1000000)⟩, ⟨areaIndex (3,4,7),true,(115121/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(25703/250000)⟩, ⟨areaIndex (2,3,7),true,(50769/500000)⟩, ⟨areaIndex (0,3,9),true,(84177/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93757/1000000)⟩, ⟨areaIndex (1,2,3),true,(101667/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 8, 27, 68, 43, 61, 24],⟨areaIndex (2,8,9),true,(134437/1000000)⟩⟩, .regular ⟨.polynomial 13,[31, 9, 28, 65, 4, 62, 25],⟨areaIndex (4,8,9),true,(62807/500000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 66, 34, 62, 37, 61, 24],⟨areaIndex (3,5,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 15,[66, 53, 0, 74, 64, 54, 21],⟨areaIndex (0,5,8),true,(2072/15625)⟩⟩,
   .regular ⟨.polynomial 16,[39, 61, 47, 59, 51, 55, 18],⟨areaIndex (1,4,9),true,(37217/125000)⟩⟩, .regular ⟨.polynomial 17,[32, 60, 37, 56, 40, 55, 21],⟨areaIndex (3,5,8),true,(143853/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 49, 38, 72, 14, 50, 20],⟨areaIndex (0,8,9),true,(43657/250000)⟩⟩, .regular ⟨.polynomial 19,[55, 36, 50, 12, 54, 38, 19],⟨areaIndex (2,4,7),true,(32339/250000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 6, 42, 66, 69, 37, 21],⟨areaIndex (0,7,8),true,(5117/50000)⟩⟩, .regular ⟨.polynomial 21,[18, 7, 43, 4, 62, 38, 22],⟨areaIndex (1,7,8),true,(18851/200000)⟩⟩,
   .regular ⟨.polynomial 22,[74, 38, 69, 14, 71, 41, 21],⟨areaIndex (3,4,8),true,(29119/200000)⟩⟩, .regular ⟨.polynomial 23,[75, 39, 51, 2, 71, 45, 35],⟨areaIndex (4,7,8),true,(23493/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(23493/250000)⟩, ⟨areaIndex (3,4,8),true,(29119/200000)⟩, ⟨areaIndex (1,7,8),true,(18851/200000)⟩,
   ⟨areaIndex (0,7,8),true,(5117/50000)⟩, ⟨areaIndex (2,4,7),true,(32339/250000)⟩, ⟨areaIndex (0,8,9),true,(43657/250000)⟩,
   ⟨areaIndex (3,5,8),true,(143853/1000000)⟩, ⟨areaIndex (1,4,9),true,(37217/125000)⟩, ⟨areaIndex (0,5,8),true,(2072/15625)⟩,
   ⟨areaIndex (3,5,8),true,(132293/1000000)⟩, ⟨areaIndex (4,8,9),true,(62807/500000)⟩, ⟨areaIndex (2,8,9),true,(134437/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 53, 58, 45, 60, 41, 27],⟨areaIndex (5,7,9),true,(60029/500000)⟩⟩, .regular ⟨.polynomial 25,[75, 4, 47],⟨areaIndex (0,3,8),true,(14417/50000)⟩⟩,
   .regular ⟨.polynomial 26,[73, 5, 2],⟨areaIndex (0,4,7),true,(9041/31250)⟩⟩, .regular ⟨.polynomial 27,[11, 6, 43],⟨areaIndex (0,5,7),true,(81987/250000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 66, 61],⟨areaIndex (1,2,4),true,(162617/500000)⟩⟩, .regular ⟨.polynomial 29,[26, 7, 51],⟨areaIndex (1,3,8),true,(70253/250000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 18, 45],⟨areaIndex (1,5,9),true,(9391/25000)⟩⟩, .regular ⟨.polynomial 31,[26, 61, 53],⟨areaIndex (2,3,8),true,(143769/500000)⟩⟩,
   .regular ⟨.polynomial 32,[64, 19, 47],⟨areaIndex (2,5,9),true,(320437/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 54, 50],⟨areaIndex (3,4,9),true,(301121/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[86],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 35,[63],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,9),true,(301121/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(320437/1000000)⟩, ⟨areaIndex (2,3,8),true,(143769/500000)⟩, ⟨areaIndex (1,5,9),true,(9391/25000)⟩,
   ⟨areaIndex (1,3,8),true,(70253/250000)⟩, ⟨areaIndex (1,2,4),true,(162617/500000)⟩, ⟨areaIndex (0,5,7),true,(81987/250000)⟩,
   ⟨areaIndex (0,4,7),true,(9041/31250)⟩, ⟨areaIndex (0,3,8),true,(14417/50000)⟩, ⟨areaIndex (5,7,9),true,(60029/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [32, 1] ⟨areaIndex (1,3,9),true,(23599/200000)⟩, .regular ⟨.polynomial 37,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[72],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[52, 32, 12, 89, 99, 82],⟨areaIndex (1,3,7),true,(48873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[53, 17, 87, 14, 101, 38, 11],⟨areaIndex (1,2,8),true,(173837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,9, false⟩,[53, 33, 13, 91, 98, 4, 10],⟨areaIndex (1,7,9),true,(66089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[54, 34, 14, 92, 98, 78],⟨areaIndex (2,3,7),true,(107817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[55, 35, 15, 93, 96, 78, 10],⟨areaIndex (2,7,9),true,(14629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[56, 26, 28, 18, 97, 79, 11],⟨areaIndex (2,8,9),true,(16751/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[54, 60, 26, 29, 97, 73, 11],⟨areaIndex (3,4,8),true,(187861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[55, 61, 27, 30, 19, 65, 63],⟨areaIndex (4,7,8),true,(113743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[54, 80, 85, 6, 55, 8],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(631343/1000000)⟩, ⟨areaIndex (4,7,8),true,(113743/1000000)⟩, ⟨areaIndex (3,4,8),true,(187861/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(16751/100000)⟩, ⟨areaIndex (2,7,9),true,(14629/125000)⟩, ⟨areaIndex (2,3,7),true,(107817/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(66089/500000)⟩, ⟨areaIndex (1,2,8),true,(173837/1000000)⟩, ⟨areaIndex (1,3,7),true,(48873/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(23599/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[55, 81, 86, 7, 6, 4, 65],⟨areaIndex (7,8,9),true,(3143/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[55, 3, 87, 19, 109, 62],⟨areaIndex (0,3,8),false,(107669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[56, 4, 88, 20, 108, 101, 98],⟨areaIndex (0,5,8),true,(156547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[57, 5, 89, 21, 57],⟨areaIndex (1,3,8),false,(299341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,3,4, false⟩,[0, 74, 30, 12, 95, 6],⟨areaIndex (3,4,7),true,(69239/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,5, false⟩,[1, 75, 31, 13, 95, 35],⟨areaIndex (3,5,7),true,(131293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[6, 76, 84, 11, 88, 82, 72],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[56, 72, 76, 2, 23, 88, 10],⟨areaIndex (2,7,8),true,(8371/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[57, 73, 77, 3, 38, 74, 71],⟨areaIndex (5,7,8),true,(49907/500000)⟩⟩, .regular ⟨.polynomial 39,[79, 10],⟨areaIndex (0,3,4),true,(713593/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[80, 1],⟨areaIndex (0,3,5),true,(43729/62500)⟩⟩, .regular ⟨.polynomial 41,[81, 12],⟨areaIndex (1,3,4),true,(713593/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(713593/1000000)⟩, ⟨areaIndex (0,3,5),true,(43729/62500)⟩, ⟨areaIndex (0,3,4),true,(713593/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(49907/500000)⟩, ⟨areaIndex (2,7,8),true,(8371/62500)⟩, ⟨areaIndex (4,5,7),true,(60199/500000)⟩,
   ⟨areaIndex (3,5,7),true,(131293/1000000)⟩, ⟨areaIndex (3,4,7),true,(69239/500000)⟩, ⟨areaIndex (1,3,8),false,(299341/500000)⟩,
   ⟨areaIndex (0,5,8),true,(156547/1000000)⟩, ⟨areaIndex (0,3,8),false,(107669/200000)⟩, ⟨areaIndex (7,8,9),true,(3143/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[82, 3],⟨areaIndex (2,3,5),true,(43729/62500)⟩⟩, .regular ⟨.polynomial 43,[20, 99, 94],⟨areaIndex (1,2,4),true,(359837/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 40, 84],⟨areaIndex (1,3,8),true,(285001/1000000)⟩⟩, .regular ⟨.polynomial 45,[20, 43, 10],⟨areaIndex (2,3,4),true,(375651/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 8, 86],⟨areaIndex (2,3,8),true,(334753/1000000)⟩⟩, .regular ⟨.polynomial 47,[97, 20, 80],⟨areaIndex (2,5,9),true,(35351/100000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 87, 83],⟨areaIndex (3,4,9),true,(162239/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 88, 42],⟨areaIndex (3,5,9),true,(344351/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[90, 89, 19],⟨areaIndex (3,8,9),true,(17911/62500)⟩⟩, .regular ⟨.polynomial 51,[130, 10, 127, 125, 34],⟨areaIndex (0,2,5),true,(73443/250000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 33, 114, 10, 74],⟨areaIndex (1,2,3),true,(61133/500000)⟩⟩, .regular ⟨.polynomial 52,[7, 5, 106, 105, 33],⟨areaIndex (2,4,9),true,(8751/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(8751/50000)⟩, ⟨areaIndex (1,2,3),true,(61133/500000)⟩, ⟨areaIndex (0,2,5),true,(73443/250000)⟩,
   ⟨areaIndex (3,8,9),true,(17911/62500)⟩, ⟨areaIndex (3,5,9),true,(344351/1000000)⟩, ⟨areaIndex (3,4,9),true,(162239/500000)⟩,
   ⟨areaIndex (2,5,9),true,(35351/100000)⟩, ⟨areaIndex (2,3,8),true,(334753/1000000)⟩, ⟨areaIndex (2,3,4),true,(375651/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(285001/1000000)⟩, ⟨areaIndex (1,2,4),true,(359837/1000000)⟩, ⟨areaIndex (2,3,5),true,(43729/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[132, 19, 122, 12, 85],⟨areaIndex (1,3,7),true,(104131/1000000)⟩⟩, .regular ⟨.polynomial 3,[129, 6, 15, 108, 34],⟨areaIndex (0,3,9),true,(212179/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[130, 20, 124, 13, 86],⟨areaIndex (2,3,7),true,(113751/1000000)⟩⟩, .regular ⟨.polynomial 6,[17, 97, 125, 29, 25],⟨areaIndex (3,4,7),true,(155727/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 98, 126, 58, 26],⟨areaIndex (3,5,7),true,(72859/500000)⟩⟩, .regular ⟨.polynomial 53,[136, 31, 19, 115, 83],⟨areaIndex (0,4,8),true,(12367/125000)⟩⟩,
   .regular ⟨.polynomial 54,[112, 11, 6, 106, 39],⟨areaIndex (4,5,9),true,(18517/125000)⟩⟩, .regular ⟨.polynomial 10,[118, 53, 97, 139, 117, 20, 92],⟨areaIndex (1,5,8),true,(140673/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[98, 6, 95, 22, 1, 54, 92],⟨areaIndex (4,8,9),true,(9147/62500)⟩⟩, .regular ⟨.polynomial 55,[137, 119, 16, 140, 55, 19, 87],⟨areaIndex (0,2,8),true,(188037/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 20, 16, 22, 117, 121, 44],⟨areaIndex (1,4,9),true,(214271/500000)⟩⟩, .regular ⟨.polynomial 56,[25, 17, 16, 13, 9, 117, 45],⟨areaIndex (0,4,9),true,(112123/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(112123/250000)⟩, ⟨areaIndex (1,4,9),true,(214271/500000)⟩, ⟨areaIndex (0,2,8),true,(188037/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(9147/62500)⟩, ⟨areaIndex (1,5,8),true,(140673/1000000)⟩, ⟨areaIndex (4,5,9),true,(18517/125000)⟩,
   ⟨areaIndex (0,4,8),true,(12367/125000)⟩, ⟨areaIndex (3,5,7),true,(72859/500000)⟩, ⟨areaIndex (3,4,7),true,(155727/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(113751/1000000)⟩, ⟨areaIndex (0,3,9),true,(212179/1000000)⟩, ⟨areaIndex (1,3,7),true,(104131/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[58, 18, 15, 14, 10, 116, 46],⟨areaIndex (0,8,9),true,(113479/500000)⟩⟩, .regular ⟨.polynomial 19,[24, 102, 19, 9, 120, 30, 49],⟨areaIndex (2,4,7),true,(41707/250000)⟩⟩,
   .regular ⟨.polynomial 20,[136, 5, 108, 2, 60, 103, 87],⟨areaIndex (0,7,8),true,(118351/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 6, 109, 4, 24, 104, 88],⟨areaIndex (1,7,8),true,(58789/500000)⟩⟩,
   .regular ⟨.polynomial 57,[30, 103, 21, 37, 14, 106, 98],⟨areaIndex (3,5,8),true,(31107/200000)⟩⟩, .regular ⟨.polynomial 58,[145, 106, 31, 45, 144, 110, 50],⟨areaIndex (0,7,9),true,(201187/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[102, 140, 13],⟨areaIndex (0,5,7),false,(641419/1000000)⟩⟩, .regular ⟨.polynomial 25,[141, 4, 113],⟨areaIndex (0,3,8),true,(304351/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 5, 45],⟨areaIndex (0,4,7),true,(33103/100000)⟩⟩, .regular ⟨.polynomial 27,[42, 6, 36],⟨areaIndex (0,5,7),true,(46839/125000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 6, 116],⟨areaIndex (1,3,8),true,(314709/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 7, 38],⟨areaIndex (1,5,7),true,(71613/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(71613/200000)⟩, ⟨areaIndex (1,3,8),true,(314709/1000000)⟩, ⟨areaIndex (0,5,7),true,(46839/125000)⟩,
   ⟨areaIndex (0,4,7),true,(33103/100000)⟩, ⟨areaIndex (0,3,8),true,(304351/1000000)⟩, ⟨areaIndex (0,5,7),false,(641419/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(201187/1000000)⟩, ⟨areaIndex (3,5,8),true,(31107/200000)⟩, ⟨areaIndex (1,7,8),true,(58789/500000)⟩,
   ⟨areaIndex (0,7,8),true,(118351/1000000)⟩, ⟨areaIndex (2,4,7),true,(41707/250000)⟩, ⟨areaIndex (0,8,9),true,(113479/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[21, 40, 118],⟨areaIndex (2,3,8),true,(340687/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 118, 114],⟨areaIndex (3,4,9),true,(341727/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[40],⟨areaIndex (0,1,3),false,(286407/1000000)⟩⟩, .support 36 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [25, 0] ⟨areaIndex (1,3,9),true,(6111/40000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[114, 133, 22, 18, 10, 56, 117],⟨areaIndex (7,8,9),true,(107703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[114, 25, 8, 151, 161, 41],⟨areaIndex (1,3,7),true,(107241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[115, 26, 9, 152, 161, 108],⟨areaIndex (1,4,7),false,(119633/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[116, 57, 25, 11, 164, 32, 41],⟨areaIndex (1,2,8),true,(193327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[116, 27, 10, 154, 160, 43],⟨areaIndex (2,3,7),true,(59063/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[117, 16, 54, 13, 158, 140, 39],⟨areaIndex (2,8,9),true,(45771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[56, 128, 19, 156, 47, 17],⟨areaIndex (3,5,7),true,(147737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 50, 20, 56, 49, 135, 31],⟨areaIndex (3,4,8),true,(102441/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(102441/500000)⟩, ⟨areaIndex (3,5,7),true,(147737/1000000)⟩, ⟨areaIndex (2,8,9),true,(45771/250000)⟩,
   ⟨areaIndex (2,3,7),true,(59063/500000)⟩, ⟨areaIndex (1,2,8),true,(193327/1000000)⟩, ⟨areaIndex (1,4,7),false,(119633/200000)⟩,
   ⟨areaIndex (1,3,7),true,(107241/1000000)⟩, ⟨areaIndex (7,8,9),true,(107703/1000000)⟩, ⟨areaIndex (1,3,9),true,(6111/40000)⟩,
   ⟨areaIndex (0,1,3),false,(286407/1000000)⟩, ⟨areaIndex (3,4,9),true,(341727/1000000)⟩, ⟨areaIndex (2,3,8),true,(340687/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[117, 123, 23, 57, 15, 53, 125],⟨areaIndex (4,7,8),true,(3913/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[115, 1, 147, 14, 169, 122],⟨areaIndex (0,3,8),false,(129799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[116, 2, 148, 15, 168, 51, 158],⟨areaIndex (0,5,8),true,(78573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[116, 4, 15, 9, 155, 146, 45],⟨areaIndex (2,7,9),true,(60607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[113, 129, 133, 36, 15, 145, 6],⟨areaIndex (2,7,8),true,(29281/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[114, 130, 134, 37, 24, 131, 128],⟨areaIndex (5,7,8),true,(5069/50000)⟩⟩,
   .regular ⟨.polynomial 39,[136, 5],⟨areaIndex (0,3,4),true,(362533/500000)⟩⟩, .regular ⟨.polynomial 40,[137, 1],⟨areaIndex (0,3,5),true,(70123/100000)⟩⟩,
   .regular ⟨.polynomial 41,[138, 7],⟨areaIndex (1,3,4),true,(362533/500000)⟩⟩, .regular ⟨.polynomial 61,[139, 3],⟨areaIndex (1,3,5),true,(70123/100000)⟩⟩,
   .regular ⟨.polynomial 42,[140, 4],⟨areaIndex (2,3,5),true,(70123/100000)⟩⟩, .regular ⟨.polynomial 43,[15, 157, 152],⟨areaIndex (1,2,4),true,(379327/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(379327/1000000)⟩, ⟨areaIndex (2,3,5),true,(70123/100000)⟩, ⟨areaIndex (1,3,5),true,(70123/100000)⟩,
   ⟨areaIndex (1,3,4),true,(362533/500000)⟩, ⟨areaIndex (0,3,5),true,(70123/100000)⟩, ⟨areaIndex (0,3,4),true,(362533/500000)⟩,
   ⟨areaIndex (5,7,8),true,(5069/50000)⟩, ⟨areaIndex (2,7,8),true,(29281/200000)⟩, ⟨areaIndex (2,7,9),true,(60607/500000)⟩,
   ⟨areaIndex (0,5,8),true,(78573/500000)⟩, ⟨areaIndex (0,3,8),false,(129799/250000)⟩, ⟨areaIndex (4,7,8),true,(3913/31250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[18, 32, 142],⟨areaIndex (1,3,8),true,(317819/1000000)⟩⟩, .regular ⟨.polynomial 45,[16, 35, 45],⟨areaIndex (2,3,4),true,(440681/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 9, 144],⟨areaIndex (2,3,8),true,(357531/1000000)⟩⟩, .regular ⟨.polynomial 47,[155, 17, 138],⟨areaIndex (2,5,9),true,(92271/250000)⟩⟩,
   .regular ⟨.polynomial 50,[146, 145, 23],⟨areaIndex (3,8,9),true,(293703/1000000)⟩⟩, .regular ⟨.polynomial 51,[186, 9, 183, 181, 26],⟨areaIndex (0,2,5),true,(157189/500000)⟩⟩,
   .regular ⟨.polynomial 62,[187, 8, 184, 55, 27],⟨areaIndex (1,2,5),true,(267399/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 27, 171, 10, 131],⟨areaIndex (1,2,3),true,(140871/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 4, 163, 162, 90],⟨areaIndex (2,4,9),true,(207933/1000000)⟩⟩, .regular ⟨.polynomial 2,[189, 53, 179, 12, 142],⟨areaIndex (1,3,7),true,(54257/500000)⟩⟩,
   .regular ⟨.polynomial 3,[186, 32, 15, 165, 91],⟨areaIndex (0,3,9),true,(44009/200000)⟩⟩, .regular ⟨.polynomial 4,[187, 24, 181, 12, 143],⟨areaIndex (2,3,7),true,(118903/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(118903/1000000)⟩, ⟨areaIndex (0,3,9),true,(44009/200000)⟩, ⟨areaIndex (1,3,7),true,(54257/500000)⟩,
   ⟨areaIndex (2,4,9),true,(207933/1000000)⟩, ⟨areaIndex (1,2,3),true,(140871/1000000)⟩, ⟨areaIndex (1,2,5),true,(267399/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(157189/500000)⟩, ⟨areaIndex (3,8,9),true,(293703/1000000)⟩, ⟨areaIndex (2,5,9),true,(92271/250000)⟩,
   ⟨areaIndex (2,3,8),true,(357531/1000000)⟩, ⟨areaIndex (2,3,4),true,(440681/1000000)⟩, ⟨areaIndex (1,3,8),true,(317819/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[17, 154, 182, 24, 22],⟨areaIndex (3,4,7),true,(6663/40000)⟩⟩, .regular ⟨.polynomial 7,[17, 155, 183, 44, 23],⟨areaIndex (3,5,7),true,(76733/500000)⟩⟩,
   .regular ⟨.polynomial 63,[6, 36, 17, 169, 95],⟨areaIndex (1,3,9),true,(40073/250000)⟩⟩, .regular ⟨.polynomial 53,[194, 27, 20, 173, 141],⟨areaIndex (0,4,8),true,(102277/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[170, 38, 7, 164, 97],⟨areaIndex (4,5,9),true,(9941/62500)⟩⟩, .regular ⟨.polynomial 10,[176, 45, 155, 197, 175, 21, 150],⟨areaIndex (1,5,8),true,(143417/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[156, 7, 153, 23, 1, 46, 150],⟨areaIndex (4,8,9),true,(77433/500000)⟩⟩, .regular ⟨.polynomial 55,[195, 177, 16, 198, 47, 19, 145],⟨areaIndex (0,2,8),true,(204179/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 178, 26, 23, 162, 179, 37],⟨areaIndex (3,5,8),true,(167671/1000000)⟩⟩, .regular ⟨.polynomial 65,[191, 174, 163, 196, 49, 55, 102],⟨areaIndex (0,7,8),true,(66671/500000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 175, 164, 22, 21, 56, 103],⟨areaIndex (1,7,8),true,(136463/1000000)⟩⟩, .regular ⟨.polynomial 18,[51, 19, 18, 17, 12, 175, 105],⟨areaIndex (0,8,9),true,(62053/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(62053/250000)⟩, ⟨areaIndex (1,7,8),true,(136463/1000000)⟩, ⟨areaIndex (0,7,8),true,(66671/500000)⟩,
   ⟨areaIndex (3,5,8),true,(167671/1000000)⟩, ⟨areaIndex (0,2,8),true,(204179/1000000)⟩, ⟨areaIndex (4,8,9),true,(77433/500000)⟩,
   ⟨areaIndex (1,5,8),true,(143417/1000000)⟩, ⟨areaIndex (4,5,9),true,(9941/62500)⟩, ⟨areaIndex (0,4,8),true,(102277/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(40073/250000)⟩, ⟨areaIndex (3,5,7),true,(76733/500000)⟩, ⟨areaIndex (3,4,7),true,(6663/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 67,[23, 20, 19, 17, 9, 176, 106],⟨areaIndex (1,8,9),true,(232353/1000000)⟩⟩, .regular ⟨.polynomial 19,[26, 162, 21, 12, 180, 90, 109],⟨areaIndex (2,4,7),true,(175181/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[202, 163, 31, 34, 201, 167, 107],⟨areaIndex (0,7,9),true,(103627/500000)⟩⟩, .regular ⟨.polynomial 68,[7, 11, 180],⟨areaIndex (0,2,4),true,(12483/31250)⟩⟩,
   .regular ⟨.polynomial 59,[160, 198, 14],⟨areaIndex (0,5,7),false,(633671/1000000)⟩⟩, .regular ⟨.polynomial 25,[199, 7, 171],⟨areaIndex (0,3,8),true,(159671/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 8, 41],⟨areaIndex (0,4,7),true,(72167/200000)⟩⟩, .regular ⟨.polynomial 27,[40, 9, 37],⟨areaIndex (0,5,7),true,(97967/250000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 9, 174],⟨areaIndex (1,3,8),true,(337977/1000000)⟩⟩, .regular ⟨.polynomial 69,[191, 8, 14],⟨areaIndex (1,4,9),true,(480219/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 11, 40],⟨areaIndex (1,5,7),true,(19063/50000)⟩⟩, .regular ⟨.polynomial 31,[23, 42, 177],⟨areaIndex (2,3,8),true,(89577/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(89577/250000)⟩, ⟨areaIndex (1,5,7),true,(19063/50000)⟩, ⟨areaIndex (1,4,9),true,(480219/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(337977/1000000)⟩, ⟨areaIndex (0,5,7),true,(97967/250000)⟩, ⟨areaIndex (0,4,7),true,(72167/200000)⟩,
   ⟨areaIndex (0,3,8),true,(159671/500000)⟩, ⟨areaIndex (0,5,7),false,(633671/1000000)⟩, ⟨areaIndex (0,2,4),true,(12483/31250)⟩,
   ⟨areaIndex (0,7,9),true,(103627/500000)⟩, ⟨areaIndex (2,4,7),true,(175181/1000000)⟩, ⟨areaIndex (1,8,9),true,(232353/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[23, 177, 173],⟨areaIndex (3,4,9),true,(14103/40000)⟩⟩, .regular ⟨.polynomial 34,[42],⟨areaIndex (0,1,3),false,(137467/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [27, 0] ⟨areaIndex (1,3,9),true,(160907/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[173, 192, 23, 19, 12, 47, 176],⟨areaIndex (7,8,9),true,(108971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[173, 27, 9, 210, 220, 43],⟨areaIndex (1,3,7),true,(11047/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[174, 28, 10, 211, 220, 167],⟨areaIndex (1,4,7),false,(585361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[175, 54, 26, 12, 223, 34, 42],⟨areaIndex (1,2,8),true,(207909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[176, 55, 27, 13, 220, 4, 9],⟨areaIndex (1,8,9),true,(124393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[176, 30, 12, 214, 220, 45],⟨areaIndex (2,3,7),true,(120641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[177, 24, 54, 15, 218, 200, 41],⟨areaIndex (2,8,9),true,(48293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[56, 188, 24, 216, 18, 127, 199],⟨areaIndex (2,4,7),false,(74899/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[57, 189, 25, 217, 51, 26],⟨areaIndex (3,5,7),true,(3891/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(3891/25000)⟩, ⟨areaIndex (2,4,7),false,(74899/200000)⟩, ⟨areaIndex (2,8,9),true,(48293/250000)⟩,
   ⟨areaIndex (2,3,7),true,(120641/1000000)⟩, ⟨areaIndex (1,8,9),true,(124393/500000)⟩, ⟨areaIndex (1,2,8),true,(207909/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(585361/1000000)⟩, ⟨areaIndex (1,3,7),true,(11047/100000)⟩, ⟨areaIndex (7,8,9),true,(108971/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(160907/1000000)⟩, ⟨areaIndex (0,1,3),false,(137467/500000)⟩, ⟨areaIndex (3,4,9),true,(14103/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[19, 54, 26, 57, 53, 196, 35],⟨areaIndex (3,4,8),true,(212369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[178, 184, 25, 58, 18, 114, 186],⟨areaIndex (4,7,8),true,(129027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[176, 1, 208, 17, 230, 183],⟨areaIndex (0,3,8),false,(510773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[177, 2, 209, 18, 230, 56],⟨areaIndex (0,4,8),true,(103213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[178, 3, 210, 19, 230, 56, 220],⟨areaIndex (0,5,8),true,(2458/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[178, 5, 18, 12, 217, 208, 49],⟨areaIndex (2,7,9),true,(123801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[178, 35, 10, 212, 182, 135, 209],⟨areaIndex (2,3,8),false,(631249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 197, 62, 10, 209, 203, 193],⟨areaIndex (4,5,7),true,(60201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[177, 193, 197, 43, 20, 209, 10],⟨areaIndex (2,7,8),true,(38149/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[178, 194, 198, 44, 36, 195, 192],⟨areaIndex (5,7,8),true,(51503/500000)⟩⟩,
   .regular ⟨.polynomial 39,[200, 8],⟨areaIndex (0,3,4),true,(728877/1000000)⟩⟩, .regular ⟨.polynomial 40,[201, 1],⟨areaIndex (0,3,5),true,(87857/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(87857/125000)⟩, ⟨areaIndex (0,3,4),true,(728877/1000000)⟩, ⟨areaIndex (5,7,8),true,(51503/500000)⟩,
   ⟨areaIndex (2,7,8),true,(38149/250000)⟩, ⟨areaIndex (4,5,7),true,(60201/500000)⟩, ⟨areaIndex (2,3,8),false,(631249/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(123801/1000000)⟩, ⟨areaIndex (0,5,8),true,(2458/15625)⟩, ⟨areaIndex (0,4,8),true,(103213/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(510773/1000000)⟩, ⟨areaIndex (4,7,8),true,(129027/1000000)⟩, ⟨areaIndex (3,4,8),true,(212369/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[202, 10],⟨areaIndex (1,3,4),true,(728877/1000000)⟩⟩, .regular ⟨.polynomial 61,[203, 3],⟨areaIndex (1,3,5),true,(87857/125000)⟩⟩,
   .regular ⟨.polynomial 42,[204, 4],⟨areaIndex (2,3,5),true,(87857/125000)⟩⟩, .regular ⟨.polynomial 70,[43, 11, 216],⟨areaIndex (0,2,4),true,(50049/125000)⟩⟩,
   .regular ⟨.polynomial 43,[21, 222, 217],⟨areaIndex (1,2,4),true,(393909/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 42, 207],⟨areaIndex (1,3,8),true,(339933/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[224, 43, 16],⟨areaIndex (1,4,7),true,(35849/100000)⟩⟩, .regular ⟨.polynomial 45,[22, 41, 54],⟨areaIndex (2,3,4),true,(462397/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 11, 210],⟨areaIndex (2,3,8),true,(366237/1000000)⟩⟩, .regular ⟨.polynomial 47,[221, 23, 204],⟨areaIndex (2,5,9),true,(94793/250000)⟩⟩,
   .regular ⟨.polynomial 50,[212, 211, 30],⟨areaIndex (3,8,9),true,(294971/1000000)⟩⟩, .regular ⟨.polynomial 51,[252, 11, 249, 247, 33],⟨areaIndex (0,2,5),true,(328047/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(328047/1000000)⟩, ⟨areaIndex (3,8,9),true,(294971/1000000)⟩, ⟨areaIndex (2,5,9),true,(94793/250000)⟩,
   ⟨areaIndex (2,3,8),true,(366237/1000000)⟩, ⟨areaIndex (2,3,4),true,(462397/1000000)⟩, ⟨areaIndex (1,4,7),true,(35849/100000)⟩,
   ⟨areaIndex (1,3,8),true,(339933/1000000)⟩, ⟨areaIndex (1,2,4),true,(393909/1000000)⟩, ⟨areaIndex (0,2,4),true,(50049/125000)⟩,
   ⟨areaIndex (2,3,5),true,(87857/125000)⟩, ⟨areaIndex (1,3,5),true,(87857/125000)⟩, ⟨areaIndex (1,3,4),true,(728877/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 62,[253, 10, 250, 64, 34],⟨areaIndex (1,2,5),true,(285401/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 34, 237, 12, 197],⟨areaIndex (1,2,3),true,(147371/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 4, 229, 228, 156],⟨areaIndex (2,4,9),true,(27739/125000)⟩⟩, .regular ⟨.polynomial 2,[255, 62, 245, 14, 208],⟨areaIndex (1,3,7),true,(27723/250000)⟩⟩,
   .regular ⟨.polynomial 3,[252, 39, 17, 231, 157],⟨areaIndex (0,3,9),true,(224553/1000000)⟩⟩, .regular ⟨.polynomial 4,[253, 29, 247, 14, 209],⟨areaIndex (2,3,7),true,(1898/15625)⟩⟩,
   .regular ⟨.polynomial 6,[19, 220, 248, 29, 27],⟨areaIndex (3,4,7),true,(171379/1000000)⟩⟩, .regular ⟨.polynomial 7,[19, 221, 249, 58, 28],⟨areaIndex (3,5,7),true,(79251/500000)⟩⟩,
   .regular ⟨.polynomial 72,[250, 9, 3, 222, 29],⟨areaIndex (3,7,9),true,(94593/1000000)⟩⟩, .regular ⟨.polynomial 63,[7, 44, 20, 236, 162],⟨areaIndex (1,3,9),true,(166081/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[261, 33, 23, 240, 208],⟨areaIndex (0,4,8),true,(1619/15625)⟩⟩, .regular ⟨.polynomial 54,[237, 46, 8, 231, 164],⟨areaIndex (4,5,9),true,(165057/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(165057/1000000)⟩, ⟨areaIndex (0,4,8),true,(1619/15625)⟩, ⟨areaIndex (1,3,9),true,(166081/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94593/1000000)⟩, ⟨areaIndex (3,5,7),true,(79251/500000)⟩, ⟨areaIndex (3,4,7),true,(171379/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1898/15625)⟩, ⟨areaIndex (0,3,9),true,(224553/1000000)⟩, ⟨areaIndex (1,3,7),true,(27723/250000)⟩,
   ⟨areaIndex (2,4,9),true,(27739/125000)⟩, ⟨areaIndex (1,2,3),true,(147371/1000000)⟩, ⟨areaIndex (1,2,5),true,(285401/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 10,[243, 54, 222, 264, 242, 24, 217],⟨areaIndex (1,5,8),true,(36501/250000)⟩⟩, .regular ⟨.polynomial 13,[223, 8, 220, 26, 1, 55, 217],⟨areaIndex (4,8,9),true,(20079/125000)⟩⟩,
   .regular ⟨.polynomial 55,[262, 244, 17, 265, 56, 21, 212],⟨areaIndex (0,2,8),true,(217027/1000000)⟩⟩, .regular ⟨.polynomial 64,[7, 245, 29, 26, 229, 246, 45],⟨areaIndex (3,5,8),true,(21853/125000)⟩⟩,
   .regular ⟨.polynomial 65,[258, 241, 230, 24, 58, 62, 169],⟨areaIndex (0,7,8),true,(141231/1000000)⟩⟩, .regular ⟨.polynomial 66,[13, 242, 231, 24, 23, 63, 170],⟨areaIndex (1,7,8),true,(73853/500000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 20, 19, 18, 13, 242, 172],⟨areaIndex (0,8,9),true,(65803/250000)⟩⟩, .regular ⟨.polynomial 67,[25, 21, 20, 18, 9, 243, 173],⟨areaIndex (1,8,9),true,(50391/200000)⟩⟩,
   .regular ⟨.polynomial 73,[18, 229, 247, 25, 256, 13, 45],⟨areaIndex (1,3,9),true,(84091/500000)⟩⟩, .regular ⟨.polynomial 19,[30, 230, 23, 14, 248, 37, 177],⟨areaIndex (2,4,7),true,(89911/500000)⟩⟩,
   .regular ⟨.polynomial 58,[270, 231, 35, 40, 30, 13, 175],⟨areaIndex (0,7,9),true,(53029/250000)⟩⟩, .regular ⟨.polynomial 68,[8, 12, 248],⟨areaIndex (0,2,4),true,(413643/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(413643/1000000)⟩, ⟨areaIndex (0,7,9),true,(53029/250000)⟩, ⟨areaIndex (2,4,7),true,(89911/500000)⟩,
   ⟨areaIndex (1,3,9),true,(84091/500000)⟩, ⟨areaIndex (1,8,9),true,(50391/200000)⟩, ⟨areaIndex (0,8,9),true,(65803/250000)⟩,
   ⟨areaIndex (1,7,8),true,(73853/500000)⟩, ⟨areaIndex (0,7,8),true,(141231/1000000)⟩, ⟨areaIndex (3,5,8),true,(21853/125000)⟩,
   ⟨areaIndex (0,2,8),true,(217027/1000000)⟩, ⟨areaIndex (4,8,9),true,(20079/125000)⟩, ⟨areaIndex (1,5,8),true,(36501/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[266, 7, 238],⟨areaIndex (0,3,8),true,(327231/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 8, 47],⟨areaIndex (0,4,7),true,(186937/500000)⟩⟩,
   .regular ⟨.polynomial 27,[45, 9, 40],⟨areaIndex (0,5,7),true,(401549/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 9, 241],⟨areaIndex (1,3,8),true,(175799/500000)⟩⟩,
   .regular ⟨.polynomial 69,[258, 8, 14],⟨areaIndex (1,4,9),true,(505587/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 11, 43],⟨areaIndex (1,5,7),true,(99179/250000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 45, 244],⟨areaIndex (2,3,8),true,(91767/250000)⟩⟩, .regular ⟨.polynomial 74,[245, 22, 63],⟨areaIndex (3,8,9),true,(74141/250000)⟩⟩,
   .regular ⟨.polynomial 34,[45],⟨areaIndex (0,1,3),false,(271123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[239, 258, 22, 18, 10, 51, 242],⟨areaIndex (7,8,9),true,(109867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[239, 27, 8, 276, 286, 45],⟨areaIndex (1,3,7),true,(55879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[240, 28, 9, 277, 286, 233],⟨areaIndex (1,4,7),false,(579691/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(579691/1000000)⟩, ⟨areaIndex (1,3,7),true,(55879/500000)⟩, ⟨areaIndex (7,8,9),true,(109867/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(271123/1000000)⟩, ⟨areaIndex (3,8,9),true,(74141/250000)⟩, ⟨areaIndex (2,3,8),true,(91767/250000)⟩,
   ⟨areaIndex (1,5,7),true,(99179/250000)⟩, ⟨areaIndex (1,4,9),true,(505587/1000000)⟩, ⟨areaIndex (1,3,8),true,(175799/500000)⟩,
   ⟨areaIndex (0,5,7),true,(401549/1000000)⟩, ⟨areaIndex (0,4,7),true,(186937/500000)⟩, ⟨areaIndex (0,3,8),true,(327231/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[241, 59, 25, 11, 289, 34, 43],⟨areaIndex (1,2,8),true,(8687/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[242, 60, 26, 12, 286, 16, 8],⟨areaIndex (1,8,9),true,(263339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[242, 30, 11, 280, 286, 47],⟨areaIndex (2,3,7),true,(6117/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[243, 23, 58, 14, 243],⟨areaIndex (0,5,8),false,(189041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[244, 24, 59, 15, 285, 267, 42],⟨areaIndex (2,8,9),true,(199397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[62, 255, 24, 283, 245, 1],⟨areaIndex (0,5,7),false,(78559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[63, 256, 25, 284, 18, 195, 267],⟨areaIndex (2,4,7),false,(366197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[64, 257, 26, 285, 55, 27],⟨areaIndex (3,5,7),true,(31961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[65, 258, 27, 286, 39, 12],⟨areaIndex (3,7,9),true,(94883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 59, 28, 64, 58, 265, 38],⟨areaIndex (3,4,8),true,(108419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[247, 253, 27, 65, 20, 62, 255],⟨areaIndex (4,7,8),true,(130873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[245, 1, 277, 19, 299, 252],⟨areaIndex (0,3,8),false,(252873/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(252873/500000)⟩, ⟨areaIndex (4,7,8),true,(130873/1000000)⟩, ⟨areaIndex (3,4,8),true,(108419/500000)⟩,
   ⟨areaIndex (3,7,9),true,(94883/1000000)⟩, ⟨areaIndex (3,5,7),true,(31961/200000)⟩, ⟨areaIndex (2,4,7),false,(366197/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(78559/125000)⟩, ⟨areaIndex (2,8,9),true,(199397/1000000)⟩, ⟨areaIndex (0,5,8),false,(189041/500000)⟩,
   ⟨areaIndex (2,3,7),true,(6117/50000)⟩, ⟨areaIndex (1,8,9),true,(263339/1000000)⟩, ⟨areaIndex (1,2,8),true,(8687/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[246, 2, 278, 20, 299, 61],⟨areaIndex (0,4,8),true,(4167/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[247, 3, 279, 21, 299, 61, 289],⟨areaIndex (0,5,8),true,(39371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[247, 6, 20, 15, 286, 277, 52],⟨areaIndex (2,7,9),true,(125299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[247, 37, 13, 281, 251, 204, 278],⟨areaIndex (2,3,8),false,(315537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 266, 67, 13, 278, 272, 262],⟨areaIndex (4,5,7),true,(12041/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[246, 262, 8, 46, 22, 278, 12],⟨areaIndex (2,7,8),true,(39/250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[247, 263, 9, 47, 38, 264, 261],⟨areaIndex (5,7,8),true,(25991/250000)⟩⟩, .regular ⟨.polynomial 39,[269, 8],⟨areaIndex (0,3,4),true,(730723/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[270, 1],⟨areaIndex (0,3,5),true,(351907/500000)⟩⟩, .regular ⟨.polynomial 41,[271, 10],⟨areaIndex (1,3,4),true,(730723/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[272, 3],⟨areaIndex (2,3,5),true,(351907/500000)⟩⟩, .regular ⟨.polynomial 70,[44, 10, 284],⟨areaIndex (0,2,4),true,(207101/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(207101/500000)⟩, ⟨areaIndex (2,3,5),true,(351907/500000)⟩, ⟨areaIndex (1,3,4),true,(730723/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(351907/500000)⟩, ⟨areaIndex (0,3,4),true,(730723/1000000)⟩, ⟨areaIndex (5,7,8),true,(25991/250000)⟩,
   ⟨areaIndex (2,7,8),true,(39/250)⟩, ⟨areaIndex (4,5,7),true,(12041/100000)⟩, ⟨areaIndex (2,3,8),false,(315537/500000)⟩,
   ⟨areaIndex (2,7,9),true,(125299/1000000)⟩, ⟨areaIndex (0,5,8),true,(39371/250000)⟩, ⟨areaIndex (0,4,8),true,(4167/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[23, 290, 285],⟨areaIndex (1,2,4),true,(16127/40000)⟩⟩, .regular ⟨.polynomial 44,[26, 43, 275],⟨areaIndex (1,3,8),true,(22029/62500)⟩⟩,
   .regular ⟨.polynomial 71,[292, 44, 15],⟨areaIndex (1,4,7),true,(371579/1000000)⟩⟩, .regular ⟨.polynomial 45,[24, 41, 56],⟨areaIndex (2,3,4),true,(473541/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 10, 278],⟨areaIndex (2,3,8),true,(18567/50000)⟩⟩, .regular ⟨.polynomial 47,[289, 24, 272],⟨areaIndex (2,5,9),true,(385397/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[59, 21, 275],⟨areaIndex (3,4,9),true,(179631/500000)⟩⟩, .regular ⟨.polynomial 50,[281, 22, 33],⟨areaIndex (3,8,9),true,(1191/4000)⟩⟩,
   .regular ⟨.polynomial 51,[321, 11, 318, 316, 35],⟨areaIndex (0,2,5),true,(166493/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 48, 305, 11, 265],⟨areaIndex (1,2,3),true,(30507/200000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 4, 297, 296, 224],⟨areaIndex (2,4,9),true,(229821/1000000)⟩⟩, .regular ⟨.polynomial 2,[323, 64, 313, 13, 276],⟨areaIndex (1,3,7),true,(111963/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(111963/1000000)⟩, ⟨areaIndex (2,4,9),true,(229821/1000000)⟩, ⟨areaIndex (1,2,3),true,(30507/200000)⟩,
   ⟨areaIndex (0,2,5),true,(166493/500000)⟩, ⟨areaIndex (3,8,9),true,(1191/4000)⟩, ⟨areaIndex (3,4,9),true,(179631/500000)⟩,
   ⟨areaIndex (2,5,9),true,(385397/1000000)⟩, ⟨areaIndex (2,3,8),true,(18567/50000)⟩, ⟨areaIndex (2,3,4),true,(473541/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(371579/1000000)⟩, ⟨areaIndex (1,3,8),true,(22029/62500)⟩, ⟨areaIndex (1,2,4),true,(16127/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 3,[320, 5, 16, 299, 225],⟨areaIndex (0,3,9),true,(227267/1000000)⟩⟩, .regular ⟨.polynomial 4,[321, 29, 315, 14, 277],⟨areaIndex (2,3,7),true,(122837/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 288, 316, 28, 26],⟨areaIndex (3,4,7),true,(174243/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 289, 317, 59, 27],⟨areaIndex (3,5,7),true,(161569/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[318, 8, 3, 290, 28],⟨areaIndex (3,7,9),true,(96543/1000000)⟩⟩, .regular ⟨.polynomial 53,[328, 31, 21, 307, 275],⟨areaIndex (0,4,8),true,(10437/100000)⟩⟩,
   .regular ⟨.polynomial 54,[304, 11, 7, 298, 231],⟨areaIndex (4,5,9),true,(21083/125000)⟩⟩, .regular ⟨.polynomial 10,[310, 54, 289, 331, 309, 22, 284],⟨areaIndex (1,5,8),true,(147377/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[290, 7, 287, 24, 1, 55, 284],⟨areaIndex (4,8,9),true,(81967/500000)⟩⟩, .regular ⟨.polynomial 55,[329, 311, 16, 332, 56, 20, 279],⟨areaIndex (0,2,8),true,(44929/200000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 312, 27, 24, 296, 313, 46],⟨areaIndex (3,5,8),true,(178561/1000000)⟩⟩, .regular ⟨.polynomial 65,[325, 308, 297, 23, 58, 61, 236],⟨areaIndex (0,7,8),true,(36759/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(36759/250000)⟩, ⟨areaIndex (3,5,8),true,(178561/1000000)⟩, ⟨areaIndex (0,2,8),true,(44929/200000)⟩,
   ⟨areaIndex (4,8,9),true,(81967/500000)⟩, ⟨areaIndex (1,5,8),true,(147377/1000000)⟩, ⟨areaIndex (4,5,9),true,(21083/125000)⟩,
   ⟨areaIndex (0,4,8),true,(10437/100000)⟩, ⟨areaIndex (3,7,9),true,(96543/1000000)⟩, ⟨areaIndex (3,5,7),true,(161569/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(174243/1000000)⟩, ⟨areaIndex (2,3,7),true,(122837/1000000)⟩, ⟨areaIndex (0,3,9),true,(227267/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 66,[12, 309, 298, 23, 22, 62, 237],⟨areaIndex (1,7,8),true,(154353/1000000)⟩⟩, .regular ⟨.polynomial 18,[60, 19, 17, 16, 12, 309, 239],⟨areaIndex (0,8,9),true,(13583/50000)⟩⟩,
   .regular ⟨.polynomial 73,[16, 295, 313, 23, 322, 11, 43],⟨areaIndex (1,3,9),true,(35471/200000)⟩⟩, .regular ⟨.polynomial 19,[28, 296, 21, 12, 314, 34, 243],⟨areaIndex (2,4,7),true,(91347/500000)⟩⟩,
   .regular ⟨.polynomial 58,[336, 297, 32, 37, 28, 11, 241],⟨areaIndex (0,7,9),true,(216883/1000000)⟩⟩, .regular ⟨.polynomial 68,[7, 11, 314],⟨areaIndex (0,2,4),true,(84403/200000)⟩⟩,
   .regular ⟨.polynomial 25,[332, 6, 304],⟨areaIndex (0,3,8),true,(83259/250000)⟩⟩, .regular ⟨.polynomial 26,[13, 7, 44],⟨areaIndex (0,4,7),true,(382279/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[42, 8, 37],⟨areaIndex (0,5,7),true,(102121/250000)⟩⟩, .regular ⟨.polynomial 29,[21, 8, 307],⟨areaIndex (1,3,8),true,(89829/250000)⟩⟩,
   .regular ⟨.polynomial 69,[324, 56, 13],⟨areaIndex (1,4,9),true,(520273/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 10, 40],⟨areaIndex (1,5,7),true,(202847/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(202847/500000)⟩, ⟨areaIndex (1,4,9),true,(520273/1000000)⟩, ⟨areaIndex (1,3,8),true,(89829/250000)⟩,
   ⟨areaIndex (0,5,7),true,(102121/250000)⟩, ⟨areaIndex (0,4,7),true,(382279/1000000)⟩, ⟨areaIndex (0,3,8),true,(83259/250000)⟩,
   ⟨areaIndex (0,2,4),true,(84403/200000)⟩, ⟨areaIndex (0,7,9),true,(216883/1000000)⟩, ⟨areaIndex (2,4,7),true,(91347/500000)⟩,
   ⟨areaIndex (1,3,9),true,(35471/200000)⟩, ⟨areaIndex (0,8,9),true,(13583/50000)⟩, ⟨areaIndex (1,7,8),true,(154353/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 31,[22, 42, 310],⟨areaIndex (2,3,8),true,(371837/1000000)⟩⟩, .regular ⟨.polynomial 74,[311, 20, 63],⟨areaIndex (3,8,9),true,(29941/100000)⟩⟩,
   .regular ⟨.polynomial 34,[42],⟨areaIndex (0,1,3),false,(269277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[305, 324, 21, 17, 10, 48, 308],⟨areaIndex (7,8,9),true,(110603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[305, 25, 8, 342, 352, 42],⟨areaIndex (1,3,7),true,(703/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[306, 26, 9, 343, 352, 299],⟨areaIndex (1,4,7),false,(57631/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[307, 56, 24, 11, 355, 32, 41],⟨areaIndex (1,2,8),true,(13977/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[308, 57, 25, 12, 352, 16, 8],⟨areaIndex (1,8,9),true,(6831/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[308, 28, 11, 346, 352, 45],⟨areaIndex (2,3,7),true,(30843/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[309, 22, 55, 14, 309],⟨areaIndex (0,5,8),false,(18427/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[310, 23, 56, 15, 351, 333, 40],⟨areaIndex (2,8,9),true,(5091/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[59, 321, 23, 349, 311, 1],⟨areaIndex (0,5,7),false,(78027/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(78027/125000)⟩, ⟨areaIndex (2,8,9),true,(5091/25000)⟩, ⟨areaIndex (0,5,8),false,(18427/50000)⟩,
   ⟨areaIndex (2,3,7),true,(30843/250000)⟩, ⟨areaIndex (1,8,9),true,(6831/25000)⟩, ⟨areaIndex (1,2,8),true,(13977/62500)⟩,
   ⟨areaIndex (1,4,7),false,(57631/100000)⟩, ⟨areaIndex (1,3,7),true,(703/6250)⟩, ⟨areaIndex (7,8,9),true,(110603/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(269277/1000000)⟩, ⟨areaIndex (3,8,9),true,(29941/100000)⟩, ⟨areaIndex (2,3,8),true,(371837/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[60, 322, 24, 350, 18, 261, 333],⟨areaIndex (2,4,7),false,(361131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[61, 323, 25, 351, 52, 26],⟨areaIndex (3,5,7),true,(162257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[62, 324, 26, 352, 37, 12],⟨areaIndex (3,7,9),true,(6053/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 56, 27, 61, 55, 331, 36],⟨areaIndex (3,4,8),true,(21971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[313, 319, 26, 62, 20, 59, 321],⟨areaIndex (4,7,8),true,(132027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[311, 1, 343, 19, 365, 318],⟨areaIndex (0,3,8),false,(100503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[312, 2, 344, 20, 365, 58],⟨areaIndex (0,4,8),true,(104729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[313, 3, 345, 21, 365, 58, 355],⟨areaIndex (0,5,8),true,(31517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[313, 6, 20, 15, 352, 343, 50],⟨areaIndex (2,7,9),true,(25243/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[313, 36, 13, 347, 317, 270, 344],⟨areaIndex (2,3,8),false,(315487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 332, 64, 13, 344, 338, 328],⟨areaIndex (4,5,7),true,(60207/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[312, 328, 8, 44, 22, 344, 12],⟨areaIndex (2,7,8),true,(2471/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(2471/15625)⟩, ⟨areaIndex (4,5,7),true,(60207/500000)⟩, ⟨areaIndex (2,3,8),false,(315487/500000)⟩,
   ⟨areaIndex (2,7,9),true,(25243/200000)⟩, ⟨areaIndex (0,5,8),true,(31517/200000)⟩, ⟨areaIndex (0,4,8),true,(104729/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(100503/200000)⟩, ⟨areaIndex (4,7,8),true,(132027/1000000)⟩, ⟨areaIndex (3,4,8),true,(21971/100000)⟩,
   ⟨areaIndex (3,7,9),true,(6053/62500)⟩, ⟨areaIndex (3,5,7),true,(162257/1000000)⟩, ⟨areaIndex (2,4,7),false,(361131/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[313, 329, 9, 45, 37, 330, 327],⟨areaIndex (5,7,8),true,(20893/200000)⟩⟩, .regular ⟨.polynomial 39,[335, 8],⟨areaIndex (0,3,4),true,(731877/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[336, 1],⟨areaIndex (0,3,5),true,(140863/200000)⟩⟩, .regular ⟨.polynomial 41,[337, 10],⟨areaIndex (1,3,4),true,(731877/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[338, 3],⟨areaIndex (2,3,5),true,(140863/200000)⟩⟩, .regular ⟨.polynomial 70,[43, 10, 350],⟨areaIndex (0,2,4),true,(211187/500000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 356, 351],⟨areaIndex (1,2,4),true,(12801/31250)⟩⟩, .regular ⟨.polynomial 44,[26, 42, 341],⟨areaIndex (1,3,8),true,(359833/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[358, 43, 15],⟨areaIndex (1,4,7),true,(18969/50000)⟩⟩, .regular ⟨.polynomial 45,[24, 41, 54],⟨areaIndex (2,3,4),true,(480309/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[25, 10, 344],⟨areaIndex (2,3,8),true,(93629/250000)⟩⟩, .regular ⟨.polynomial 47,[355, 24, 338],⟨areaIndex (2,5,9),true,(9741/25000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(9741/25000)⟩, ⟨areaIndex (2,3,8),true,(93629/250000)⟩, ⟨areaIndex (2,3,4),true,(480309/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(18969/50000)⟩, ⟨areaIndex (1,3,8),true,(359833/1000000)⟩, ⟨areaIndex (1,2,4),true,(12801/31250)⟩,
   ⟨areaIndex (0,2,4),true,(211187/500000)⟩, ⟨areaIndex (2,3,5),true,(140863/200000)⟩, ⟨areaIndex (1,3,4),true,(731877/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(140863/200000)⟩, ⟨areaIndex (0,3,4),true,(731877/1000000)⟩, ⟨areaIndex (5,7,8),true,(20893/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 48,[57, 21, 341],⟨areaIndex (3,4,9),true,(364091/1000000)⟩⟩, .regular ⟨.polynomial 50,[347, 22, 33],⟨areaIndex (3,8,9),true,(300451/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[387, 11, 384, 382, 35],⟨areaIndex (0,2,5),true,(167721/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 48, 371, 11, 331],⟨areaIndex (1,2,3),true,(158097/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 4, 363, 362, 290],⟨areaIndex (2,4,9),true,(3671/15625)⟩⟩, .regular ⟨.polynomial 2,[389, 62, 379, 13, 342],⟨areaIndex (1,3,7),true,(3519/31250)⟩⟩,
   .regular ⟨.polynomial 3,[386, 5, 16, 365, 291],⟨areaIndex (0,3,9),true,(57301/250000)⟩⟩, .regular ⟨.polynomial 4,[387, 29, 381, 14, 343],⟨areaIndex (2,3,7),true,(123633/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 354, 382, 28, 26],⟨areaIndex (3,4,7),true,(176109/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 355, 383, 58, 27],⟨areaIndex (3,5,7),true,(163393/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[384, 8, 3, 356, 28],⟨areaIndex (3,7,9),true,(49011/500000)⟩⟩, .regular ⟨.polynomial 53,[394, 31, 21, 373, 341],⟨areaIndex (0,4,8),true,(104851/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(104851/1000000)⟩, ⟨areaIndex (3,7,9),true,(49011/500000)⟩, ⟨areaIndex (3,5,7),true,(163393/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(176109/1000000)⟩, ⟨areaIndex (2,3,7),true,(123633/1000000)⟩, ⟨areaIndex (0,3,9),true,(57301/250000)⟩,
   ⟨areaIndex (1,3,7),true,(3519/31250)⟩, ⟨areaIndex (2,4,9),true,(3671/15625)⟩, ⟨areaIndex (1,2,3),true,(158097/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(167721/500000)⟩, ⟨areaIndex (3,8,9),true,(300451/1000000)⟩, ⟨areaIndex (3,4,9),true,(364091/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 54,[370, 11, 7, 364, 297],⟨areaIndex (4,5,9),true,(85597/500000)⟩⟩, .regular ⟨.polynomial 10,[376, 54, 355, 397, 375, 22, 350],⟨areaIndex (1,5,8),true,(37091/250000)⟩⟩,
   .regular ⟨.polynomial 13,[356, 7, 353, 24, 1, 55, 350],⟨areaIndex (4,8,9),true,(166331/1000000)⟩⟩, .regular ⟨.polynomial 55,[395, 377, 16, 398, 56, 20, 345],⟨areaIndex (0,2,8),true,(57537/250000)⟩⟩,
   .regular ⟨.polynomial 64,[6, 378, 27, 24, 362, 379, 46],⟨areaIndex (3,5,8),true,(45187/250000)⟩⟩, .regular ⟨.polynomial 65,[391, 374, 363, 23, 58, 61, 302],⟨areaIndex (0,7,8),true,(9429/62500)⟩⟩,
   .regular ⟨.polynomial 66,[12, 375, 364, 23, 22, 62, 303],⟨areaIndex (1,7,8),true,(7927/50000)⟩⟩, .regular ⟨.polynomial 18,[60, 19, 17, 16, 12, 375, 305],⟨areaIndex (0,8,9),true,(277689/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[16, 361, 379, 23, 388, 11, 43],⟨areaIndex (1,3,9),true,(36753/200000)⟩⟩, .regular ⟨.polynomial 19,[28, 362, 21, 12, 380, 34, 309],⟨areaIndex (2,4,7),true,(184617/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[402, 363, 32, 37, 28, 11, 307],⟨areaIndex (0,7,9),true,(109987/500000)⟩⟩, .regular ⟨.polynomial 68,[7, 11, 380],⟨areaIndex (0,2,4),true,(427999/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(427999/1000000)⟩, ⟨areaIndex (0,7,9),true,(109987/500000)⟩, ⟨areaIndex (2,4,7),true,(184617/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(36753/200000)⟩, ⟨areaIndex (0,8,9),true,(277689/1000000)⟩, ⟨areaIndex (1,7,8),true,(7927/50000)⟩,
   ⟨areaIndex (0,7,8),true,(9429/62500)⟩, ⟨areaIndex (3,5,8),true,(45187/250000)⟩, ⟨areaIndex (0,2,8),true,(57537/250000)⟩,
   ⟨areaIndex (4,8,9),true,(166331/1000000)⟩, ⟨areaIndex (1,5,8),true,(37091/250000)⟩, ⟨areaIndex (4,5,9),true,(85597/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[398, 6, 370],⟨areaIndex (0,3,8),true,(10527/31250)⟩⟩, .regular ⟨.polynomial 26,[13, 7, 44],⟨areaIndex (0,4,7),true,(193871/500000)⟩⟩,
   .regular ⟨.polynomial 27,[42, 8, 37],⟨areaIndex (0,5,7),true,(206457/500000)⟩⟩, .regular ⟨.polynomial 29,[21, 8, 373],⟨areaIndex (1,3,8),true,(91037/250000)⟩⟩,
   .regular ⟨.polynomial 69,[390, 56, 13],⟨areaIndex (1,4,9),true,(532571/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 10, 40],⟨areaIndex (1,5,7),true,(411369/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 42, 376],⟨areaIndex (2,3,8),true,(374777/1000000)⟩⟩, .regular ⟨.polynomial 74,[377, 20, 63],⟨areaIndex (3,8,9),true,(2413/8000)⟩⟩,
   .regular ⟨.polynomial 34,[42],⟨areaIndex (0,1,3),false,(268123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[371, 390, 21, 17, 10, 48, 374],⟨areaIndex (7,8,9),true,(4443/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[371, 25, 8, 408, 418, 42],⟨areaIndex (1,3,7),true,(7059/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[372, 26, 9, 409, 418, 365],⟨areaIndex (1,4,7),false,(143527/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(143527/250000)⟩, ⟨areaIndex (1,3,7),true,(7059/62500)⟩, ⟨areaIndex (7,8,9),true,(4443/40000)⟩,
   ⟨areaIndex (0,1,3),false,(268123/1000000)⟩, ⟨areaIndex (3,8,9),true,(2413/8000)⟩, ⟨areaIndex (2,3,8),true,(374777/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(411369/1000000)⟩, ⟨areaIndex (1,4,9),true,(532571/1000000)⟩, ⟨areaIndex (1,3,8),true,(91037/250000)⟩,
   ⟨areaIndex (0,5,7),true,(206457/500000)⟩, ⟨areaIndex (0,4,7),true,(193871/500000)⟩, ⟨areaIndex (0,3,8),true,(10527/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[373, 56, 24, 11, 421, 32, 41],⟨areaIndex (1,2,8),true,(57093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[374, 57, 25, 12, 418, 16, 8],⟨areaIndex (1,8,9),true,(280983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[374, 28, 11, 412, 418, 45],⟨areaIndex (2,3,7),true,(61989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[375, 22, 55, 14, 375],⟨areaIndex (0,5,8),false,(14501/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[376, 23, 56, 15, 422, 369],⟨areaIndex (1,5,8),false,(388749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[377, 24, 57, 16, 418, 400, 41],⟨areaIndex (2,8,9),true,(25817/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[60, 388, 24, 416, 378, 2],⟨areaIndex (0,5,7),false,(621457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[61, 389, 25, 417, 425, 372, 2],⟨areaIndex (1,5,7),false,(135681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[62, 390, 26, 418, 20, 329, 401],⟨areaIndex (2,4,7),false,(35771/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[63, 391, 27, 419, 54, 28],⟨areaIndex (3,5,7),true,(163797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[64, 392, 28, 420, 39, 14],⟨areaIndex (3,7,9),true,(307/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[4, 58, 29, 63, 429, 3],⟨areaIndex (1,5,8),false,(192023/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(192023/500000)⟩, ⟨areaIndex (3,7,9),true,(307/3125)⟩, ⟨areaIndex (3,5,7),true,(163797/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(35771/100000)⟩, ⟨areaIndex (1,5,7),false,(135681/200000)⟩, ⟨areaIndex (0,5,7),false,(621457/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(25817/125000)⟩, ⟨areaIndex (1,5,8),false,(388749/1000000)⟩, ⟨areaIndex (0,5,8),false,(14501/40000)⟩,
   ⟨areaIndex (2,3,7),true,(61989/500000)⟩, ⟨areaIndex (1,8,9),true,(280983/1000000)⟩, ⟨areaIndex (1,2,8),true,(57093/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 59, 30, 64, 58, 400, 39],⟨areaIndex (3,4,8),true,(221467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[382, 388, 29, 65, 23, 62, 390],⟨areaIndex (4,7,8),true,(132793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[380, 1, 412, 22, 434, 387],⟨areaIndex (0,3,8),false,(250269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[381, 2, 413, 23, 434, 61],⟨areaIndex (0,4,8),true,(105071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[382, 3, 414, 24, 434, 61, 424],⟨areaIndex (0,5,8),true,(78819/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[382, 7, 23, 18, 421, 412, 53],⟨areaIndex (2,7,9),true,(31709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[382, 39, 16, 416, 386, 339, 413],⟨areaIndex (2,3,8),false,(630901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 401, 67, 16, 413, 407, 397],⟨areaIndex (4,5,7),true,(120417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[381, 397, 9, 47, 25, 413, 14],⟨areaIndex (2,7,8),true,(15957/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[382, 398, 10, 48, 40, 399, 396],⟨areaIndex (5,7,8),true,(52379/500000)⟩⟩,
   .regular ⟨.polynomial 39,[404, 8],⟨areaIndex (0,3,4),true,(732643/1000000)⟩⟩, .regular ⟨.polynomial 40,[405, 1],⟨areaIndex (0,3,5),true,(22019/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(22019/31250)⟩, ⟨areaIndex (0,3,4),true,(732643/1000000)⟩, ⟨areaIndex (5,7,8),true,(52379/500000)⟩,
   ⟨areaIndex (2,7,8),true,(15957/100000)⟩, ⟨areaIndex (4,5,7),true,(120417/1000000)⟩, ⟨areaIndex (2,3,8),false,(630901/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(31709/250000)⟩, ⟨areaIndex (0,5,8),true,(78819/500000)⟩, ⟨areaIndex (0,4,8),true,(105071/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(250269/500000)⟩, ⟨areaIndex (4,7,8),true,(132793/1000000)⟩, ⟨areaIndex (3,4,8),true,(221467/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 41,[406, 10],⟨areaIndex (1,3,4),true,(732643/1000000)⟩⟩, .regular ⟨.polynomial 42,[407, 3],⟨areaIndex (2,3,5),true,(22019/31250)⟩⟩,
   .regular ⟨.polynomial 70,[46, 10, 419],⟨areaIndex (0,2,4),true,(428219/1000000)⟩⟩, .regular ⟨.polynomial 43,[26, 425, 420],⟨areaIndex (1,2,4),true,(103593/250000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 45, 410],⟨areaIndex (1,3,8),true,(91121/250000)⟩⟩, .regular ⟨.polynomial 71,[427, 46, 15],⟨areaIndex (1,4,7),true,(384333/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 44, 57],⟨areaIndex (2,3,4),true,(15147/31250)⟩⟩, .regular ⟨.polynomial 46,[28, 10, 413],⟨areaIndex (2,3,8),true,(94137/250000)⟩⟩,
   .regular ⟨.polynomial 47,[424, 26, 407],⟨areaIndex (2,5,9),true,(49067/125000)⟩⟩, .regular ⟨.polynomial 48,[60, 22, 410],⟨areaIndex (3,4,9),true,(367349/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[416, 23, 36],⟨areaIndex (3,8,9),true,(60463/200000)⟩⟩, .regular ⟨.polynomial 51,[456, 11, 453, 451, 38],⟨areaIndex (0,2,5),true,(84247/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(84247/250000)⟩, ⟨areaIndex (3,8,9),true,(60463/200000)⟩, ⟨areaIndex (3,4,9),true,(367349/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(49067/125000)⟩, ⟨areaIndex (2,3,8),true,(94137/250000)⟩, ⟨areaIndex (2,3,4),true,(15147/31250)⟩,
   ⟨areaIndex (1,4,7),true,(384333/1000000)⟩, ⟨areaIndex (1,3,8),true,(91121/250000)⟩, ⟨areaIndex (1,2,4),true,(103593/250000)⟩,
   ⟨areaIndex (0,2,4),true,(428219/1000000)⟩, ⟨areaIndex (2,3,5),true,(22019/31250)⟩, ⟨areaIndex (1,3,4),true,(732643/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 1,[8, 51, 440, 11, 400],⟨areaIndex (1,2,3),true,(81053/500000)⟩⟩, .regular ⟨.polynomial 52,[6, 4, 432, 431, 359],⟨areaIndex (2,4,9),true,(11919/50000)⟩⟩,
   .regular ⟨.polynomial 2,[458, 65, 448, 13, 411],⟨areaIndex (1,3,7),true,(113029/1000000)⟩⟩, .regular ⟨.polynomial 3,[455, 5, 16, 434, 360],⟨areaIndex (0,3,9),true,(230509/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[456, 30, 450, 14, 412],⟨areaIndex (2,3,7),true,(124131/1000000)⟩⟩, .regular ⟨.polynomial 6,[18, 423, 451, 28, 26],⟨areaIndex (3,4,7),true,(177273/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 424, 452, 61, 27],⟨areaIndex (3,5,7),true,(164499/1000000)⟩⟩, .regular ⟨.polynomial 72,[453, 8, 3, 425, 28],⟨areaIndex (3,7,9),true,(49499/500000)⟩⟩,
   .regular ⟨.polynomial 53,[463, 31, 21, 442, 410],⟨areaIndex (0,4,8),true,(1643/15625)⟩⟩, .regular ⟨.polynomial 54,[439, 11, 7, 433, 366],⟨areaIndex (4,5,9),true,(86449/500000)⟩⟩,
   .regular ⟨.polynomial 10,[445, 57, 424, 466, 444, 22, 419],⟨areaIndex (1,5,8),true,(149011/1000000)⟩⟩, .regular ⟨.polynomial 13,[425, 7, 422, 24, 1, 58, 419],⟨areaIndex (4,8,9),true,(83973/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(83973/500000)⟩, ⟨areaIndex (1,5,8),true,(149011/1000000)⟩, ⟨areaIndex (4,5,9),true,(86449/500000)⟩,
   ⟨areaIndex (0,4,8),true,(1643/15625)⟩, ⟨areaIndex (3,7,9),true,(49499/500000)⟩, ⟨areaIndex (3,5,7),true,(164499/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(177273/1000000)⟩, ⟨areaIndex (2,3,7),true,(124131/1000000)⟩, ⟨areaIndex (0,3,9),true,(230509/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(113029/1000000)⟩, ⟨areaIndex (2,4,9),true,(11919/50000)⟩, ⟨areaIndex (1,2,3),true,(81053/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 55,[464, 446, 16, 467, 59, 20, 414],⟨areaIndex (0,2,8),true,(117/500)⟩⟩, .regular ⟨.polynomial 64,[6, 447, 27, 24, 431, 448, 49],⟨areaIndex (3,5,8),true,(182133/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[460, 443, 432, 23, 61, 64, 371],⟨areaIndex (0,7,8),true,(153487/1000000)⟩⟩, .regular ⟨.polynomial 66,[12, 444, 433, 23, 22, 65, 372],⟨areaIndex (1,7,8),true,(40339/250000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 19, 17, 16, 12, 444, 374],⟨areaIndex (0,8,9),true,(281747/1000000)⟩⟩, .regular ⟨.polynomial 73,[16, 430, 448, 23, 457, 11, 44],⟨areaIndex (1,3,9),true,(37631/200000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 431, 21, 12, 449, 34, 378],⟨areaIndex (2,4,7),true,(4647/25000)⟩⟩, .regular ⟨.polynomial 58,[471, 432, 32, 37, 28, 11, 376],⟨areaIndex (0,7,9),true,(222113/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[7, 11, 449],⟨areaIndex (0,2,4),true,(54019/125000)⟩⟩, .regular ⟨.polynomial 25,[467, 6, 439],⟨areaIndex (0,3,8),true,(339487/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 7, 44],⟨areaIndex (0,4,7),true,(48929/125000)⟩⟩, .regular ⟨.polynomial 27,[42, 8, 37],⟨areaIndex (0,5,7),true,(415883/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(415883/1000000)⟩, ⟨areaIndex (0,4,7),true,(48929/125000)⟩, ⟨areaIndex (0,3,8),true,(339487/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(54019/125000)⟩, ⟨areaIndex (0,7,9),true,(222113/1000000)⟩, ⟨areaIndex (2,4,7),true,(4647/25000)⟩,
   ⟨areaIndex (1,3,9),true,(37631/200000)⟩, ⟨areaIndex (0,8,9),true,(281747/1000000)⟩, ⟨areaIndex (1,7,8),true,(40339/250000)⟩,
   ⟨areaIndex (0,7,8),true,(153487/1000000)⟩, ⟨areaIndex (3,5,8),true,(182133/1000000)⟩, ⟨areaIndex (0,2,8),true,(117/500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 29,[21, 8, 442],⟨areaIndex (1,3,8),true,(73477/200000)⟩⟩, .regular ⟨.polynomial 69,[459, 59, 13],⟨areaIndex (1,4,9),true,(541929/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 10, 40],⟨areaIndex (1,5,7),true,(3321/8000)⟩⟩, .regular ⟨.polynomial 31,[22, 42, 445],⟨areaIndex (2,3,8),true,(376701/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[446, 20, 66],⟨areaIndex (3,8,9),true,(303073/1000000)⟩⟩, .regular ⟨.polynomial 34,[42],⟨areaIndex (0,1,3),false,(267357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[440, 459, 21, 17, 10, 48, 443],⟨areaIndex (7,8,9),true,(111399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[440, 25, 8, 477, 487, 42],⟨areaIndex (1,3,7),true,(113239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[441, 26, 9, 478, 487, 434],⟨areaIndex (1,4,7),false,(286367/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[442, 56, 24, 11, 490, 32, 41],⟨areaIndex (1,2,8),true,(231809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[443, 57, 25, 12, 487, 16, 8],⟨areaIndex (1,8,9),true,(286731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[443, 28, 11, 481, 487, 45],⟨areaIndex (2,3,7),true,(15543/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(15543/125000)⟩, ⟨areaIndex (1,8,9),true,(286731/1000000)⟩, ⟨areaIndex (1,2,8),true,(231809/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(286367/500000)⟩, ⟨areaIndex (1,3,7),true,(113239/1000000)⟩, ⟨areaIndex (7,8,9),true,(111399/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(267357/1000000)⟩, ⟨areaIndex (3,8,9),true,(303073/1000000)⟩, ⟨areaIndex (2,3,8),true,(376701/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(3321/8000)⟩, ⟨areaIndex (1,4,9),true,(541929/1000000)⟩, ⟨areaIndex (1,3,8),true,(73477/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[444, 22, 55, 14, 444],⟨areaIndex (0,5,8),false,(358517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[445, 23, 56, 15, 486, 468, 40],⟨areaIndex (2,8,9),true,(208537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[59, 456, 23, 484, 446, 1],⟨areaIndex (0,5,7),false,(619691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[60, 457, 24, 485, 493, 440, 63],⟨areaIndex (1,5,7),false,(6763/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[61, 458, 25, 486, 19, 397, 469],⟨areaIndex (2,4,7),false,(22219/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[62, 459, 26, 487, 53, 27],⟨areaIndex (3,5,7),true,(41189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[63, 460, 27, 488, 38, 13],⟨areaIndex (3,7,9),true,(99139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[4, 57, 28, 62, 497, 3],⟨areaIndex (1,5,8),false,(378743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[5, 58, 29, 63, 57, 468, 38],⟨areaIndex (3,4,8),true,(27821/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[450, 456, 28, 64, 22, 61, 458],⟨areaIndex (4,7,8),true,(13331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[448, 1, 480, 21, 502, 455],⟨areaIndex (0,3,8),false,(499299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[449, 2, 481, 22, 502, 60],⟨areaIndex (0,4,8),true,(105289/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(105289/1000000)⟩, ⟨areaIndex (0,3,8),false,(499299/1000000)⟩, ⟨areaIndex (4,7,8),true,(13331/100000)⟩,
   ⟨areaIndex (3,4,8),true,(27821/125000)⟩, ⟨areaIndex (1,5,8),false,(378743/1000000)⟩, ⟨areaIndex (3,7,9),true,(99139/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(41189/250000)⟩, ⟨areaIndex (2,4,7),false,(22219/62500)⟩, ⟨areaIndex (1,5,7),false,(6763/10000)⟩,
   ⟨areaIndex (0,5,7),false,(619691/1000000)⟩, ⟨areaIndex (2,8,9),true,(208537/1000000)⟩, ⟨areaIndex (0,5,8),false,(358517/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[450, 3, 482, 23, 502, 60, 492],⟨areaIndex (0,5,8),true,(157669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[450, 7, 22, 17, 489, 480, 52],⟨areaIndex (2,7,9),true,(25451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[450, 38, 15, 484, 454, 407, 481],⟨areaIndex (2,3,8),false,(157713/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 469, 66, 15, 481, 475, 465],⟨areaIndex (4,5,7),true,(6021/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[449, 465, 9, 46, 24, 481, 14],⟨areaIndex (2,7,8),true,(160529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[450, 466, 10, 47, 39, 467, 464],⟨areaIndex (5,7,8),true,(6559/62500)⟩⟩,
   .regular ⟨.polynomial 39,[472, 8],⟨areaIndex (0,3,4),true,(18329/25000)⟩⟩, .regular ⟨.polynomial 40,[473, 1],⟨areaIndex (0,3,5),true,(352397/500000)⟩⟩,
   .regular ⟨.polynomial 41,[474, 10],⟨areaIndex (1,3,4),true,(18329/25000)⟩⟩, .regular ⟨.polynomial 42,[475, 3],⟨areaIndex (2,3,5),true,(352397/500000)⟩⟩,
   .regular ⟨.polynomial 70,[45, 10, 487],⟨areaIndex (0,2,4),true,(432289/1000000)⟩⟩, .regular ⟨.polynomial 43,[25, 493, 488],⟨areaIndex (1,2,4),true,(417809/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(417809/1000000)⟩, ⟨areaIndex (0,2,4),true,(432289/1000000)⟩, ⟨areaIndex (2,3,5),true,(352397/500000)⟩,
   ⟨areaIndex (1,3,4),true,(18329/25000)⟩, ⟨areaIndex (0,3,5),true,(352397/500000)⟩, ⟨areaIndex (0,3,4),true,(18329/25000)⟩,
   ⟨areaIndex (5,7,8),true,(6559/62500)⟩, ⟨areaIndex (2,7,8),true,(160529/1000000)⟩, ⟨areaIndex (4,5,7),true,(6021/50000)⟩,
   ⟨areaIndex (2,3,8),false,(157713/250000)⟩, ⟨areaIndex (2,7,9),true,(25451/200000)⟩, ⟨areaIndex (0,5,8),true,(157669/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 44,[28, 44, 478],⟨areaIndex (1,3,8),true,(73519/200000)⟩⟩, .regular ⟨.polynomial 71,[495, 45, 15],⟨areaIndex (1,4,7),true,(193833/500000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 43, 56],⟨areaIndex (2,3,4),true,(487497/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 10, 481],⟨areaIndex (2,3,8),true,(377873/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[492, 26, 475],⟨areaIndex (2,5,9),true,(394537/1000000)⟩⟩, .regular ⟨.polynomial 48,[59, 22, 478],⟨areaIndex (3,4,9),true,(92353/250000)⟩⟩,
   .regular ⟨.polynomial 50,[484, 23, 35],⟨areaIndex (3,8,9),true,(151769/500000)⟩⟩, .regular ⟨.polynomial 51,[524, 11, 521, 519, 37],⟨areaIndex (0,2,5),true,(169009/500000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 50, 508, 11, 468],⟨areaIndex (1,2,3),true,(16493/100000)⟩⟩, .regular ⟨.polynomial 52,[6, 4, 500, 499, 427],⟨areaIndex (2,4,9),true,(30083/125000)⟩⟩,
   .regular ⟨.polynomial 2,[526, 64, 516, 13, 479],⟨areaIndex (1,3,7),true,(7081/62500)⟩⟩, .regular ⟨.polynomial 3,[523, 5, 16, 502, 428],⟨areaIndex (0,3,9),true,(231339/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(231339/1000000)⟩, ⟨areaIndex (1,3,7),true,(7081/62500)⟩, ⟨areaIndex (2,4,9),true,(30083/125000)⟩,
   ⟨areaIndex (1,2,3),true,(16493/100000)⟩, ⟨areaIndex (0,2,5),true,(169009/500000)⟩, ⟨areaIndex (3,8,9),true,(151769/500000)⟩,
   ⟨areaIndex (3,4,9),true,(92353/250000)⟩, ⟨areaIndex (2,5,9),true,(394537/1000000)⟩, ⟨areaIndex (2,3,8),true,(377873/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(487497/1000000)⟩, ⟨areaIndex (1,4,7),true,(193833/500000)⟩, ⟨areaIndex (1,3,8),true,(73519/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 4,[524, 30, 518, 14, 480],⟨areaIndex (2,3,7),true,(62221/500000)⟩⟩, .regular ⟨.polynomial 6,[18, 491, 519, 28, 26],⟨areaIndex (3,4,7),true,(89007/500000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 492, 520, 60, 27],⟨areaIndex (3,5,7),true,(413/2500)⟩⟩, .regular ⟨.polynomial 72,[521, 8, 3, 493, 28],⟨areaIndex (3,7,9),true,(49813/500000)⟩⟩,
   .regular ⟨.polynomial 53,[531, 31, 21, 510, 478],⟨areaIndex (0,4,8),true,(1646/15625)⟩⟩, .regular ⟨.polynomial 54,[507, 11, 7, 501, 434],⟨areaIndex (4,5,9),true,(173991/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[513, 56, 492, 534, 512, 22, 487],⟨areaIndex (1,5,8),true,(149453/1000000)⟩⟩, .regular ⟨.polynomial 13,[493, 7, 490, 24, 1, 57, 487],⟨areaIndex (4,8,9),true,(84513/500000)⟩⟩,
   .regular ⟨.polynomial 55,[532, 514, 16, 535, 58, 20, 482],⟨areaIndex (0,2,8),true,(29591/125000)⟩⟩, .regular ⟨.polynomial 64,[6, 515, 27, 24, 499, 516, 48],⟨areaIndex (3,5,8),true,(183017/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[528, 511, 500, 23, 60, 63, 439],⟨areaIndex (0,7,8),true,(77639/500000)⟩⟩, .regular ⟨.polynomial 66,[12, 512, 501, 23, 22, 64, 440],⟨areaIndex (1,7,8),true,(6531/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6531/40000)⟩, ⟨areaIndex (0,7,8),true,(77639/500000)⟩, ⟨areaIndex (3,5,8),true,(183017/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(29591/125000)⟩, ⟨areaIndex (4,8,9),true,(84513/500000)⟩, ⟨areaIndex (1,5,8),true,(149453/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(173991/1000000)⟩, ⟨areaIndex (0,4,8),true,(1646/15625)⟩, ⟨areaIndex (3,7,9),true,(49813/500000)⟩,
   ⟨areaIndex (3,5,7),true,(413/2500)⟩, ⟨areaIndex (3,4,7),true,(89007/500000)⟩, ⟨areaIndex (2,3,7),true,(62221/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 18,[62, 19, 17, 16, 12, 512, 442],⟨areaIndex (0,8,9),true,(71129/250000)⟩⟩, .regular ⟨.polynomial 73,[16, 498, 516, 23, 525, 11, 44],⟨areaIndex (1,3,9),true,(191127/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 499, 21, 12, 517, 34, 446],⟨areaIndex (2,4,7),true,(46681/250000)⟩⟩, .regular ⟨.polynomial 58,[539, 500, 32, 37, 28, 11, 444],⟨areaIndex (0,7,9),true,(111783/500000)⟩⟩,
   .regular ⟨.polynomial 25,[534, 5, 506],⟨areaIndex (0,3,8),true,(170639/500000)⟩⟩, .regular ⟨.polynomial 26,[12, 6, 43],⟨areaIndex (0,4,7),true,(98483/250000)⟩⟩,
   .regular ⟨.polynomial 27,[41, 7, 36],⟨areaIndex (0,5,7),true,(417891/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 7, 509],⟨areaIndex (1,3,8),true,(369571/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[526, 57, 12],⟨areaIndex (1,4,9),true,(548757/1000000)⟩⟩, .regular ⟨.polynomial 60,[14, 9, 39],⟨areaIndex (1,5,7),true,(52209/125000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 41, 512],⟨areaIndex (2,3,8),true,(377971/1000000)⟩⟩, .regular ⟨.polynomial 74,[513, 19, 64],⟨areaIndex (3,8,9),true,(12161/40000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12161/40000)⟩, ⟨areaIndex (2,3,8),true,(377971/1000000)⟩, ⟨areaIndex (1,5,7),true,(52209/125000)⟩,
   ⟨areaIndex (1,4,9),true,(548757/1000000)⟩, ⟨areaIndex (1,3,8),true,(369571/1000000)⟩, ⟨areaIndex (0,5,7),true,(417891/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(98483/250000)⟩, ⟨areaIndex (0,3,8),true,(170639/500000)⟩, ⟨areaIndex (0,7,9),true,(111783/500000)⟩,
   ⟨areaIndex (2,4,7),true,(46681/250000)⟩, ⟨areaIndex (1,3,9),true,(191127/1000000)⟩, ⟨areaIndex (0,8,9),true,(71129/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 34,[41],⟨areaIndex (0,1,3),false,(6671/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[507, 526, 20, 16, 9, 47, 510],⟨areaIndex (7,8,9),true,(55809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[507, 24, 8, 544, 554, 41],⟨areaIndex (1,3,7),true,(11343/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[508, 25, 9, 545, 554, 501],⟨areaIndex (1,4,7),false,(28593/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[509, 55, 23, 11, 557, 31, 40],⟨areaIndex (1,2,8),true,(46853/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[510, 56, 24, 12, 554, 15, 8],⟨areaIndex (1,8,9),true,(58173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[510, 27, 11, 548, 554, 44],⟨areaIndex (2,3,7),true,(124577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[511, 21, 54, 14, 511],⟨areaIndex (0,5,8),false,(177921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[512, 22, 55, 15, 553, 535, 39],⟨areaIndex (2,8,9),true,(104961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[58, 523, 22, 551, 513, 1],⟨areaIndex (0,5,7),false,(309273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[59, 524, 23, 552, 560, 507, 62],⟨areaIndex (1,5,7),false,(674533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[60, 525, 24, 553, 51, 25],⟨areaIndex (3,5,7),true,(41341/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(41341/250000)⟩, ⟨areaIndex (1,5,7),false,(674533/1000000)⟩, ⟨areaIndex (0,5,7),false,(309273/500000)⟩,
   ⟨areaIndex (2,8,9),true,(104961/500000)⟩, ⟨areaIndex (0,5,8),false,(177921/500000)⟩, ⟨areaIndex (2,3,7),true,(124577/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(58173/200000)⟩, ⟨areaIndex (1,2,8),true,(46853/200000)⟩, ⟨areaIndex (1,4,7),false,(28593/50000)⟩,
   ⟨areaIndex (1,3,7),true,(11343/100000)⟩, ⟨areaIndex (7,8,9),true,(55809/500000)⟩, ⟨areaIndex (0,1,3),false,(6671/25000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[61, 526, 25, 554, 36, 12],⟨areaIndex (3,7,9),true,(99717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[3, 55, 26, 60, 563, 2],⟨areaIndex (1,5,8),false,(374979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 56, 27, 61, 55, 534, 36],⟨areaIndex (3,4,8),true,(223281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[516, 522, 26, 62, 21, 59, 524],⟨areaIndex (4,7,8),true,(133661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[514, 1, 546, 20, 568, 521],⟨areaIndex (0,3,8),false,(498497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[515, 2, 547, 21, 568, 58],⟨areaIndex (0,4,8),true,(105433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[516, 3, 548, 22, 568, 58, 558],⟨areaIndex (0,5,8),true,(157689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[516, 7, 21, 16, 555, 546, 50],⟨areaIndex (2,7,9),true,(63771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[516, 36, 14, 550, 520, 473, 547],⟨areaIndex (2,3,8),false,(630819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[0, 535, 64, 14, 547, 541, 531],⟨areaIndex (4,5,7),true,(120421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[515, 531, 9, 44, 23, 547, 13],⟨areaIndex (2,7,8),true,(80589/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[516, 532, 10, 45, 37, 533, 530],⟨areaIndex (5,7,8),true,(52531/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(52531/500000)⟩, ⟨areaIndex (2,7,8),true,(80589/500000)⟩, ⟨areaIndex (4,5,7),true,(120421/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(630819/1000000)⟩, ⟨areaIndex (2,7,9),true,(63771/500000)⟩, ⟨areaIndex (0,5,8),true,(157689/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(105433/1000000)⟩, ⟨areaIndex (0,3,8),false,(498497/1000000)⟩, ⟨areaIndex (4,7,8),true,(133661/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(223281/1000000)⟩, ⟨areaIndex (1,5,8),false,(374979/1000000)⟩, ⟨areaIndex (3,7,9),true,(99717/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 39,[538, 8],⟨areaIndex (0,3,4),true,(733511/1000000)⟩⟩, .regular ⟨.polynomial 40,[539, 1],⟨areaIndex (0,3,5),true,(44057/62500)⟩⟩,
   .regular ⟨.polynomial 41,[540, 10],⟨areaIndex (1,3,4),true,(733511/1000000)⟩⟩, .regular ⟨.polynomial 42,[541, 3],⟨areaIndex (2,3,5),true,(44057/62500)⟩⟩,
   .regular ⟨.polynomial 70,[43, 10, 553],⟨areaIndex (0,2,4),true,(435161/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 559, 554],⟨areaIndex (1,2,4),true,(84053/200000)⟩⟩,
   .regular ⟨.polynomial 44,[27, 42, 544],⟨areaIndex (1,3,8),true,(73941/200000)⟩⟩, .regular ⟨.polynomial 46,[24, 8, 545],⟨areaIndex (2,3,8),true,(75751/200000)⟩⟩,
   .regular ⟨.polynomial 47,[556, 23, 539],⟨areaIndex (2,5,9),true,(197961/500000)⟩⟩, .regular ⟨.polynomial 48,[55, 20, 542],⟨areaIndex (3,4,9),true,(370731/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[548, 21, 32],⟨areaIndex (3,8,9),true,(60867/200000)⟩⟩, .regular ⟨.polynomial 51,[588, 9, 585, 583, 34],⟨areaIndex (0,2,5),true,(169357/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(169357/500000)⟩, ⟨areaIndex (3,8,9),true,(60867/200000)⟩, ⟨areaIndex (3,4,9),true,(370731/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(197961/500000)⟩, ⟨areaIndex (2,3,8),true,(75751/200000)⟩, ⟨areaIndex (1,3,8),true,(73941/200000)⟩,
   ⟨areaIndex (1,2,4),true,(84053/200000)⟩, ⟨areaIndex (0,2,4),true,(435161/1000000)⟩, ⟨areaIndex (2,3,5),true,(44057/62500)⟩,
   ⟨areaIndex (1,3,4),true,(733511/1000000)⟩, ⟨areaIndex (0,3,5),true,(44057/62500)⟩, ⟨areaIndex (0,3,4),true,(733511/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 1,[6, 46, 572, 9, 532],⟨areaIndex (1,2,3),true,(166889/1000000)⟩⟩, .regular ⟨.polynomial 2,[589, 59, 579, 10, 542],⟨areaIndex (1,3,7),true,(113469/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[586, 4, 13, 565, 491],⟨areaIndex (0,3,9),true,(231873/1000000)⟩⟩, .regular ⟨.polynomial 4,[587, 27, 581, 11, 543],⟨areaIndex (2,3,7),true,(124639/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 554, 582, 25, 23],⟨areaIndex (3,4,7),true,(178499/1000000)⟩⟩, .regular ⟨.polynomial 7,[15, 555, 583, 55, 24],⟨areaIndex (3,5,7),true,(41413/250000)⟩⟩,
   .regular ⟨.polynomial 72,[584, 7, 3, 556, 25],⟨areaIndex (3,7,9),true,(20007/200000)⟩⟩, .regular ⟨.polynomial 53,[594, 28, 18, 573, 541],⟨areaIndex (0,4,8),true,(10547/100000)⟩⟩,
   .regular ⟨.polynomial 55,[592, 574, 12, 595, 51, 14, 542],⟨areaIndex (0,2,8),true,(119321/500000)⟩⟩, .regular ⟨.polynomial 64,[3, 575, 21, 18, 559, 576, 41],⟨areaIndex (3,5,8),true,(91793/500000)⟩⟩,
   .regular ⟨.polynomial 65,[588, 571, 560, 17, 53, 55, 499],⟨areaIndex (0,7,8),true,(15651/100000)⟩⟩, .regular ⟨.polynomial 66,[9, 572, 561, 17, 16, 56, 500],⟨areaIndex (1,7,8),true,(16459/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(16459/100000)⟩, ⟨areaIndex (0,7,8),true,(15651/100000)⟩, ⟨areaIndex (3,5,8),true,(91793/500000)⟩,
   ⟨areaIndex (0,2,8),true,(119321/500000)⟩, ⟨areaIndex (0,4,8),true,(10547/100000)⟩, ⟨areaIndex (3,7,9),true,(20007/200000)⟩,
   ⟨areaIndex (3,5,7),true,(41413/250000)⟩, ⟨areaIndex (3,4,7),true,(178499/1000000)⟩, ⟨areaIndex (2,3,7),true,(124639/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(231873/1000000)⟩, ⟨areaIndex (1,3,7),true,(113469/1000000)⟩, ⟨areaIndex (1,2,3),true,(166889/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 18,[55, 15, 13, 12, 9, 572, 502],⟨areaIndex (0,8,9),true,(286401/1000000)⟩⟩, .regular ⟨.polynomial 19,[21, 558, 16, 8, 576, 27, 505],⟨areaIndex (2,4,7),true,(5853/31250)⟩⟩,
   .regular ⟨.polynomial 58,[598, 559, 25, 30, 21, 7, 503],⟨areaIndex (0,7,9),true,(224563/1000000)⟩⟩, .regular ⟨.polynomial 25,[593, 4, 565],⟨areaIndex (0,3,8),true,(34251/100000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 5, 36],⟨areaIndex (0,4,7),true,(395641/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 5, 567],⟨areaIndex (1,3,8),true,(371059/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 31, 568],⟨areaIndex (2,3,8),true,(378817/1000000)⟩⟩, .regular ⟨.polynomial 74,[569, 12, 53],⟨areaIndex (3,8,9),true,(304653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[562, 581, 12, 11, 5, 36, 565],⟨areaIndex (7,8,9),true,(111769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[562, 16, 4, 599, 609, 30],⟨areaIndex (1,3,7),true,(28389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[563, 17, 5, 600, 609, 556],⟨areaIndex (1,4,7),false,(571287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[564, 44, 15, 7, 612, 22, 29],⟨areaIndex (1,2,8),true,(236003/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(236003/1000000)⟩, ⟨areaIndex (1,4,7),false,(571287/1000000)⟩, ⟨areaIndex (1,3,7),true,(28389/250000)⟩,
   ⟨areaIndex (7,8,9),true,(111769/1000000)⟩, ⟨areaIndex (3,8,9),true,(304653/1000000)⟩, ⟨areaIndex (2,3,8),true,(378817/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(371059/1000000)⟩, ⟨areaIndex (0,4,7),true,(395641/1000000)⟩, ⟨areaIndex (0,3,8),true,(34251/100000)⟩,
   ⟨areaIndex (0,7,9),true,(224563/1000000)⟩, ⟨areaIndex (2,4,7),true,(5853/31250)⟩, ⟨areaIndex (0,8,9),true,(286401/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[564, 14, 41, 8, 564],⟨areaIndex (0,5,8),false,(354041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[565, 15, 42, 9, 606, 588, 28],⟨areaIndex (2,8,9),true,(210883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[45, 576, 15, 604, 566, 1],⟨areaIndex (0,5,7),false,(61779/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[46, 577, 16, 605, 613, 560, 49],⟨areaIndex (1,5,7),false,(673323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,5, false⟩,[47, 578, 17, 606, 38, 18],⟨areaIndex (3,5,7),true,(82879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[48, 579, 18, 607, 26, 9],⟨areaIndex (3,7,9),true,(50047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[3, 42, 19, 47, 616, 2],⟨areaIndex (1,5,8),false,(372423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[4, 43, 20, 48, 42, 587, 26],⟨areaIndex (3,4,8),true,(223749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[569, 575, 19, 49, 15, 46, 577],⟨areaIndex (4,7,8),true,(133901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[567, 1, 599, 15, 621, 574],⟨areaIndex (0,3,8),false,(497971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[568, 2, 600, 16, 621, 45],⟨areaIndex (0,4,8),true,(105529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[569, 3, 601, 17, 621, 45, 611],⟨areaIndex (0,5,8),true,(157701/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(157701/1000000)⟩, ⟨areaIndex (0,4,8),true,(105529/1000000)⟩, ⟨areaIndex (0,3,8),false,(497971/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(133901/1000000)⟩, ⟨areaIndex (3,4,8),true,(223749/1000000)⟩, ⟨areaIndex (1,5,8),false,(372423/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(50047/500000)⟩, ⟨areaIndex (3,5,7),true,(82879/500000)⟩, ⟨areaIndex (1,5,7),false,(673323/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(61779/100000)⟩, ⟨areaIndex (2,8,9),true,(210883/1000000)⟩, ⟨areaIndex (0,5,8),false,(354041/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[565, 581, 6, 31, 17, 597, 10],⟨areaIndex (2,7,8),true,(161621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[566, 582, 7, 32, 27, 583, 580],⟨areaIndex (5,7,8),true,(105139/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[588, 5],⟨areaIndex (0,3,4),true,(733751/1000000)⟩⟩, .regular ⟨.polynomial 40,[589, 1],⟨areaIndex (0,3,5),true,(704989/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[590, 7],⟨areaIndex (1,3,4),true,(733751/1000000)⟩⟩, .regular ⟨.polynomial 42,[591, 3],⟨areaIndex (2,3,5),true,(704989/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[33, 7, 603],⟨areaIndex (0,2,4),true,(437171/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 609, 604],⟨areaIndex (1,2,4),true,(422003/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 32, 594],⟨areaIndex (1,3,8),true,(185573/500000)⟩⟩, .regular ⟨.polynomial 47,[605, 19, 588],⟨areaIndex (2,5,9),true,(396883/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[41, 16, 591],⟨areaIndex (3,4,9),true,(371593/1000000)⟩⟩, .regular ⟨.polynomial 50,[597, 17, 26],⟨areaIndex (3,8,9),true,(304863/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(304863/1000000)⟩, ⟨areaIndex (3,4,9),true,(371593/1000000)⟩, ⟨areaIndex (2,5,9),true,(396883/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(185573/500000)⟩, ⟨areaIndex (1,2,4),true,(422003/1000000)⟩, ⟨areaIndex (0,2,4),true,(437171/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(704989/1000000)⟩, ⟨areaIndex (1,3,4),true,(733751/1000000)⟩, ⟨areaIndex (0,3,5),true,(704989/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(733751/1000000)⟩, ⟨areaIndex (5,7,8),true,(105139/1000000)⟩, ⟨areaIndex (2,7,8),true,(161621/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 2,[636, 43, 626, 7, 589],⟨areaIndex (1,3,7),true,(113583/1000000)⟩⟩, .regular ⟨.polynomial 3,[633, 2, 10, 612, 538],⟨areaIndex (0,3,9),true,(232223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[634, 21, 628, 8, 590],⟨areaIndex (2,3,7),true,(62383/500000)⟩⟩, .regular ⟨.polynomial 6,[12, 601, 629, 19, 17],⟨areaIndex (3,4,7),true,(8941/50000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 602, 630, 42, 18],⟨areaIndex (3,5,7),true,(41487/250000)⟩⟩, .regular ⟨.polynomial 72,[631, 5, 3, 603, 19],⟨areaIndex (3,7,9),true,(20061/200000)⟩⟩,
   .regular ⟨.polynomial 53,[641, 22, 15, 620, 588],⟨areaIndex (0,4,8),true,(52777/500000)⟩⟩, .regular ⟨.polynomial 64,[2, 621, 17, 14, 605, 622, 32],⟨areaIndex (3,5,8),true,(183961/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[634, 617, 606, 13, 40, 42, 545],⟨areaIndex (0,7,8),true,(1967/12500)⟩⟩, .regular ⟨.polynomial 66,[8, 618, 607, 13, 12, 43, 546],⟨areaIndex (1,7,8),true,(165497/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[636, 1, 608],⟨areaIndex (0,3,8),true,(1073/3125)⟩⟩, .regular ⟨.polynomial 26,[4, 2, 26],⟨areaIndex (0,4,7),true,(79363/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(79363/200000)⟩, ⟨areaIndex (0,3,8),true,(1073/3125)⟩, ⟨areaIndex (1,7,8),true,(165497/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1967/12500)⟩, ⟨areaIndex (3,5,8),true,(183961/1000000)⟩, ⟨areaIndex (0,4,8),true,(52777/500000)⟩,
   ⟨areaIndex (3,7,9),true,(20061/200000)⟩, ⟨areaIndex (3,5,7),true,(41487/250000)⟩, ⟨areaIndex (3,4,7),true,(8941/50000)⟩,
   ⟨areaIndex (2,3,7),true,(62383/500000)⟩, ⟨areaIndex (0,3,9),true,(232223/1000000)⟩, ⟨areaIndex (1,3,7),true,(113583/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 27,[24, 3, 22],⟨areaIndex (0,5,7),true,(2101/5000)⟩⟩, .regular ⟨.polynomial 75,[627, 3, 28],⟨areaIndex (1,4,7),true,(196199/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 25, 612],⟨areaIndex (2,3,8),true,(379387/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 9, 608],⟨areaIndex (3,4,9),true,(2977/8000)⟩⟩,
   .regular ⟨.polynomial 74,[614, 10, 43],⟨areaIndex (3,8,9),true,(152537/500000)⟩⟩, .regular ⟨.polynomial 34,[26],⟨areaIndex (0,1,3),false,(266249/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[25],⟨areaIndex (0,1,4),false,(266249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,5, false⟩,[607, 11, 31, 8, 607],⟨areaIndex (0,5,8),false,(22051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[34, 618, 11, 646, 608, 0],⟨areaIndex (0,5,7),false,(154321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[35, 619, 12, 647, 655, 602, 38],⟨areaIndex (1,5,7),false,(672511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,9, true⟩,[36, 620, 13, 648, 20, 5],⟨areaIndex (3,7,9),true,(12543/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[2, 33, 14, 35, 657, 1],⟨areaIndex (1,5,8),false,(370687/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(370687/1000000)⟩, ⟨areaIndex (3,7,9),true,(12543/125000)⟩, ⟨areaIndex (1,5,7),false,(672511/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(154321/250000)⟩, ⟨areaIndex (0,5,8),false,(22051/62500)⟩, ⟨areaIndex (0,1,4),false,(266249/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(266249/1000000)⟩, ⟨areaIndex (3,8,9),true,(152537/500000)⟩, ⟨areaIndex (3,4,9),true,(2977/8000)⟩,
   ⟨areaIndex (2,3,8),true,(379387/1000000)⟩, ⟨areaIndex (1,4,7),true,(196199/500000)⟩, ⟨areaIndex (0,5,7),true,(2101/5000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[601, 617, 1, 20, 30, 634, 26],⟨areaIndex (2,5,7),true,(366459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[602, 618, 2, 21, 17, 619, 616],⟨areaIndex (5,7,8),true,(105189/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(105189/1000000)⟩, ⟨areaIndex (2,5,7),true,(366459/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(266249/1000000)⟩, ⟨areaIndex (0,1,4),false,(266249/1000000)⟩, ⟨areaIndex (0,3,4),true,(733751/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(704989/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(1073/3125)⟩, ⟨areaIndex (0,4,7),true,(79363/200000)⟩, ⟨areaIndex (0,5,7),true,(2101/5000)⟩,
   ⟨areaIndex (0,5,8),false,(22051/62500)⟩, ⟨areaIndex (0,7,8),true,(1967/12500)⟩, ⟨areaIndex (1,2,4),true,(422003/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(733751/1000000)⟩, ⟨areaIndex (1,4,7),true,(196199/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),false,(370687/1000000)⟩, ⟨areaIndex (2,3,5),true,(704989/1000000)⟩, ⟨areaIndex (2,3,8),true,(379387/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(366459/1000000)⟩, ⟨areaIndex (3,4,7),true,(8941/50000)⟩,
   ⟨areaIndex (3,4,9),true,(2977/8000)⟩, ⟨areaIndex (3,5,8),true,(183961/1000000)⟩, ⟨areaIndex (3,8,9),true,(152537/500000)⟩,
   ⟨areaIndex (5,7,8),true,(105189/1000000)⟩]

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
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmpStage0
