module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmmStage0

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (0,3,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(617246859879/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,5),false,(159972247017/250000000000)⟩, ⟨areaIndex (2,3,5),false,(953804947/1000000000)⟩, ⟨areaIndex (1,4,9),false,(89005106213/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(17590848043/20000000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),false,(321849208517/500000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(83833183913/100000000000)⟩, ⟨areaIndex (0,1,3),false,(516613753951/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(40072203/125000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13457899787/100000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(9358013/25000000)⟩, ⟨areaIndex (0,5,8),true,(28447436899/250000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(24675390629/62500000000)⟩, ⟨areaIndex (0,2,3),true,(133471540771/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10994893787/100000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (617246859879/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (159972247017/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953804947/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (17590848043/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (516613753951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (9358013/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (28447436899/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 1 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 3 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 0 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 4 0 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 8 2 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 9 0 3 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 0 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 3 4 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,7,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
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

def relation38 : Relation := .fan (1,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,5,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (5,7,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 4 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 0 1 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 9 1 3 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 8 9 0 2 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,5,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (3,5,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (5,7,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms58 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation59 : Relation := .fan (0,4,9) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (1,4,9) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,4,8,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,5,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (0,4,7) 8

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 4 0 3 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,3,4,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,3,4,5)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (1,4,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (2,4,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   clause57_holds S hs,
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 47, 26],⟨areaIndex (0,4,7),false,(163083/250000)⟩⟩, .regular ⟨.polynomial 1,[13, 48, 26],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 38, 56, 42, 16],⟨areaIndex (1,2,5),true,(70837/500000)⟩⟩, .regular ⟨.polynomial 3,[42, 38, 41, 40, 8],⟨areaIndex (1,2,3),true,(101667/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 33, 42, 34, 13],⟨areaIndex (2,5,9),true,(22397/200000)⟩⟩, .regular ⟨.polynomial 5,[61, 31, 52, 42, 18],⟨areaIndex (1,3,7),true,(93757/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 29, 54, 35, 10],⟨areaIndex (0,3,9),true,(130949/500000)⟩⟩, .regular ⟨.polynomial 7,[56, 31, 53, 34, 19],⟨areaIndex (3,4,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 30, 55, 0, 19],⟨areaIndex (3,4,7),true,(115121/1000000)⟩⟩, .regular ⟨.polynomial 9,[57, 31, 56, 33, 20],⟨areaIndex (3,5,7),true,(113703/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[57, 33, 3, 0, 22],⟨areaIndex (3,7,9),true,(21433/200000)⟩⟩, .regular ⟨.polynomial 11,[35, 0, 34, 33, 11],⟨areaIndex (3,5,7),true,(12071/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(12071/100000)⟩, ⟨areaIndex (3,7,9),true,(21433/200000)⟩, ⟨areaIndex (3,5,7),true,(113703/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(115121/1000000)⟩, ⟨areaIndex (3,4,8),true,(25703/250000)⟩, ⟨areaIndex (0,3,9),true,(130949/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93757/1000000)⟩, ⟨areaIndex (2,5,9),true,(22397/200000)⟩, ⟨areaIndex (1,2,3),true,(101667/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(70837/500000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,4,7),false,(163083/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 30, 55, 0, 10],⟨areaIndex (3,5,8),true,(112769/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 29, 8, 0, 14],⟨areaIndex (2,5,8),true,(94791/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 37, 46, 43, 20],⟨areaIndex (2,5,9),true,(134039/1000000)⟩⟩, .regular ⟨.polynomial 15,[54, 61, 43, 71, 48, 67, 28],⟨areaIndex (1,2,8),true,(69617/500000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 67, 1, 65, 45, 61, 20],⟨areaIndex (0,4,9),true,(196931/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 61, 35, 66, 39, 62, 16],⟨areaIndex (3,5,8),true,(2022/15625)⟩⟩,
   .regular ⟨.polynomial 18,[66, 51, 0, 73, 64, 52, 26],⟨areaIndex (0,5,8),true,(16531/125000)⟩⟩, .regular ⟨.polynomial 19,[37, 68, 60, 46, 0, 10, 17],⟨areaIndex (3,4,8),true,(63687/500000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 48, 5, 0, 49, 40, 24],⟨areaIndex (4,8,9),true,(18927/200000)⟩⟩, .regular ⟨.polynomial 21,[68, 0, 43, 4, 67, 40, 23],⟨areaIndex (0,7,8),true,(102849/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 40, 66, 10, 68, 43, 20],⟨areaIndex (3,4,8),true,(73267/500000)⟩⟩, .regular ⟨.polynomial 23,[72, 41, 50, 1, 68, 45, 35],⟨areaIndex (4,7,8),true,(47013/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(47013/500000)⟩, ⟨areaIndex (3,4,8),true,(73267/500000)⟩, ⟨areaIndex (0,7,8),true,(102849/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(18927/200000)⟩, ⟨areaIndex (3,4,8),true,(63687/500000)⟩, ⟨areaIndex (0,5,8),true,(16531/125000)⟩,
   ⟨areaIndex (3,5,8),true,(2022/15625)⟩, ⟨areaIndex (0,4,9),true,(196931/500000)⟩, ⟨areaIndex (1,2,8),true,(69617/500000)⟩,
   ⟨areaIndex (2,5,9),true,(134039/1000000)⟩, ⟨areaIndex (2,5,8),true,(94791/1000000)⟩, ⟨areaIndex (3,5,8),true,(112769/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[37, 68, 1],⟨areaIndex (0,3,8),false,(299399/500000)⟩⟩, .regular ⟨.polynomial 25,[37, 72, 13],⟨areaIndex (0,5,7),false,(666427/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[73, 4, 48],⟨areaIndex (0,3,8),true,(288849/1000000)⟩⟩, .regular ⟨.polynomial 27,[71, 5, 3],⟨areaIndex (0,4,7),true,(2319/8000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 6, 46],⟨areaIndex (0,5,7),true,(328097/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 62, 57],⟨areaIndex (1,2,4),true,(162617/500000)⟩⟩,
   .regular ⟨.polynomial 30,[24, 61, 52],⟨areaIndex (1,3,8),true,(279757/1000000)⟩⟩, .regular ⟨.polynomial 31,[53, 20, 46],⟨areaIndex (3,8,9),true,(58633/200000)⟩⟩,
   .regular ⟨.polynomial 32,[52, 11, 48],⟨areaIndex (4,5,9),true,(56127/200000)⟩⟩, .regular ⟨.polynomial 33,[82],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(299751/500000)⟩⟩, .regular ⟨.polynomial 35,[62],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(299751/500000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (4,5,9),true,(56127/200000)⟩, ⟨areaIndex (3,8,9),true,(58633/200000)⟩, ⟨areaIndex (1,3,8),true,(279757/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(162617/500000)⟩, ⟨areaIndex (0,5,7),true,(328097/1000000)⟩, ⟨areaIndex (0,4,7),true,(2319/8000)⟩,
   ⟨areaIndex (0,3,8),true,(288849/1000000)⟩, ⟨areaIndex (0,5,7),false,(666427/1000000)⟩, ⟨areaIndex (0,3,8),false,(299399/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[59],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 36 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [30, 3] ⟨areaIndex (1,3,9),true,(183559/1000000)⟩,
   .regular ⟨.polynomial 37,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[52, 30, 11, 86, 95, 76],⟨areaIndex (1,3,7),true,(48873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[53, 17, 84, 13, 97, 36, 10],⟨areaIndex (1,2,8),true,(86989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[53, 29, 12, 88, 91, 70, 26],⟨areaIndex (2,7,9),true,(12167/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[54, 30, 13, 89, 35, 65],⟨areaIndex (3,7,9),true,(437/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[55, 25, 24, 16, 93, 72, 28],⟨areaIndex (2,8,9),true,(26617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,5,9, true⟩,[56, 26, 25, 17, 86, 8],⟨areaIndex (5,8,9),false,(358039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[20, 67, 23, 92, 94, 22],⟨areaIndex (3,4,7),true,(8159/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[21, 68, 24, 93, 88, 10, 1],⟨areaIndex (5,7,9),false,(540107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[21, 65, 25, 28, 96, 74, 1],⟨areaIndex (3,4,8),true,(576/3125)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(576/3125)⟩, ⟨areaIndex (5,7,9),false,(540107/1000000)⟩, ⟨areaIndex (3,4,7),true,(8159/62500)⟩,
   ⟨areaIndex (5,8,9),false,(358039/1000000)⟩, ⟨areaIndex (2,8,9),true,(26617/250000)⟩, ⟨areaIndex (3,7,9),true,(437/4000)⟩,
   ⟨areaIndex (2,7,9),true,(12167/125000)⟩, ⟨areaIndex (1,2,8),true,(86989/500000)⟩, ⟨areaIndex (1,3,7),true,(48873/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(183559/1000000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[56, 0, 81, 17, 104, 61],⟨areaIndex (0,3,8),false,(542329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[57, 1, 82, 18, 103, 97, 94],⟨areaIndex (0,5,8),true,(156547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[58, 2, 83, 19, 58],⟨areaIndex (1,3,8),false,(602223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,4, false⟩,[0, 73, 82, 11, 88, 3],⟨areaIndex (3,4,7),true,(137089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[55, 72, 38, 80, 10, 71, 69],⟨areaIndex (7,8,9),true,(60331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[17, 69, 21, 35, 17],⟨areaIndex (3,8,9),false,(564729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[0, 1, 11, 76, 36, 77],⟨areaIndex (3,5,7),true,(139323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[1, 2, 12, 77, 82, 75, 22],⟨areaIndex (4,5,7),true,(123899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 3, 72, 74, 1, 79],⟨areaIndex (3,5,8),true,(2242/15625)⟩⟩, .regular ⟨.polynomial 38,[16, 90, 85],⟨areaIndex (1,2,4),true,(179989/500000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 89, 80],⟨areaIndex (1,3,8),true,(141873/500000)⟩⟩, .regular ⟨.polynomial 40,[23, 4, 16],⟨areaIndex (5,7,9),false,(134641/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(134641/250000)⟩, ⟨areaIndex (1,3,8),true,(141873/500000)⟩, ⟨areaIndex (1,2,4),true,(179989/500000)⟩,
   ⟨areaIndex (3,5,8),true,(2242/15625)⟩, ⟨areaIndex (4,5,7),true,(123899/1000000)⟩, ⟨areaIndex (3,5,7),true,(139323/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(564729/1000000)⟩, ⟨areaIndex (7,8,9),true,(60331/500000)⟩, ⟨areaIndex (3,4,7),true,(137089/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(602223/1000000)⟩, ⟨areaIndex (0,5,8),true,(156547/1000000)⟩, ⟨areaIndex (0,3,8),false,(542329/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[24, 3, 76],⟨areaIndex (3,8,9),false,(550649/1000000)⟩⟩, .regular ⟨.polynomial 42,[83, 18, 8],⟨areaIndex (3,8,9),true,(10091/31250)⟩⟩,
   .regular ⟨.polynomial 43,[80, 78, 9],⟨areaIndex (5,7,9),true,(153331/500000)⟩⟩, .regular ⟨.polynomial 44,[120, 111, 117, 115, 29],⟨areaIndex (0,2,5),true,(292051/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 26, 102, 101, 69],⟨areaIndex (1,2,3),true,(73377/500000)⟩⟩, .regular ⟨.polynomial 5,[121, 13, 112, 102, 78],⟨areaIndex (1,3,7),true,(101707/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[118, 11, 113, 96, 78],⟨areaIndex (2,3,7),true,(28897/250000)⟩⟩, .regular ⟨.polynomial 6,[119, 90, 115, 96, 28],⟨areaIndex (0,3,9),true,(137707/500000)⟩⟩,
   .regular ⟨.polynomial 8,[117, 90, 115, 20, 19],⟨areaIndex (3,4,7),true,(18827/125000)⟩⟩, .regular ⟨.polynomial 9,[117, 91, 116, 12, 20],⟨areaIndex (3,5,7),true,(71807/500000)⟩⟩,
   .regular ⟨.polynomial 10,[117, 93, 2, 0, 82],⟨areaIndex (3,7,9),true,(118271/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 0, 94, 93, 10],⟨areaIndex (3,5,7),true,(148029/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(148029/1000000)⟩, ⟨areaIndex (3,7,9),true,(118271/1000000)⟩, ⟨areaIndex (3,5,7),true,(71807/500000)⟩,
   ⟨areaIndex (3,4,7),true,(18827/125000)⟩, ⟨areaIndex (0,3,9),true,(137707/500000)⟩, ⟨areaIndex (2,3,7),true,(28897/250000)⟩,
   ⟨areaIndex (1,3,7),true,(101707/1000000)⟩, ⟨areaIndex (1,2,3),true,(73377/500000)⟩, ⟨areaIndex (0,2,5),true,(292051/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(153331/500000)⟩, ⟨areaIndex (3,8,9),true,(10091/31250)⟩, ⟨areaIndex (3,8,9),false,(550649/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[102, 88, 57, 15, 36],⟨areaIndex (2,5,8),true,(106429/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 89, 96, 91, 13],⟨areaIndex (3,5,8),true,(72701/500000)⟩⟩,
   .regular ⟨.polynomial 16,[97, 125, 59, 123, 103, 119, 35],⟨areaIndex (0,4,9),true,(207093/500000)⟩⟩, .regular ⟨.polynomial 47,[98, 17, 60, 112, 104, 109, 36],⟨areaIndex (1,4,9),true,(391801/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[106, 95, 61, 7, 105, 20, 40],⟨areaIndex (2,4,7),true,(61141/500000)⟩⟩, .regular ⟨.polynomial 49,[133, 97, 125, 110, 131, 29, 84],⟨areaIndex (0,4,8),true,(24173/250000)⟩⟩,
   .regular ⟨.polynomial 20,[101, 106, 63, 30, 107, 98, 39],⟨areaIndex (4,8,9),true,(21587/200000)⟩⟩, .regular ⟨.polynomial 21,[126, 0, 101, 4, 52, 98, 44],⟨areaIndex (0,7,8),true,(31451/250000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 1, 102, 4, 21, 99, 45],⟨areaIndex (1,7,8),true,(30777/250000)⟩⟩, .regular ⟨.polynomial 23,[130, 99, 108, 1, 126, 103, 93],⟨areaIndex (4,7,8),true,(96451/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[134, 98, 130, 38, 18, 20, 43],⟨areaIndex (0,8,9),true,(53203/250000)⟩⟩, .regular ⟨.polynomial 25,[95, 130, 11],⟨areaIndex (0,5,7),false,(159777/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(159777/250000)⟩, ⟨areaIndex (0,8,9),true,(53203/250000)⟩, ⟨areaIndex (4,7,8),true,(96451/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(30777/250000)⟩, ⟨areaIndex (0,7,8),true,(31451/250000)⟩, ⟨areaIndex (4,8,9),true,(21587/200000)⟩,
   ⟨areaIndex (0,4,8),true,(24173/250000)⟩, ⟨areaIndex (2,4,7),true,(61141/500000)⟩, ⟨areaIndex (1,4,9),true,(391801/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(207093/500000)⟩, ⟨areaIndex (3,5,8),true,(72701/500000)⟩, ⟨areaIndex (2,5,8),true,(106429/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[131, 4, 106],⟨areaIndex (0,3,8),true,(77951/250000)⟩⟩, .regular ⟨.polynomial 27,[7, 5, 3],⟨areaIndex (0,4,7),true,(318947/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[36, 6, 104],⟨areaIndex (0,5,7),true,(375351/1000000)⟩⟩, .regular ⟨.polynomial 30,[21, 6, 109],⟨areaIndex (1,3,8),true,(63563/200000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 11, 19],⟨areaIndex (2,3,4),true,(194243/500000)⟩⟩, .regular ⟨.polynomial 53,[17, 53, 18],⟨areaIndex (5,7,9),false,(520837/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 54, 106],⟨areaIndex (3,8,9),false,(109747/200000)⟩⟩, .regular ⟨.polynomial 32,[111, 12, 107],⟨areaIndex (4,5,9),true,(58787/200000)⟩⟩,
   .regular ⟨.polynomial 55,[110, 2, 39],⟨areaIndex (5,8,9),false,(12287/40000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(293101/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [26, 60] ⟨areaIndex (1,3,9),true,(24129/125000)⟩, .regular ⟨.polynomial 56,[6],⟨areaIndex (2,4,5),false,(305757/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(305757/500000)⟩, ⟨areaIndex (1,3,9),true,(24129/125000)⟩, ⟨areaIndex (3,4,9),false,(293101/500000)⟩,
   ⟨areaIndex (5,8,9),false,(12287/40000)⟩, ⟨areaIndex (4,5,9),true,(58787/200000)⟩, ⟨areaIndex (3,8,9),false,(109747/200000)⟩,
   ⟨areaIndex (5,7,9),false,(520837/1000000)⟩, ⟨areaIndex (2,3,4),true,(194243/500000)⟩, ⟨areaIndex (1,3,8),true,(63563/200000)⟩,
   ⟨areaIndex (0,5,7),true,(375351/1000000)⟩, ⟨areaIndex (0,4,7),true,(318947/1000000)⟩, ⟨areaIndex (0,3,8),true,(77951/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[109, 27, 10, 143, 152, 133],⟨areaIndex (1,3,7),true,(52073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[110, 49, 19, 12, 154, 32, 39],⟨areaIndex (1,2,8),true,(99249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[111, 50, 20, 13, 151, 3, 22],⟨areaIndex (1,8,9),true,(215671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[111, 27, 12, 146, 31, 122],⟨areaIndex (3,7,9),true,(119653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[51, 122, 20, 147, 142, 64, 7],⟨areaIndex (5,7,9),false,(505663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[17, 119, 21, 51, 150, 128, 32],⟨areaIndex (3,4,8),true,(194567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[18, 120, 22, 52, 144, 1],⟨areaIndex (5,8,9),false,(69519/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[111, 1, 136, 15, 159, 116],⟨areaIndex (0,3,8),false,(530801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[112, 2, 137, 16, 159, 153],⟨areaIndex (0,4,8),true,(97703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 125, 32, 133, 63, 124, 42],⟨areaIndex (7,8,9),true,(126153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 0, 6, 128, 32, 129],⟨areaIndex (3,5,7),true,(37331/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[16, 1, 7, 129, 134, 127, 15],⟨areaIndex (4,5,7),true,(63527/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(63527/500000)⟩, ⟨areaIndex (3,5,7),true,(37331/250000)⟩, ⟨areaIndex (7,8,9),true,(126153/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(97703/1000000)⟩, ⟨areaIndex (0,3,8),false,(530801/1000000)⟩, ⟨areaIndex (5,8,9),false,(69519/250000)⟩,
   ⟨areaIndex (3,4,8),true,(194567/1000000)⟩, ⟨areaIndex (5,7,9),false,(505663/1000000)⟩, ⟨areaIndex (3,7,9),true,(119653/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(215671/1000000)⟩, ⟨areaIndex (1,2,8),true,(99249/500000)⟩, ⟨areaIndex (1,3,7),true,(52073/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 2, 124, 126, 1, 131],⟨areaIndex (3,5,8),true,(155101/1000000)⟩⟩, .regular ⟨.polynomial 57,[131, 27],⟨areaIndex (0,3,4),true,(696301/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[132, 28],⟨areaIndex (1,3,4),true,(696301/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 28, 32],⟨areaIndex (0,4,9),true,(8369/20000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 145, 140],⟨areaIndex (1,2,4),true,(192249/500000)⟩⟩, .regular ⟨.polynomial 39,[16, 32, 135],⟨areaIndex (1,3,8),true,(160127/500000)⟩⟩,
   .regular ⟨.polynomial 60,[147, 15, 35],⟨areaIndex (1,4,9),true,(208303/500000)⟩⟩, .regular ⟨.polynomial 41,[79, 6, 131],⟨areaIndex (3,8,9),false,(134759/250000)⟩⟩,
   .regular ⟨.polynomial 43,[134, 132, 10],⟨areaIndex (5,7,9),true,(312153/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 22, 155, 6, 122],⟨areaIndex (1,2,3),true,(9759/62500)⟩⟩,
   .regular ⟨.polynomial 5,[174, 49, 165, 7, 131],⟨areaIndex (1,3,7),true,(104401/1000000)⟩⟩, .regular ⟨.polynomial 45,[171, 12, 166, 149, 131],⟨areaIndex (2,3,7),true,(118621/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(118621/1000000)⟩, ⟨areaIndex (1,3,7),true,(104401/1000000)⟩, ⟨areaIndex (1,2,3),true,(9759/62500)⟩,
   ⟨areaIndex (5,7,9),true,(312153/1000000)⟩, ⟨areaIndex (3,8,9),false,(134759/250000)⟩, ⟨areaIndex (1,4,9),true,(208303/500000)⟩,
   ⟨areaIndex (1,3,8),true,(160127/500000)⟩, ⟨areaIndex (1,2,4),true,(192249/500000)⟩, ⟨areaIndex (0,4,9),true,(8369/20000)⟩,
   ⟨areaIndex (1,3,4),true,(696301/1000000)⟩, ⟨areaIndex (0,3,4),true,(696301/1000000)⟩, ⟨areaIndex (3,5,8),true,(155101/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[10, 142, 167, 18, 16],⟨areaIndex (3,4,7),true,(78043/500000)⟩⟩, .regular ⟨.polynomial 10,[168, 144, 53, 14, 133],⟨areaIndex (3,7,9),true,(60029/500000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 0, 145, 144, 6],⟨areaIndex (3,5,7),true,(154281/1000000)⟩⟩, .regular ⟨.polynomial 61,[178, 21, 13, 156, 131],⟨areaIndex (0,4,8),true,(48973/500000)⟩⟩,
   .regular ⟨.polynomial 62,[160, 140, 156, 15, 88],⟨areaIndex (1,5,8),true,(145163/1000000)⟩⟩, .regular ⟨.polynomial 13,[155, 141, 110, 16, 89],⟨areaIndex (2,5,8),true,(108407/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[3, 142, 149, 144, 25],⟨areaIndex (3,5,8),true,(156013/1000000)⟩⟩, .regular ⟨.polynomial 48,[157, 146, 112, 6, 156, 19, 91],⟨areaIndex (2,4,7),true,(61793/500000)⟩⟩,
   .regular ⟨.polynomial 20,[151, 156, 113, 26, 157, 148, 89],⟨areaIndex (4,8,9),true,(109449/1000000)⟩⟩, .regular ⟨.polynomial 21,[176, 0, 151, 17, 44, 148, 35],⟨areaIndex (0,7,8),true,(133217/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 1, 152, 15, 16, 149, 36],⟨areaIndex (1,7,8),true,(68197/500000)⟩⟩, .regular ⟨.polynomial 23,[21, 149, 158, 1, 176, 153, 143],⟨areaIndex (4,7,8),true,(48739/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(48739/500000)⟩, ⟨areaIndex (1,7,8),true,(68197/500000)⟩, ⟨areaIndex (0,7,8),true,(133217/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(109449/1000000)⟩, ⟨areaIndex (2,4,7),true,(61793/500000)⟩, ⟨areaIndex (3,5,8),true,(156013/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(108407/1000000)⟩, ⟨areaIndex (1,5,8),true,(145163/1000000)⟩, ⟨areaIndex (0,4,8),true,(48973/500000)⟩,
   ⟨areaIndex (3,5,7),true,(154281/1000000)⟩, ⟨areaIndex (3,7,9),true,(60029/500000)⟩, ⟨areaIndex (3,4,7),true,(78043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[144, 179, 9],⟨areaIndex (0,5,7),false,(79107/125000)⟩⟩, .regular ⟨.polynomial 26,[180, 3, 155],⟨areaIndex (0,3,8),true,(319217/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 4, 2],⟨areaIndex (0,4,7),true,(328641/1000000)⟩⟩, .regular ⟨.polynomial 28,[85, 5, 153],⟨areaIndex (0,5,7),true,(95691/250000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 5, 158],⟨areaIndex (1,3,8),true,(66759/200000)⟩⟩, .regular ⟨.polynomial 63,[170, 38, 8],⟨areaIndex (1,4,9),true,(10453/25000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 7, 156],⟨areaIndex (1,5,7),true,(374557/1000000)⟩⟩, .regular ⟨.polynomial 52,[19, 11, 18],⟨areaIndex (2,3,4),true,(398293/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 104, 156],⟨areaIndex (3,8,9),false,(134531/250000)⟩⟩, .regular ⟨.polynomial 32,[161, 12, 157],⟨areaIndex (4,5,9),true,(295449/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[32],⟨areaIndex (0,1,3),false,(303699/1000000)⟩⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(36543/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(36543/62500)⟩, ⟨areaIndex (0,1,3),false,(303699/1000000)⟩, ⟨areaIndex (4,5,9),true,(295449/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(134531/250000)⟩, ⟨areaIndex (2,3,4),true,(398293/1000000)⟩, ⟨areaIndex (1,5,7),true,(374557/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(10453/25000)⟩, ⟨areaIndex (1,3,8),true,(66759/200000)⟩, ⟨areaIndex (0,5,7),true,(95691/250000)⟩,
   ⟨areaIndex (0,4,7),true,(328641/1000000)⟩, ⟨areaIndex (0,3,8),true,(319217/1000000)⟩, ⟨areaIndex (0,5,7),false,(79107/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 36 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [76, 1] ⟨areaIndex (1,3,9),true,(193651/1000000)⟩, .regular ⟨.polynomial 56,[5],⟨areaIndex (2,4,5),false,(601707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[159, 25, 11, 193, 202, 35],⟨areaIndex (1,3,7),true,(105387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[160, 45, 23, 13, 204, 29, 34],⟨areaIndex (1,2,8),true,(52843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[161, 46, 24, 14, 201, 3, 10],⟨areaIndex (1,8,9),true,(228557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[161, 26, 13, 196, 81, 172],⟨areaIndex (3,7,9),true,(121609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[46, 172, 20, 197, 192, 114, 47],⟨areaIndex (5,7,9),false,(494451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[18, 169, 21, 101, 41, 178, 30],⟨areaIndex (3,4,8),true,(98631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[19, 170, 22, 102, 194, 1],⟨areaIndex (5,8,9),false,(2627/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[161, 1, 186, 16, 209, 166],⟨areaIndex (0,3,8),false,(527769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[162, 2, 187, 17, 209, 44],⟨areaIndex (0,4,8),true,(98283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[162, 32, 16, 8, 193, 184, 140],⟨areaIndex (2,7,9),true,(97367/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(97367/1000000)⟩, ⟨areaIndex (0,4,8),true,(98283/1000000)⟩, ⟨areaIndex (0,3,8),false,(527769/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(2627/10000)⟩, ⟨areaIndex (3,4,8),true,(98631/500000)⟩, ⟨areaIndex (5,7,9),false,(494451/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(121609/1000000)⟩, ⟨areaIndex (1,8,9),true,(228557/1000000)⟩, ⟨areaIndex (1,2,8),true,(52843/250000)⟩,
   ⟨areaIndex (1,3,7),true,(105387/1000000)⟩, ⟨areaIndex (2,4,5),false,(601707/1000000)⟩, ⟨areaIndex (1,3,9),true,(193651/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 176, 30, 184, 0, 175, 39],⟨areaIndex (7,8,9),true,(127547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[121, 40, 7, 34, 120, 13],⟨areaIndex (3,4,7),false,(145623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[17, 1, 8, 180, 31, 181],⟨areaIndex (3,5,7),true,(31039/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[18, 2, 9, 181, 186, 179, 17],⟨areaIndex (4,5,7),true,(127987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 3, 176, 178, 1, 183],⟨areaIndex (3,5,8),true,(79861/500000)⟩⟩, .regular ⟨.polynomial 57,[183, 29],⟨areaIndex (0,3,4),true,(43583/62500)⟩⟩,
   .regular ⟨.polynomial 58,[184, 30],⟨areaIndex (1,3,4),true,(43583/62500)⟩⟩, .regular ⟨.polynomial 65,[8, 33, 31],⟨areaIndex (0,4,7),true,(164489/500000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 197, 192],⟨areaIndex (1,2,4),true,(99343/250000)⟩⟩, .regular ⟨.polynomial 39,[18, 34, 187],⟨areaIndex (1,3,8),true,(334781/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[199, 17, 37],⟨areaIndex (1,4,9),true,(215503/500000)⟩⟩, .regular ⟨.polynomial 41,[131, 6, 183],⟨areaIndex (3,8,9),false,(106883/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(106883/200000)⟩, ⟨areaIndex (1,4,9),true,(215503/500000)⟩, ⟨areaIndex (1,3,8),true,(334781/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(99343/250000)⟩, ⟨areaIndex (0,4,7),true,(164489/500000)⟩, ⟨areaIndex (1,3,4),true,(43583/62500)⟩,
   ⟨areaIndex (0,3,4),true,(43583/62500)⟩, ⟨areaIndex (3,5,8),true,(79861/500000)⟩, ⟨areaIndex (4,5,7),true,(127987/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(31039/200000)⟩, ⟨areaIndex (3,4,7),false,(145623/500000)⟩, ⟨areaIndex (7,8,9),true,(127547/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[190, 18, 11],⟨areaIndex (3,8,9),true,(85539/250000)⟩⟩, .regular ⟨.polynomial 43,[187, 185, 12],⟨areaIndex (5,7,9),true,(313547/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 25, 208, 7, 175],⟨areaIndex (1,2,3),true,(3983/25000)⟩⟩, .regular ⟨.polynomial 5,[227, 50, 218, 8, 184],⟨areaIndex (1,3,7),true,(105501/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[224, 13, 219, 202, 184],⟨areaIndex (2,3,7),true,(120401/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 195, 220, 21, 19],⟨areaIndex (3,4,7),true,(78819/500000)⟩⟩,
   .regular ⟨.polynomial 10,[221, 197, 106, 15, 186],⟨areaIndex (3,7,9),true,(24379/200000)⟩⟩, .regular ⟨.polynomial 11,[14, 0, 198, 197, 7],⟨areaIndex (3,5,7),true,(78601/500000)⟩⟩,
   .regular ⟨.polynomial 61,[231, 24, 14, 209, 184],⟨areaIndex (0,4,8),true,(12299/125000)⟩⟩, .regular ⟨.polynomial 66,[225, 193, 219, 16, 141],⟨areaIndex (0,5,8),true,(157951/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[214, 194, 210, 17, 142],⟨areaIndex (1,5,8),true,(29409/200000)⟩⟩, .regular ⟨.polynomial 13,[209, 195, 164, 18, 143],⟨areaIndex (2,5,8),true,(54597/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(54597/500000)⟩, ⟨areaIndex (1,5,8),true,(29409/200000)⟩, ⟨areaIndex (0,5,8),true,(157951/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12299/125000)⟩, ⟨areaIndex (3,5,7),true,(78601/500000)⟩, ⟨areaIndex (3,7,9),true,(24379/200000)⟩,
   ⟨areaIndex (3,4,7),true,(78819/500000)⟩, ⟨areaIndex (2,3,7),true,(120401/1000000)⟩, ⟨areaIndex (1,3,7),true,(105501/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3983/25000)⟩, ⟨areaIndex (5,7,9),true,(313547/1000000)⟩, ⟨areaIndex (3,8,9),true,(85539/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[4, 196, 203, 198, 29],⟨areaIndex (3,5,8),true,(1601/10000)⟩⟩, .regular ⟨.polynomial 67,[228, 49, 17, 203, 23],⟨areaIndex (0,7,8),true,(68087/500000)⟩⟩,
   .regular ⟨.polynomial 68,[48, 15, 13, 237, 114, 215, 190],⟨areaIndex (0,8,9),true,(1427/6250)⟩⟩, .regular ⟨.polynomial 48,[213, 202, 168, 9, 212, 23, 147],⟨areaIndex (2,4,7),true,(123961/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[207, 212, 169, 32, 213, 204, 145],⟨areaIndex (4,8,9),true,(109847/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 0, 207, 18, 19, 204, 41],⟨areaIndex (1,7,8),true,(70813/500000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 204, 213, 4, 231, 208, 198],⟨areaIndex (4,7,8),true,(97899/1000000)⟩⟩, .regular ⟨.polynomial 25,[199, 234, 11],⟨areaIndex (0,5,7),false,(125987/200000)⟩⟩,
   .regular ⟨.polynomial 26,[235, 6, 210],⟨areaIndex (0,3,8),true,(161087/500000)⟩⟩, .regular ⟨.polynomial 27,[12, 7, 2],⟨areaIndex (0,4,7),true,(66493/200000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 8, 208],⟨areaIndex (0,5,7),true,(3097/8000)⟩⟩, .regular ⟨.polynomial 30,[19, 5, 213],⟨areaIndex (1,3,8),true,(340127/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(340127/1000000)⟩, ⟨areaIndex (0,5,7),true,(3097/8000)⟩, ⟨areaIndex (0,4,7),true,(66493/200000)⟩,
   ⟨areaIndex (0,3,8),true,(161087/500000)⟩, ⟨areaIndex (0,5,7),false,(125987/200000)⟩, ⟨areaIndex (4,7,8),true,(97899/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(70813/500000)⟩, ⟨areaIndex (4,8,9),true,(109847/1000000)⟩, ⟨areaIndex (2,4,7),true,(123961/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(1427/6250)⟩, ⟨areaIndex (0,7,8),true,(68087/500000)⟩, ⟨areaIndex (3,5,8),true,(1601/10000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 63,[225, 43, 7],⟨areaIndex (1,4,9),true,(107851/250000)⟩⟩, .regular ⟨.polynomial 64,[14, 7, 211],⟨areaIndex (1,5,7),true,(381671/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 10, 20],⟨areaIndex (2,3,4),true,(201/500)⟩⟩, .regular ⟨.polynomial 54,[14, 159, 211],⟨areaIndex (3,8,9),false,(534037/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[216, 11, 212],⟨areaIndex (4,5,9),true,(295847/1000000)⟩⟩, .regular ⟨.polynomial 33,[35],⟨areaIndex (0,1,3),false,(18917/62500)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (3,4,9),false,(58429/100000)⟩⟩, .support 36 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [131, 1] ⟨areaIndex (1,3,9),true,(24241/125000)⟩,
   .regular ⟨.polynomial 56,[5],⟨areaIndex (2,4,5),false,(299/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[214, 27, 11, 248, 257, 38],⟨areaIndex (1,3,7),true,(105781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[215, 50, 25, 13, 259, 31, 37],⟨areaIndex (1,2,8),true,(43551/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[216, 51, 26, 14, 256, 3, 10],⟨areaIndex (1,8,9),true,(46979/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(46979/200000)⟩, ⟨areaIndex (1,2,8),true,(43551/200000)⟩, ⟨areaIndex (1,3,7),true,(105781/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(299/500)⟩, ⟨areaIndex (1,3,9),true,(24241/125000)⟩, ⟨areaIndex (3,4,9),false,(58429/100000)⟩,
   ⟨areaIndex (0,1,3),false,(18917/62500)⟩, ⟨areaIndex (4,5,9),true,(295847/1000000)⟩, ⟨areaIndex (3,8,9),false,(534037/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(201/500)⟩, ⟨areaIndex (1,5,7),true,(381671/1000000)⟩, ⟨areaIndex (1,4,9),true,(107851/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[216, 28, 13, 251, 136, 227],⟨areaIndex (3,7,9),true,(122523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[51, 227, 23, 252, 247, 169, 52],⟨areaIndex (5,7,9),false,(24503/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[18, 224, 24, 28, 44, 233, 32],⟨areaIndex (3,4,8),true,(99213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[19, 225, 25, 29, 249, 1],⟨areaIndex (5,8,9),false,(256511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[216, 1, 241, 16, 264, 221],⟨areaIndex (0,3,8),false,(526459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[217, 2, 242, 17, 264, 47],⟨areaIndex (0,4,8),true,(98537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[217, 34, 16, 8, 248, 239, 195],⟨areaIndex (2,7,9),true,(12173/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 231, 31, 239, 0, 230, 41],⟨areaIndex (7,8,9),true,(6399/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[16, 0, 7, 234, 31, 235],⟨areaIndex (3,5,7),true,(39397/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[17, 1, 8, 235, 240, 233, 16],⟨areaIndex (4,5,7),true,(32081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 2, 230, 232, 1, 237],⟨areaIndex (3,5,8),true,(20201/125000)⟩⟩, .regular ⟨.polynomial 57,[237, 28],⟨areaIndex (0,3,4),true,(697749/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(697749/1000000)⟩, ⟨areaIndex (3,5,8),true,(20201/125000)⟩, ⟨areaIndex (4,5,7),true,(32081/250000)⟩,
   ⟨areaIndex (3,5,7),true,(39397/250000)⟩, ⟨areaIndex (7,8,9),true,(6399/50000)⟩, ⟨areaIndex (2,7,9),true,(12173/125000)⟩,
   ⟨areaIndex (0,4,8),true,(98537/1000000)⟩, ⟨areaIndex (0,3,8),false,(526459/1000000)⟩, ⟨areaIndex (5,8,9),false,(256511/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(99213/500000)⟩, ⟨areaIndex (5,7,9),false,(24503/50000)⟩, ⟨areaIndex (3,7,9),true,(122523/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 58,[238, 29],⟨areaIndex (1,3,4),true,(697749/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 34, 32],⟨areaIndex (0,4,9),true,(13647/31250)⟩⟩,
   .regular ⟨.polynomial 38,[15, 251, 246],⟨areaIndex (1,2,4),true,(80751/200000)⟩⟩, .regular ⟨.polynomial 39,[17, 33, 241],⟨areaIndex (1,3,8),true,(340407/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[253, 16, 35],⟨areaIndex (1,4,9),true,(218871/500000)⟩⟩, .regular ⟨.polynomial 41,[185, 6, 237],⟨areaIndex (3,8,9),false,(532529/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[240, 238, 10],⟨areaIndex (5,7,9),true,(15699/50000)⟩⟩, .regular ⟨.polynomial 3,[4, 23, 261, 6, 228],⟨areaIndex (1,2,3),true,(80439/500000)⟩⟩,
   .regular ⟨.polynomial 5,[280, 50, 271, 7, 237],⟨areaIndex (1,3,7),true,(26457/250000)⟩⟩, .regular ⟨.polynomial 45,[277, 12, 272, 255, 237],⟨areaIndex (2,3,7),true,(121127/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 248, 273, 19, 17],⟨areaIndex (3,4,7),true,(158311/1000000)⟩⟩, .regular ⟨.polynomial 10,[274, 250, 159, 14, 239],⟨areaIndex (3,7,9),true,(30661/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(30661/250000)⟩, ⟨areaIndex (3,4,7),true,(158311/1000000)⟩, ⟨areaIndex (2,3,7),true,(121127/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(26457/250000)⟩, ⟨areaIndex (1,2,3),true,(80439/500000)⟩, ⟨areaIndex (5,7,9),true,(15699/50000)⟩,
   ⟨areaIndex (3,8,9),false,(532529/1000000)⟩, ⟨areaIndex (1,4,9),true,(218871/500000)⟩, ⟨areaIndex (1,3,8),true,(340407/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(80751/200000)⟩, ⟨areaIndex (0,4,9),true,(13647/31250)⟩, ⟨areaIndex (1,3,4),true,(697749/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 69,[4, 251, 264, 257, 189],⟨areaIndex (1,3,9),true,(194257/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 1, 252, 251, 7],⟨areaIndex (3,5,7),true,(79209/500000)⟩⟩,
   .regular ⟨.polynomial 61,[285, 23, 14, 263, 238],⟨areaIndex (0,4,8),true,(49291/500000)⟩⟩, .regular ⟨.polynomial 66,[279, 247, 273, 16, 195],⟨areaIndex (0,5,8),true,(2482/15625)⟩⟩,
   .regular ⟨.polynomial 62,[268, 248, 264, 17, 196],⟨areaIndex (1,5,8),true,(73907/500000)⟩⟩, .regular ⟨.polynomial 13,[263, 249, 218, 18, 197],⟨areaIndex (2,5,8),true,(21903/200000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 250, 257, 252, 28],⟨areaIndex (3,5,8),true,(32353/200000)⟩⟩, .regular ⟨.polynomial 48,[265, 254, 220, 8, 264, 21, 199],⟨areaIndex (2,4,7),true,(24823/200000)⟩⟩,
   .regular ⟨.polynomial 20,[259, 264, 221, 29, 265, 256, 197],⟨areaIndex (4,8,9),true,(110019/1000000)⟩⟩, .regular ⟨.polynomial 21,[284, 0, 259, 19, 48, 256, 38],⟨areaIndex (0,7,8),true,(1383/10000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 1, 260, 17, 18, 257, 39],⟨areaIndex (1,7,8),true,(71891/500000)⟩⟩, .regular ⟨.polynomial 23,[23, 257, 266, 1, 284, 261, 251],⟨areaIndex (4,7,8),true,(12271/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(12271/125000)⟩, ⟨areaIndex (1,7,8),true,(71891/500000)⟩, ⟨areaIndex (0,7,8),true,(1383/10000)⟩,
   ⟨areaIndex (4,8,9),true,(110019/1000000)⟩, ⟨areaIndex (2,4,7),true,(24823/200000)⟩, ⟨areaIndex (3,5,8),true,(32353/200000)⟩,
   ⟨areaIndex (2,5,8),true,(21903/200000)⟩, ⟨areaIndex (1,5,8),true,(73907/500000)⟩, ⟨areaIndex (0,5,8),true,(2482/15625)⟩,
   ⟨areaIndex (0,4,8),true,(49291/500000)⟩, ⟨areaIndex (3,5,7),true,(79209/500000)⟩, ⟨areaIndex (1,3,9),true,(194257/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[252, 287, 10],⟨areaIndex (0,5,7),false,(628719/1000000)⟩⟩, .regular ⟨.polynomial 26,[288, 3, 263],⟨areaIndex (0,3,8),true,(3243/10000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 4, 2],⟨areaIndex (0,4,7),true,(6701/20000)⟩⟩, .regular ⟨.polynomial 28,[11, 5, 261],⟨areaIndex (0,5,7),true,(97537/250000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 5, 266],⟨areaIndex (1,3,8),true,(34261/100000)⟩⟩, .regular ⟨.polynomial 63,[278, 41, 8],⟨areaIndex (1,4,9),true,(218957/500000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 7, 264],⟨areaIndex (1,5,7),true,(96149/250000)⟩⟩, .regular ⟨.polynomial 52,[21, 11, 20],⟨areaIndex (2,3,4),true,(403553/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 212, 264],⟨areaIndex (3,8,9),false,(133093/250000)⟩⟩, .regular ⟨.polynomial 32,[269, 12, 265],⟨areaIndex (4,5,9),true,(296019/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (3,4,9),false,(292059/500000)⟩⟩, .regular ⟨.polynomial 56,[3],⟨areaIndex (2,4,5),false,(596447/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(596447/1000000)⟩, ⟨areaIndex (3,4,9),false,(292059/500000)⟩, ⟨areaIndex (4,5,9),true,(296019/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(133093/250000)⟩, ⟨areaIndex (2,3,4),true,(403553/1000000)⟩, ⟨areaIndex (1,5,7),true,(96149/250000)⟩,
   ⟨areaIndex (1,4,9),true,(218957/500000)⟩, ⟨areaIndex (1,3,8),true,(34261/100000)⟩, ⟨areaIndex (0,5,7),true,(97537/250000)⟩,
   ⟨areaIndex (0,4,7),true,(6701/20000)⟩, ⟨areaIndex (0,3,8),true,(3243/10000)⟩, ⟨areaIndex (0,5,7),false,(628719/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[265, 25, 9, 299, 308, 35],⟨areaIndex (1,3,7),true,(105949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[266, 46, 22, 11, 310, 29, 34],⟨areaIndex (1,2,8),true,(110597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[267, 47, 23, 12, 307, 25, 8],⟨areaIndex (1,8,9),true,(238333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[267, 25, 11, 302, 187, 278],⟨areaIndex (3,7,9),true,(15363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[47, 278, 18, 303, 298, 220, 48],⟨areaIndex (5,7,9),false,(122057/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 275, 19, 25, 41, 284, 30],⟨areaIndex (3,4,8),true,(39791/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[17, 276, 20, 26, 300, 1],⟨areaIndex (5,8,9),false,(63311/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[267, 1, 292, 14, 315, 272],⟨areaIndex (0,3,8),false,(65733/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[268, 2, 293, 15, 315, 44],⟨areaIndex (0,4,8),true,(12331/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[268, 31, 14, 8, 299, 290, 246],⟨areaIndex (2,7,9),true,(97391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 282, 28, 290, 0, 281, 39],⟨areaIndex (7,8,9),true,(6407/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[227, 40, 7, 33, 226, 12],⟨areaIndex (3,4,7),false,(14449/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(14449/50000)⟩, ⟨areaIndex (7,8,9),true,(6407/50000)⟩, ⟨areaIndex (2,7,9),true,(97391/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(12331/125000)⟩, ⟨areaIndex (0,3,8),false,(65733/125000)⟩, ⟨areaIndex (5,8,9),false,(63311/250000)⟩,
   ⟨areaIndex (3,4,8),true,(39791/200000)⟩, ⟨areaIndex (5,7,9),false,(122057/250000)⟩, ⟨areaIndex (3,7,9),true,(15363/125000)⟩,
   ⟨areaIndex (1,8,9),true,(238333/1000000)⟩, ⟨areaIndex (1,2,8),true,(110597/500000)⟩, ⟨areaIndex (1,3,7),true,(105949/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 1, 8, 286, 29, 287],⟨areaIndex (3,5,7),true,(7929/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[16, 2, 9, 287, 292, 285, 15],⟨areaIndex (4,5,7),true,(25693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 3, 282, 284, 1, 289],⟨areaIndex (3,5,8),true,(162403/1000000)⟩⟩, .regular ⟨.polynomial 57,[289, 27],⟨areaIndex (0,3,4),true,(349009/500000)⟩⟩,
   .regular ⟨.polynomial 58,[290, 28],⟨areaIndex (1,3,4),true,(349009/500000)⟩⟩, .regular ⟨.polynomial 65,[8, 31, 29],⟨areaIndex (0,4,7),true,(83779/250000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 303, 298],⟨areaIndex (1,2,4),true,(203597/500000)⟩⟩, .regular ⟨.polynomial 39,[18, 32, 293],⟨areaIndex (1,3,8),true,(342731/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[305, 17, 35],⟨areaIndex (1,4,9),true,(55169/125000)⟩⟩, .regular ⟨.polynomial 41,[237, 6, 289],⟨areaIndex (3,8,9),false,(265867/500000)⟩⟩,
   .regular ⟨.polynomial 43,[292, 290, 11],⟨areaIndex (5,7,9),true,(15707/50000)⟩⟩, .regular ⟨.polynomial 3,[4, 46, 313, 6, 280],⟨areaIndex (1,2,3),true,(80903/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(80903/500000)⟩, ⟨areaIndex (5,7,9),true,(15707/50000)⟩, ⟨areaIndex (3,8,9),false,(265867/500000)⟩,
   ⟨areaIndex (1,4,9),true,(55169/125000)⟩, ⟨areaIndex (1,3,8),true,(342731/1000000)⟩, ⟨areaIndex (1,2,4),true,(203597/500000)⟩,
   ⟨areaIndex (0,4,7),true,(83779/250000)⟩, ⟨areaIndex (1,3,4),true,(349009/500000)⟩, ⟨areaIndex (0,3,4),true,(349009/500000)⟩,
   ⟨areaIndex (3,5,8),true,(162403/1000000)⟩, ⟨areaIndex (4,5,7),true,(25693/200000)⟩, ⟨areaIndex (3,5,7),true,(7929/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 5,[332, 49, 323, 7, 289],⟨areaIndex (1,3,7),true,(105979/1000000)⟩⟩, .regular ⟨.polynomial 45,[329, 12, 324, 307, 289],⟨areaIndex (2,3,7),true,(30357/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 300, 325, 20, 18],⟨areaIndex (3,4,7),true,(158631/1000000)⟩⟩, .regular ⟨.polynomial 10,[326, 302, 211, 14, 291],⟨areaIndex (3,7,9),true,(61477/500000)⟩⟩,
   .regular ⟨.polynomial 69,[4, 303, 316, 309, 241],⟨areaIndex (1,3,9),true,(194967/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 1, 304, 303, 7],⟨areaIndex (3,5,7),true,(158933/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[337, 24, 14, 315, 290],⟨areaIndex (0,4,8),true,(24669/250000)⟩⟩, .regular ⟨.polynomial 66,[331, 299, 325, 16, 247],⟨areaIndex (0,5,8),true,(79613/500000)⟩⟩,
   .regular ⟨.polynomial 62,[320, 300, 316, 17, 248],⟨areaIndex (1,5,8),true,(148137/1000000)⟩⟩, .regular ⟨.polynomial 13,[315, 301, 270, 18, 249],⟨areaIndex (2,5,8),true,(2193/20000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 302, 309, 304, 29],⟨areaIndex (3,5,8),true,(16247/100000)⟩⟩, .regular ⟨.polynomial 67,[334, 47, 17, 309, 23],⟨areaIndex (0,7,8),true,(1743/12500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1743/12500)⟩, ⟨areaIndex (3,5,8),true,(16247/100000)⟩, ⟨areaIndex (2,5,8),true,(2193/20000)⟩,
   ⟨areaIndex (1,5,8),true,(148137/1000000)⟩, ⟨areaIndex (0,5,8),true,(79613/500000)⟩, ⟨areaIndex (0,4,8),true,(24669/250000)⟩,
   ⟨areaIndex (3,5,7),true,(158933/1000000)⟩, ⟨areaIndex (1,3,9),true,(194967/1000000)⟩, ⟨areaIndex (3,7,9),true,(61477/500000)⟩,
   ⟨areaIndex (3,4,7),true,(158631/1000000)⟩, ⟨areaIndex (2,3,7),true,(30357/250000)⟩, ⟨areaIndex (1,3,7),true,(105979/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[318, 307, 273, 9, 317, 22, 252],⟨areaIndex (2,4,7),true,(62093/500000)⟩⟩, .regular ⟨.polynomial 20,[312, 317, 274, 31, 318, 309, 250],⟨areaIndex (4,8,9),true,(110097/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 0, 312, 17, 18, 309, 39],⟨areaIndex (1,7,8),true,(36203/250000)⟩⟩, .regular ⟨.polynomial 23,[23, 309, 318, 3, 336, 313, 303],⟨areaIndex (4,7,8),true,(98317/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[304, 339, 10],⟨areaIndex (0,5,7),false,(157051/250000)⟩⟩, .regular ⟨.polynomial 26,[340, 5, 315],⟨areaIndex (0,3,8),true,(1017/3125)⟩⟩,
   .regular ⟨.polynomial 27,[11, 6, 2],⟨areaIndex (0,4,7),true,(336433/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 7, 313],⟨areaIndex (0,5,7),true,(195833/500000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 5, 318],⟨areaIndex (1,3,8),true,(343791/1000000)⟩⟩, .regular ⟨.polynomial 63,[330, 42, 7],⟨areaIndex (1,4,9),true,(44143/100000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 7, 316],⟨areaIndex (1,5,7),true,(385949/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 10, 20],⟨areaIndex (2,3,4),true,(80849/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(80849/200000)⟩, ⟨areaIndex (1,5,7),true,(385949/1000000)⟩, ⟨areaIndex (1,4,9),true,(44143/100000)⟩,
   ⟨areaIndex (1,3,8),true,(343791/1000000)⟩, ⟨areaIndex (0,5,7),true,(195833/500000)⟩, ⟨areaIndex (0,4,7),true,(336433/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(1017/3125)⟩, ⟨areaIndex (0,5,7),false,(157051/250000)⟩, ⟨areaIndex (4,7,8),true,(98317/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(36203/250000)⟩, ⟨areaIndex (4,8,9),true,(110097/1000000)⟩, ⟨areaIndex (2,4,7),true,(62093/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 54,[13, 264, 316],⟨areaIndex (3,8,9),false,(531667/1000000)⟩⟩, .regular ⟨.polynomial 32,[321, 11, 317],⟨areaIndex (4,5,9),true,(296097/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (3,4,9),false,(14601/25000)⟩⟩, .regular ⟨.polynomial 56,[3],⟨areaIndex (2,4,5),false,(119151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[317, 25, 9, 351, 360, 35],⟨areaIndex (1,3,7),true,(106037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[318, 47, 22, 11, 362, 29, 34],⟨areaIndex (1,2,8),true,(55767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[319, 48, 23, 12, 359, 25, 8],⟨areaIndex (1,8,9),true,(120131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[319, 25, 11, 354, 239, 330],⟨areaIndex (3,7,9),true,(24613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[48, 330, 20, 355, 350, 272, 49],⟨areaIndex (5,7,9),false,(30457/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 327, 21, 25, 41, 336, 30],⟨areaIndex (3,4,8),true,(99601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[17, 328, 22, 26, 352, 1],⟨areaIndex (5,8,9),false,(251589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[319, 1, 344, 14, 367, 324],⟨areaIndex (0,3,8),false,(262793/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(262793/500000)⟩, ⟨areaIndex (5,8,9),false,(251589/1000000)⟩, ⟨areaIndex (3,4,8),true,(99601/500000)⟩,
   ⟨areaIndex (5,7,9),false,(30457/62500)⟩, ⟨areaIndex (3,7,9),true,(24613/200000)⟩, ⟨areaIndex (1,8,9),true,(120131/500000)⟩,
   ⟨areaIndex (1,2,8),true,(55767/250000)⟩, ⟨areaIndex (1,3,7),true,(106037/1000000)⟩, ⟨areaIndex (2,4,5),false,(119151/200000)⟩,
   ⟨areaIndex (3,4,9),false,(14601/25000)⟩, ⟨areaIndex (4,5,9),true,(296097/1000000)⟩, ⟨areaIndex (3,8,9),false,(531667/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[320, 2, 345, 15, 367, 44],⟨areaIndex (0,4,8),true,(98707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[320, 31, 14, 8, 351, 342, 298],⟨areaIndex (2,7,9),true,(48697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 334, 28, 342, 0, 333, 39],⟨areaIndex (7,8,9),true,(64103/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[279, 40, 7, 33, 278, 12],⟨areaIndex (3,4,7),false,(57749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 1, 8, 338, 29, 339],⟨areaIndex (3,5,7),true,(79501/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[16, 2, 9, 339, 344, 337, 15],⟨areaIndex (4,5,7),true,(64263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 3, 334, 336, 1, 341],⟨areaIndex (3,5,8),true,(162789/1000000)⟩⟩, .regular ⟨.polynomial 57,[341, 27],⟨areaIndex (0,3,4),true,(698167/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[342, 28],⟨areaIndex (1,3,4),true,(698167/1000000)⟩⟩, .regular ⟨.polynomial 65,[8, 33, 29],⟨areaIndex (0,4,7),true,(21029/62500)⟩⟩,
   .regular ⟨.polynomial 38,[16, 355, 350],⟨areaIndex (1,2,4),true,(102267/250000)⟩⟩, .regular ⟨.polynomial 39,[18, 32, 345],⟨areaIndex (1,3,8),true,(343849/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(343849/1000000)⟩, ⟨areaIndex (1,2,4),true,(102267/250000)⟩, ⟨areaIndex (0,4,7),true,(21029/62500)⟩,
   ⟨areaIndex (1,3,4),true,(698167/1000000)⟩, ⟨areaIndex (0,3,4),true,(698167/1000000)⟩, ⟨areaIndex (3,5,8),true,(162789/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(64263/500000)⟩, ⟨areaIndex (3,5,7),true,(79501/500000)⟩, ⟨areaIndex (3,4,7),false,(57749/200000)⟩,
   ⟨areaIndex (7,8,9),true,(64103/500000)⟩, ⟨areaIndex (2,7,9),true,(48697/500000)⟩, ⟨areaIndex (0,4,8),true,(98707/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 60,[357, 17, 34],⟨areaIndex (1,4,9),true,(443359/1000000)⟩⟩, .regular ⟨.polynomial 41,[289, 6, 341],⟨areaIndex (3,8,9),false,(132837/250000)⟩⟩,
   .regular ⟨.polynomial 43,[344, 342, 11],⟨areaIndex (5,7,9),true,(157103/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 46, 365, 6, 332],⟨areaIndex (1,2,3),true,(162557/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[384, 49, 375, 7, 341],⟨areaIndex (1,3,7),true,(106053/1000000)⟩⟩, .regular ⟨.polynomial 45,[381, 12, 376, 359, 341],⟨areaIndex (2,3,7),true,(30389/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 352, 377, 20, 18],⟨areaIndex (3,4,7),true,(31757/200000)⟩⟩, .regular ⟨.polynomial 10,[378, 354, 263, 14, 343],⟨areaIndex (3,7,9),true,(61543/500000)⟩⟩,
   .regular ⟨.polynomial 69,[4, 355, 368, 361, 293],⟨areaIndex (1,3,9),true,(195541/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 1, 356, 355, 7],⟨areaIndex (3,5,7),true,(79589/500000)⟩⟩,
   .regular ⟨.polynomial 61,[389, 24, 14, 367, 342],⟨areaIndex (0,4,8),true,(98723/1000000)⟩⟩, .regular ⟨.polynomial 66,[383, 351, 377, 16, 299],⟨areaIndex (0,5,8),true,(159409/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(159409/1000000)⟩, ⟨areaIndex (0,4,8),true,(98723/1000000)⟩, ⟨areaIndex (3,5,7),true,(79589/500000)⟩,
   ⟨areaIndex (1,3,9),true,(195541/1000000)⟩, ⟨areaIndex (3,7,9),true,(61543/500000)⟩, ⟨areaIndex (3,4,7),true,(31757/200000)⟩,
   ⟨areaIndex (2,3,7),true,(30389/250000)⟩, ⟨areaIndex (1,3,7),true,(106053/1000000)⟩, ⟨areaIndex (1,2,3),true,(162557/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(157103/500000)⟩, ⟨areaIndex (3,8,9),false,(132837/250000)⟩, ⟨areaIndex (1,4,9),true,(443359/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 62,[372, 352, 368, 17, 300],⟨areaIndex (1,5,8),true,(29659/200000)⟩⟩, .regular ⟨.polynomial 13,[367, 353, 322, 18, 301],⟨areaIndex (2,5,8),true,(27429/250000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 354, 361, 356, 29],⟨areaIndex (3,5,8),true,(81411/500000)⟩⟩, .regular ⟨.polynomial 67,[386, 47, 17, 361, 23],⟨areaIndex (0,7,8),true,(28007/200000)⟩⟩,
   .regular ⟨.polynomial 48,[370, 359, 325, 9, 369, 22, 304],⟨areaIndex (2,4,7),true,(6211/50000)⟩⟩, .regular ⟨.polynomial 20,[364, 369, 326, 31, 370, 361, 302],⟨areaIndex (4,8,9),true,(55067/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 0, 364, 17, 18, 361, 39],⟨areaIndex (1,7,8),true,(2907/20000)⟩⟩, .regular ⟨.polynomial 23,[23, 361, 370, 3, 388, 365, 355],⟨areaIndex (4,7,8),true,(19679/200000)⟩⟩,
   .regular ⟨.polynomial 25,[356, 391, 10],⟨areaIndex (0,5,7),false,(627959/1000000)⟩⟩, .regular ⟨.polynomial 26,[392, 5, 367],⟨areaIndex (0,3,8),true,(65207/200000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 6, 2],⟨areaIndex (0,4,7),true,(337153/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 7, 365],⟨areaIndex (0,5,7),true,(98111/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(98111/250000)⟩, ⟨areaIndex (0,4,7),true,(337153/1000000)⟩, ⟨areaIndex (0,3,8),true,(65207/200000)⟩,
   ⟨areaIndex (0,5,7),false,(627959/1000000)⟩, ⟨areaIndex (4,7,8),true,(19679/200000)⟩, ⟨areaIndex (1,7,8),true,(2907/20000)⟩,
   ⟨areaIndex (4,8,9),true,(55067/500000)⟩, ⟨areaIndex (2,4,7),true,(6211/50000)⟩, ⟨areaIndex (0,7,8),true,(28007/200000)⟩,
   ⟨areaIndex (3,5,8),true,(81411/500000)⟩, ⟨areaIndex (2,5,8),true,(27429/250000)⟩, ⟨areaIndex (1,5,8),true,(29659/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[19, 5, 370],⟨areaIndex (1,3,8),true,(344403/1000000)⟩⟩, .regular ⟨.polynomial 63,[382, 42, 7],⟨areaIndex (1,4,9),true,(110849/250000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 7, 368],⟨areaIndex (1,5,7),true,(77329/200000)⟩⟩, .regular ⟨.polynomial 52,[21, 10, 20],⟨areaIndex (2,3,4),true,(404561/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 316, 368],⟨areaIndex (3,8,9),false,(106263/200000)⟩⟩, .regular ⟨.polynomial 32,[373, 11, 369],⟨areaIndex (4,5,9),true,(148067/500000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (3,4,9),false,(584003/1000000)⟩⟩, .regular ⟨.polynomial 56,[3],⟨areaIndex (2,4,5),false,(595439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[369, 25, 9, 403, 412, 35],⟨areaIndex (1,3,7),true,(106081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[370, 47, 22, 11, 414, 29, 34],⟨areaIndex (1,2,8),true,(14007/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[371, 48, 23, 12, 411, 25, 8],⟨areaIndex (1,8,9),true,(241347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[371, 25, 11, 406, 291, 382],⟨areaIndex (3,7,9),true,(61571/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(61571/500000)⟩, ⟨areaIndex (1,8,9),true,(241347/1000000)⟩, ⟨areaIndex (1,2,8),true,(14007/62500)⟩,
   ⟨areaIndex (1,3,7),true,(106081/1000000)⟩, ⟨areaIndex (2,4,5),false,(595439/1000000)⟩, ⟨areaIndex (3,4,9),false,(584003/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(148067/500000)⟩, ⟨areaIndex (3,8,9),false,(106263/200000)⟩, ⟨areaIndex (2,3,4),true,(404561/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(77329/200000)⟩, ⟨areaIndex (1,4,9),true,(110849/250000)⟩, ⟨areaIndex (1,3,8),true,(344403/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[48, 382, 20, 407, 402, 324, 49],⟨areaIndex (5,7,9),false,(24343/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 379, 21, 25, 41, 388, 30],⟨areaIndex (3,4,8),true,(49831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[17, 380, 22, 26, 404, 1],⟨areaIndex (5,8,9),false,(250751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[371, 1, 396, 14, 419, 376],⟨areaIndex (0,3,8),false,(525449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[372, 2, 397, 15, 419, 44],⟨areaIndex (0,4,8),true,(49369/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[372, 31, 14, 8, 403, 394, 350],⟨areaIndex (2,7,9),true,(24349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 386, 28, 394, 0, 385, 39],⟨areaIndex (7,8,9),true,(32059/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[331, 40, 7, 33, 330, 12],⟨areaIndex (3,4,7),false,(902/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[15, 1, 8, 390, 29, 391],⟨areaIndex (3,5,7),true,(39803/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[16, 2, 9, 391, 396, 389, 15],⟨areaIndex (4,5,7),true,(32139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 3, 386, 388, 1, 393],⟨areaIndex (3,5,8),true,(8149/50000)⟩⟩, .regular ⟨.polynomial 57,[393, 27],⟨areaIndex (0,3,4),true,(139649/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(139649/200000)⟩, ⟨areaIndex (3,5,8),true,(8149/50000)⟩, ⟨areaIndex (4,5,7),true,(32139/250000)⟩,
   ⟨areaIndex (3,5,7),true,(39803/250000)⟩, ⟨areaIndex (3,4,7),false,(902/3125)⟩, ⟨areaIndex (7,8,9),true,(32059/250000)⟩,
   ⟨areaIndex (2,7,9),true,(24349/250000)⟩, ⟨areaIndex (0,4,8),true,(49369/500000)⟩, ⟨areaIndex (0,3,8),false,(525449/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(250751/1000000)⟩, ⟨areaIndex (3,4,8),true,(49831/250000)⟩, ⟨areaIndex (5,7,9),false,(24343/50000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 58,[394, 28],⟨areaIndex (1,3,4),true,(139649/200000)⟩⟩, .regular ⟨.polynomial 65,[8, 33, 29],⟨areaIndex (0,4,7),true,(21073/62500)⟩⟩,
   .regular ⟨.polynomial 38,[16, 407, 402],⟨areaIndex (1,2,4),true,(6408/15625)⟩⟩, .regular ⟨.polynomial 39,[18, 32, 397],⟨areaIndex (1,3,8),true,(344431/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[409, 17, 34],⟨areaIndex (1,4,9),true,(444481/1000000)⟩⟩, .regular ⟨.polynomial 41,[341, 6, 393],⟨areaIndex (3,8,9),false,(531157/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[400, 18, 11],⟨areaIndex (3,8,9),true,(172189/500000)⟩⟩, .regular ⟨.polynomial 43,[397, 395, 12],⟨areaIndex (5,7,9),true,(78559/250000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 47, 418, 7, 385],⟨areaIndex (1,2,3),true,(81529/500000)⟩⟩, .regular ⟨.polynomial 5,[437, 50, 428, 8, 394],⟨areaIndex (1,3,7),true,(10609/100000)⟩⟩,
   .regular ⟨.polynomial 45,[434, 13, 429, 412, 394],⟨areaIndex (2,3,7),true,(6081/50000)⟩⟩, .regular ⟨.polynomial 8,[11, 405, 430, 21, 19],⟨areaIndex (3,4,7),true,(79431/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(79431/500000)⟩, ⟨areaIndex (2,3,7),true,(6081/50000)⟩, ⟨areaIndex (1,3,7),true,(10609/100000)⟩,
   ⟨areaIndex (1,2,3),true,(81529/500000)⟩, ⟨areaIndex (5,7,9),true,(78559/250000)⟩, ⟨areaIndex (3,8,9),true,(172189/500000)⟩,
   ⟨areaIndex (3,8,9),false,(531157/1000000)⟩, ⟨areaIndex (1,4,9),true,(444481/1000000)⟩, ⟨areaIndex (1,3,8),true,(344431/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6408/15625)⟩, ⟨areaIndex (0,4,7),true,(21073/62500)⟩, ⟨areaIndex (1,3,4),true,(139649/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 10,[431, 407, 316, 15, 396],⟨areaIndex (3,7,9),true,(7697/62500)⟩⟩, .regular ⟨.polynomial 69,[4, 408, 421, 414, 346],⟨areaIndex (1,3,9),true,(7837/40000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 1, 409, 408, 8],⟨areaIndex (3,5,7),true,(1593/10000)⟩⟩, .regular ⟨.polynomial 61,[442, 25, 15, 420, 395],⟨areaIndex (0,4,8),true,(98747/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[436, 404, 430, 17, 352],⟨areaIndex (0,5,8),true,(319/2000)⟩⟩, .regular ⟨.polynomial 62,[425, 405, 421, 18, 353],⟨areaIndex (1,5,8),true,(37093/250000)⟩⟩,
   .regular ⟨.polynomial 13,[420, 406, 375, 19, 354],⟨areaIndex (2,5,8),true,(109749/1000000)⟩⟩, .regular ⟨.polynomial 46,[4, 407, 414, 409, 30],⟨areaIndex (3,5,8),true,(162997/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[439, 48, 18, 414, 24],⟨areaIndex (0,7,8),true,(70169/500000)⟩⟩, .regular ⟨.polynomial 68,[47, 16, 14, 448, 325, 426, 401],⟨areaIndex (0,8,9),true,(118467/500000)⟩⟩,
   .regular ⟨.polynomial 48,[424, 413, 379, 10, 423, 24, 358],⟨areaIndex (2,4,7),true,(31059/250000)⟩⟩, .regular ⟨.polynomial 20,[418, 423, 380, 33, 424, 415, 356],⟨areaIndex (4,8,9),true,(13769/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(13769/125000)⟩, ⟨areaIndex (2,4,7),true,(31059/250000)⟩, ⟨areaIndex (0,8,9),true,(118467/500000)⟩,
   ⟨areaIndex (0,7,8),true,(70169/500000)⟩, ⟨areaIndex (3,5,8),true,(162997/1000000)⟩, ⟨areaIndex (2,5,8),true,(109749/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(37093/250000)⟩, ⟨areaIndex (0,5,8),true,(319/2000)⟩, ⟨areaIndex (0,4,8),true,(98747/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1593/10000)⟩, ⟨areaIndex (1,3,9),true,(7837/40000)⟩, ⟨areaIndex (3,7,9),true,(7697/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[14, 0, 418, 19, 20, 415, 41],⟨areaIndex (1,7,8),true,(145641/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 415, 424, 4, 442, 419, 409],⟨areaIndex (4,7,8),true,(24609/250000)⟩⟩,
   .regular ⟨.polynomial 25,[410, 445, 11],⟨areaIndex (0,5,7),false,(627837/1000000)⟩⟩, .regular ⟨.polynomial 26,[446, 6, 421],⟨areaIndex (0,3,8),true,(163169/500000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 7, 2],⟨areaIndex (0,4,7),true,(337521/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 8, 419],⟨areaIndex (0,5,7),true,(196419/500000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 5, 424],⟨areaIndex (1,3,8),true,(344731/1000000)⟩⟩, .regular ⟨.polynomial 63,[436, 44, 7],⟨areaIndex (1,4,9),true,(444499/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 7, 422],⟨areaIndex (1,5,7),true,(387013/1000000)⟩⟩, .regular ⟨.polynomial 52,[22, 10, 21],⟨areaIndex (2,3,4),true,(202359/500000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 370, 422],⟨areaIndex (3,8,9),false,(26557/50000)⟩⟩, .regular ⟨.polynomial 32,[427, 11, 423],⟨areaIndex (4,5,9),true,(37019/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(37019/125000)⟩, ⟨areaIndex (3,8,9),false,(26557/50000)⟩, ⟨areaIndex (2,3,4),true,(202359/500000)⟩,
   ⟨areaIndex (1,5,7),true,(387013/1000000)⟩, ⟨areaIndex (1,4,9),true,(444499/1000000)⟩, ⟨areaIndex (1,3,8),true,(344731/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(196419/500000)⟩, ⟨areaIndex (0,4,7),true,(337521/1000000)⟩, ⟨areaIndex (0,3,8),true,(163169/500000)⟩,
   ⟨areaIndex (0,5,7),false,(627837/1000000)⟩, ⟨areaIndex (4,7,8),true,(24609/250000)⟩, ⟨areaIndex (1,7,8),true,(145641/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 34,[0],⟨areaIndex (3,4,9),false,(116797/200000)⟩⟩, .regular ⟨.polynomial 56,[3],⟨areaIndex (2,4,5),false,(297641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[423, 26, 9, 457, 466, 37],⟨areaIndex (1,3,7),true,(106103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[424, 49, 23, 11, 468, 30, 36],⟨areaIndex (1,2,8),true,(112347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[425, 50, 24, 12, 465, 26, 8],⟨areaIndex (1,8,9),true,(241951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[425, 26, 11, 460, 345, 436],⟨areaIndex (3,7,9),true,(6159/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[50, 436, 21, 461, 456, 378, 51],⟨areaIndex (5,7,9),false,(243317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 433, 22, 26, 43, 442, 31],⟨areaIndex (3,4,8),true,(39877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,5,9, true⟩,[17, 434, 23, 27, 458, 1],⟨areaIndex (5,8,9),false,(31291/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[425, 1, 450, 14, 473, 430],⟨areaIndex (0,3,8),false,(26269/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[426, 2, 451, 15, 473, 46],⟨areaIndex (0,4,8),true,(49377/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[426, 32, 14, 8, 457, 448, 404],⟨areaIndex (2,7,9),true,(97397/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(97397/1000000)⟩, ⟨areaIndex (0,4,8),true,(49377/500000)⟩, ⟨areaIndex (0,3,8),false,(26269/50000)⟩,
   ⟨areaIndex (5,8,9),false,(31291/125000)⟩, ⟨areaIndex (3,4,8),true,(39877/200000)⟩, ⟨areaIndex (5,7,9),false,(243317/500000)⟩,
   ⟨areaIndex (3,7,9),true,(6159/50000)⟩, ⟨areaIndex (1,8,9),true,(241951/1000000)⟩, ⟨areaIndex (1,2,8),true,(112347/500000)⟩,
   ⟨areaIndex (1,3,7),true,(106103/1000000)⟩, ⟨areaIndex (2,4,5),false,(297641/500000)⟩, ⟨areaIndex (3,4,9),false,(116797/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 440, 29, 448, 0, 439, 40],⟨areaIndex (7,8,9),true,(513/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[14, 0, 7, 443, 29, 444],⟨areaIndex (3,5,7),true,(159317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[15, 1, 8, 444, 449, 442, 14],⟨areaIndex (4,5,7),true,(12857/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 2, 439, 441, 1, 446],⟨areaIndex (3,5,8),true,(40769/250000)⟩⟩,
   .regular ⟨.polynomial 57,[446, 26],⟨areaIndex (0,3,4),true,(349143/500000)⟩⟩, .regular ⟨.polynomial 58,[447, 27],⟨areaIndex (1,3,4),true,(349143/500000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 32, 30],⟨areaIndex (0,4,9),true,(5573/12500)⟩⟩, .regular ⟨.polynomial 38,[15, 460, 455],⟨areaIndex (1,2,4),true,(205347/500000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 31, 450],⟨areaIndex (1,3,8),true,(43093/125000)⟩⟩, .regular ⟨.polynomial 60,[462, 16, 33],⟨areaIndex (1,4,9),true,(445103/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[394, 6, 446],⟨areaIndex (3,8,9),false,(531061/1000000)⟩⟩, .regular ⟨.polynomial 42,[453, 17, 10],⟨areaIndex (3,8,9),true,(34443/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(34443/100000)⟩, ⟨areaIndex (3,8,9),false,(531061/1000000)⟩, ⟨areaIndex (1,4,9),true,(445103/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(43093/125000)⟩, ⟨areaIndex (1,2,4),true,(205347/500000)⟩, ⟨areaIndex (0,4,9),true,(5573/12500)⟩,
   ⟨areaIndex (1,3,4),true,(349143/500000)⟩, ⟨areaIndex (0,3,4),true,(349143/500000)⟩, ⟨areaIndex (3,5,8),true,(40769/250000)⟩,
   ⟨areaIndex (4,5,7),true,(12857/100000)⟩, ⟨areaIndex (3,5,7),true,(159317/1000000)⟩, ⟨areaIndex (7,8,9),true,(513/4000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 43,[450, 448, 11],⟨areaIndex (5,7,9),true,(1257/4000)⟩⟩, .regular ⟨.polynomial 3,[5, 47, 471, 7, 438],⟨areaIndex (1,2,3),true,(163367/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[490, 50, 481, 8, 447],⟨areaIndex (1,3,7),true,(26527/250000)⟩⟩, .regular ⟨.polynomial 45,[487, 13, 482, 465, 447],⟨areaIndex (2,3,7),true,(30413/250000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 458, 483, 20, 18],⟨areaIndex (3,4,7),true,(1589/10000)⟩⟩, .regular ⟨.polynomial 10,[484, 460, 369, 15, 449],⟨areaIndex (3,7,9),true,(24637/200000)⟩⟩,
   .regular ⟨.polynomial 69,[4, 461, 474, 467, 399],⟨areaIndex (1,3,9),true,(196161/1000000)⟩⟩, .regular ⟨.polynomial 11,[15, 1, 462, 461, 8],⟨areaIndex (3,5,7),true,(159361/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[495, 24, 15, 473, 448],⟨areaIndex (0,4,8),true,(98759/1000000)⟩⟩, .regular ⟨.polynomial 66,[489, 457, 483, 17, 405],⟨areaIndex (0,5,8),true,(79773/500000)⟩⟩,
   .regular ⟨.polynomial 62,[478, 458, 474, 18, 406],⟨areaIndex (1,5,8),true,(148411/1000000)⟩⟩, .regular ⟨.polynomial 13,[473, 459, 428, 19, 407],⟨areaIndex (2,5,8),true,(21953/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(21953/200000)⟩, ⟨areaIndex (1,5,8),true,(148411/1000000)⟩, ⟨areaIndex (0,5,8),true,(79773/500000)⟩,
   ⟨areaIndex (0,4,8),true,(98759/1000000)⟩, ⟨areaIndex (3,5,7),true,(159361/1000000)⟩, ⟨areaIndex (1,3,9),true,(196161/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(24637/200000)⟩, ⟨areaIndex (3,4,7),true,(1589/10000)⟩, ⟨areaIndex (2,3,7),true,(30413/250000)⟩,
   ⟨areaIndex (1,3,7),true,(26527/250000)⟩, ⟨areaIndex (1,2,3),true,(163367/1000000)⟩, ⟨areaIndex (5,7,9),true,(1257/4000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 46,[4, 460, 467, 462, 29],⟨areaIndex (3,5,8),true,(40771/250000)⟩⟩, .regular ⟨.polynomial 68,[45, 15, 13, 500, 377, 478, 453],⟨areaIndex (0,8,9),true,(59331/250000)⟩⟩,
   .regular ⟨.polynomial 48,[476, 465, 431, 9, 475, 23, 410],⟨areaIndex (2,4,7),true,(31061/250000)⟩⟩, .regular ⟨.polynomial 20,[470, 475, 432, 31, 476, 467, 408],⟨areaIndex (4,8,9),true,(110161/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[495, 0, 470, 21, 48, 467, 39],⟨areaIndex (0,7,8),true,(140513/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 1, 471, 19, 20, 468, 40],⟨areaIndex (1,7,8),true,(145799/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 468, 477, 1, 495, 472, 462],⟨areaIndex (4,7,8),true,(49229/500000)⟩⟩, .regular ⟨.polynomial 70,[26, 461, 42],⟨areaIndex (0,3,9),false,(191459/250000)⟩⟩,
   .regular ⟨.polynomial 25,[464, 499, 12],⟨areaIndex (0,5,7),false,(9809/15625)⟩⟩, .regular ⟨.polynomial 26,[500, 4, 475],⟨areaIndex (0,3,8),true,(326513/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 5, 3],⟨areaIndex (0,4,7),true,(33773/100000)⟩⟩, .regular ⟨.polynomial 28,[13, 6, 473],⟨areaIndex (0,5,7),true,(393059/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(393059/1000000)⟩, ⟨areaIndex (0,4,7),true,(33773/100000)⟩, ⟨areaIndex (0,3,8),true,(326513/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(9809/15625)⟩, ⟨areaIndex (0,3,9),false,(191459/250000)⟩, ⟨areaIndex (4,7,8),true,(49229/500000)⟩,
   ⟨areaIndex (1,7,8),true,(145799/1000000)⟩, ⟨areaIndex (0,7,8),true,(140513/1000000)⟩, ⟨areaIndex (4,8,9),true,(110161/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(31061/250000)⟩, ⟨areaIndex (0,8,9),true,(59331/250000)⟩, ⟨areaIndex (3,5,8),true,(40771/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 30,[21, 6, 478],⟨areaIndex (1,3,8),true,(344907/1000000)⟩⟩, .regular ⟨.polynomial 63,[490, 44, 9],⟨areaIndex (1,4,9),true,(55639/125000)⟩⟩,
   .regular ⟨.polynomial 64,[15, 8, 476],⟨areaIndex (1,5,7),true,(38721/100000)⟩⟩, .regular ⟨.polynomial 52,[23, 12, 22],⟨areaIndex (2,3,4),true,(101199/250000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 424, 476],⟨areaIndex (3,8,9),false,(531053/1000000)⟩⟩, .regular ⟨.polynomial 32,[481, 13, 477],⟨areaIndex (4,5,9),true,(296161/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (3,4,9),false,(72997/125000)⟩⟩, .regular ⟨.polynomial 56,[3],⟨areaIndex (2,4,5),false,(148801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[477, 27, 9, 511, 520, 38],⟨areaIndex (1,3,7),true,(21223/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[478, 49, 24, 11, 522, 31, 37],⟨areaIndex (1,2,8),true,(3516/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[479, 50, 25, 12, 519, 27, 8],⟨areaIndex (1,8,9),true,(242293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[479, 27, 11, 514, 399, 490],⟨areaIndex (3,7,9),true,(123199/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(123199/1000000)⟩, ⟨areaIndex (1,8,9),true,(242293/1000000)⟩, ⟨areaIndex (1,2,8),true,(3516/15625)⟩,
   ⟨areaIndex (1,3,7),true,(21223/200000)⟩, ⟨areaIndex (2,4,5),false,(148801/250000)⟩, ⟨areaIndex (3,4,9),false,(72997/125000)⟩,
   ⟨areaIndex (4,5,9),true,(296161/1000000)⟩, ⟨areaIndex (3,8,9),false,(531053/1000000)⟩, ⟨areaIndex (2,3,4),true,(101199/250000)⟩,
   ⟨areaIndex (1,5,7),true,(38721/100000)⟩, ⟨areaIndex (1,4,9),true,(55639/125000)⟩, ⟨areaIndex (1,3,8),true,(344907/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,5,9, true⟩,[50, 490, 19, 515, 510, 432, 51],⟨areaIndex (5,7,9),false,(486519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 487, 20, 27, 44, 496, 32],⟨areaIndex (3,4,8),true,(24927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[478, 0, 503, 13, 526, 483],⟨areaIndex (0,3,8),false,(105069/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[479, 1, 504, 14, 526, 46],⟨areaIndex (0,4,8),true,(49381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[479, 32, 13, 7, 510, 501, 457],⟨areaIndex (2,7,9),true,(48699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 493, 29, 501, 0, 492, 40],⟨areaIndex (7,8,9),true,(128257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[13, 0, 6, 496, 29, 497],⟨areaIndex (3,5,7),true,(159369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[6, 1, 491, 493, 0, 498],⟨areaIndex (3,5,8),true,(40781/250000)⟩⟩,
   .regular ⟨.polynomial 57,[498, 25],⟨areaIndex (0,3,4),true,(174577/250000)⟩⟩, .regular ⟨.polynomial 58,[499, 26],⟨areaIndex (1,3,4),true,(174577/250000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 32, 30],⟨areaIndex (0,4,9),true,(446247/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 512, 507],⟨areaIndex (1,2,4),true,(25689/62500)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(25689/62500)⟩, ⟨areaIndex (0,4,9),true,(446247/1000000)⟩, ⟨areaIndex (1,3,4),true,(174577/250000)⟩,
   ⟨areaIndex (0,3,4),true,(174577/250000)⟩, ⟨areaIndex (3,5,8),true,(40781/250000)⟩, ⟨areaIndex (3,5,7),true,(159369/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(128257/1000000)⟩, ⟨areaIndex (2,7,9),true,(48699/500000)⟩, ⟨areaIndex (0,4,8),true,(49381/500000)⟩,
   ⟨areaIndex (0,3,8),false,(105069/200000)⟩, ⟨areaIndex (3,4,8),true,(24927/125000)⟩, ⟨areaIndex (5,7,9),false,(486519/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 39,[15, 30, 502],⟨areaIndex (1,3,8),true,(172457/500000)⟩⟩, .regular ⟨.polynomial 60,[514, 14, 33],⟨areaIndex (1,4,9),true,(222727/500000)⟩⟩,
   .regular ⟨.polynomial 41,[446, 6, 498],⟨areaIndex (3,8,9),false,(531013/1000000)⟩⟩, .regular ⟨.polynomial 43,[501, 499, 9],⟨areaIndex (5,7,9),true,(314257/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[540, 47, 531, 6, 497],⟨areaIndex (1,3,7),true,(106117/1000000)⟩⟩, .regular ⟨.polynomial 71,[8, 508, 33, 448, 497],⟨areaIndex (3,4,9),true,(388661/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 508, 533, 16, 15],⟨areaIndex (3,4,7),true,(3973/25000)⟩⟩, .regular ⟨.polynomial 10,[534, 510, 419, 12, 499],⟨areaIndex (3,7,9),true,(123201/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 0, 511, 510, 5],⟨areaIndex (3,5,7),true,(159391/1000000)⟩⟩, .regular ⟨.polynomial 61,[544, 19, 12, 522, 497],⟨areaIndex (0,4,8),true,(19753/200000)⟩⟩,
   .regular ⟨.polynomial 66,[538, 506, 532, 14, 454],⟨areaIndex (0,5,8),true,(9973/62500)⟩⟩, .regular ⟨.polynomial 13,[521, 507, 476, 15, 455],⟨areaIndex (2,5,8),true,(109773/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(109773/1000000)⟩, ⟨areaIndex (0,5,8),true,(9973/62500)⟩, ⟨areaIndex (0,4,8),true,(19753/200000)⟩,
   ⟨areaIndex (3,5,7),true,(159391/1000000)⟩, ⟨areaIndex (3,7,9),true,(123201/1000000)⟩, ⟨areaIndex (3,4,7),true,(3973/25000)⟩,
   ⟨areaIndex (3,4,9),true,(388661/1000000)⟩, ⟨areaIndex (1,3,7),true,(106117/1000000)⟩, ⟨areaIndex (5,7,9),true,(314257/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(531013/1000000)⟩, ⟨areaIndex (1,4,9),true,(222727/500000)⟩, ⟨areaIndex (1,3,8),true,(172457/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 20,[515, 520, 477, 22, 521, 512, 453],⟨areaIndex (4,8,9),true,(22033/200000)⟩⟩, .regular ⟨.polynomial 21,[540, 0, 515, 14, 39, 512, 30],⟨areaIndex (0,7,8),true,(2197/15625)⟩⟩,
   .regular ⟨.polynomial 50,[9, 1, 516, 12, 13, 513, 31],⟨areaIndex (1,7,8),true,(145887/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 513, 522, 1, 540, 517, 507],⟨areaIndex (4,7,8),true,(98471/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[508, 543, 7],⟨areaIndex (0,5,7),false,(313873/500000)⟩⟩, .regular ⟨.polynomial 26,[544, 3, 519],⟨areaIndex (0,3,8),true,(20413/62500)⟩⟩,
   .regular ⟨.polynomial 27,[8, 4, 2],⟨areaIndex (0,4,7),true,(84461/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 5, 517],⟨areaIndex (0,5,7),true,(49147/125000)⟩⟩,
   .regular ⟨.polynomial 72,[22, 507, 463],⟨areaIndex (1,4,5),false,(239/500)⟩⟩, .regular ⟨.polynomial 30,[16, 6, 523],⟨areaIndex (1,3,8),true,(86251/250000)⟩⟩,
   .regular ⟨.polynomial 73,[535, 7, 6],⟨areaIndex (1,4,7),true,(168679/500000)⟩⟩, .regular ⟨.polynomial 74,[531, 11, 523],⟨areaIndex (2,4,5),true,(295773/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(295773/1000000)⟩, ⟨areaIndex (1,4,7),true,(168679/500000)⟩, ⟨areaIndex (1,3,8),true,(86251/250000)⟩,
   ⟨areaIndex (1,4,5),false,(239/500)⟩, ⟨areaIndex (0,5,7),true,(49147/125000)⟩, ⟨areaIndex (0,4,7),true,(84461/250000)⟩,
   ⟨areaIndex (0,3,8),true,(20413/62500)⟩, ⟨areaIndex (0,5,7),false,(313873/500000)⟩, ⟨areaIndex (4,7,8),true,(98471/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(145887/1000000)⟩, ⟨areaIndex (0,7,8),true,(2197/15625)⟩, ⟨areaIndex (4,8,9),true,(22033/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 31,[526, 16, 30],⟨areaIndex (3,8,9),true,(172229/500000)⟩⟩, .regular ⟨.polynomial 32,[525, 12, 521],⟨areaIndex (4,5,9),true,(59233/200000)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (0,1,3),false,(75423/250000)⟩⟩, .regular ⟨.polynomial 75,[29],⟨areaIndex (0,1,4),false,(75423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, true⟩,[520, 19, 8, 555, 440, 531],⟨areaIndex (3,7,9),true,(15401/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[12, 527, 15, 18, 32, 536, 22],⟨areaIndex (3,4,8),true,(24929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[474, 26, 1, 21, 474],⟨areaIndex (3,5,7),false,(43709/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(43709/125000)⟩, ⟨areaIndex (3,4,8),true,(24929/125000)⟩, ⟨areaIndex (3,7,9),true,(15401/125000)⟩,
   ⟨areaIndex (0,1,4),false,(75423/250000)⟩, ⟨areaIndex (0,1,3),false,(75423/250000)⟩, ⟨areaIndex (4,5,9),true,(59233/200000)⟩,
   ⟨areaIndex (3,8,9),true,(172229/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(75423/250000)⟩, ⟨areaIndex (0,1,4),false,(75423/250000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(174577/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(20413/62500)⟩, ⟨areaIndex (0,4,7),true,(84461/250000)⟩, ⟨areaIndex (1,2,4),true,(25689/62500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(174577/250000)⟩, ⟨areaIndex (1,3,8),true,(86251/250000)⟩,
   ⟨areaIndex (1,4,5),false,(239/500)⟩, ⟨areaIndex (1,4,7),true,(168679/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(295773/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(3973/25000)⟩,
   ⟨areaIndex (3,4,8),true,(24929/125000)⟩, ⟨areaIndex (3,4,9),true,(388661/1000000)⟩, ⟨areaIndex (3,5,7),false,(43709/125000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(15401/125000)⟩,
   ⟨areaIndex (3,8,9),true,(172229/500000)⟩, ⟨areaIndex (4,5,9),true,(59233/200000)⟩, ⟨areaIndex (5,7,9),true,(314257/1000000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmmmpmmmStage0
