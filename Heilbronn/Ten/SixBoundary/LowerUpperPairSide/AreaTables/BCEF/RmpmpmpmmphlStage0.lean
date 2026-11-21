module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(317757/500000)), ((21139/200000),(201211/500000)), ((256583/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(78551/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(136257/250000)), ((150123/250000),(907/1000)), ((504821/1000000),(168911/200000)), ((71/100),(1)), ((119863/1000000),(261759/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,5),false,(292660524929/500000000000)⟩,
   ⟨areaIndex (2,3,8),false,(11194787687/31250000000)⟩, ⟨areaIndex (2,3,4),false,(856410197/1000000000)⟩, ⟨areaIndex (1,5,9),false,(94963823501/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(202950104607/1000000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(603436791687/1000000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(136769029157/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(80980308587/500000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(56332454203/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (292660524929/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (11194787687/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (856410197/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94963823501/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (411492664307/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (202950104607/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (603436791687/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (136769029157/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (80980308587/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (56332454203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 1 3 4 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 1 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 9 2 4 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,4,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 3 2 4 7 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 0 3 5 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 1 3 4 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,3,4,7)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 3 8 2 4 5 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 3 5 0 4 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,3,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,2,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[55, 50, 33],⟨areaIndex (0,2,4),true,(8699/25000)⟩⟩, .regular ⟨.polynomial 1,[53, 50, 25],⟨areaIndex (0,3,4),true,(322769/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 49, 19],⟨areaIndex (0,4,9),true,(8699/25000)⟩⟩, .regular ⟨.polynomial 3,[5, 36, 35],⟨areaIndex (4,5,7),false,(199661/500000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 36, 40, 37, 6],⟨areaIndex (2,3,7),true,(88077/500000)⟩⟩, .regular ⟨.polynomial 5,[59, 27, 57, 36, 8],⟨areaIndex (0,5,8),true,(7243/50000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 53, 31, 62, 48, 3, 17],⟨areaIndex (1,4,7),true,(145371/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 68, 54, 50, 55, 49, 13],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 50, 40, 52, 41, 51, 17],⟨areaIndex (4,5,7),true,(199467/1000000)⟩⟩, .regular ⟨.polynomial 9,[41, 50, 38, 52, 40, 51, 18],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 43, 52, 9, 68, 47, 18],⟨areaIndex (0,3,7),true,(111939/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 46, 43, 34, 44, 32, 13],⟨areaIndex (3,7,9),true,(120351/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(120351/1000000)⟩, ⟨areaIndex (0,3,7),true,(111939/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩,
   ⟨areaIndex (4,5,7),true,(199467/1000000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (1,4,7),true,(145371/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7243/50000)⟩, ⟨areaIndex (2,3,7),true,(88077/500000)⟩, ⟨areaIndex (4,5,7),false,(199661/500000)⟩,
   ⟨areaIndex (0,4,9),true,(8699/25000)⟩, ⟨areaIndex (0,3,4),true,(322769/1000000)⟩, ⟨areaIndex (0,2,4),true,(8699/25000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 28, 42, 36, 47, 30, 12],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 13,[39, 40, 47, 32, 49, 29, 17],⟨areaIndex (5,8,9),true,(115759/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 3, 9],⟨areaIndex (0,2,3),true,(381093/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 9, 37],⟨areaIndex (0,3,5),true,(16543/50000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 63, 4],⟨areaIndex (0,3,9),true,(32529/100000)⟩⟩, .regular ⟨.polynomial 17,[9, 64, 32],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 60, 13],⟨areaIndex (1,2,3),true,(181077/500000)⟩⟩, .regular ⟨.polynomial 19,[65, 12, 52],⟨areaIndex (1,2,4),true,(331371/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 59, 8],⟨areaIndex (1,3,9),true,(306351/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 53, 12],⟨areaIndex (2,4,5),true,(385467/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 51, 12],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 23,[45, 43, 13],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,5),true,(385467/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(306351/1000000)⟩, ⟨areaIndex (1,2,4),true,(331371/1000000)⟩, ⟨areaIndex (1,2,3),true,(181077/500000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,9),true,(32529/100000)⟩, ⟨areaIndex (0,3,5),true,(16543/50000)⟩,
   ⟨areaIndex (0,2,3),true,(381093/1000000)⟩, ⟨areaIndex (5,8,9),true,(115759/1000000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[46, 43, 10],⟨areaIndex (3,5,9),true,(301759/1000000)⟩⟩, .regular ⟨.polynomial 25,[51],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (1,2,5),true,(181077/500000)⟩⟩, .regular ⟨.polynomial 27,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 27,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,3,4),false,(614533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[44, 63, 80, 85, 13, 65, 53],⟨areaIndex (3,7,9),true,(35067/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[44, 55, 80, 83, 89, 73, 24],⟨areaIndex (1,7,8),true,(24719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[44, 54, 26, 84, 17, 68],⟨areaIndex (2,3,8),true,(71/625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[45, 55, 27, 85, 86, 68, 63],⟨areaIndex (2,8,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 3, 81, 23, 96, 15, 79],⟨areaIndex (1,2,7),true,(78/625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[44, 30, 77, 0, 95, 34, 33],⟨areaIndex (0,4,7),true,(35439/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(35439/200000)⟩, ⟨areaIndex (1,2,7),true,(78/625)⟩, ⟨areaIndex (2,8,9),true,(112653/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(71/625)⟩, ⟨areaIndex (1,7,8),true,(24719/250000)⟩, ⟨areaIndex (3,7,9),true,(35067/250000)⟩,
   ⟨areaIndex (2,3,4),false,(614533/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(181077/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(301759/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 31, 78, 1, 93, 90, 88],⟨areaIndex (0,7,8),true,(30729/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, true⟩,[46, 32, 79, 2, 17, 81],⟨areaIndex (1,4,7),true,(152919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[47, 33, 80, 3, 11, 81],⟨areaIndex (1,5,7),true,(39379/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[47, 72, 1, 4, 18, 74, 62],⟨areaIndex (3,7,9),true,(14849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[48, 73, 2, 5, 78, 6, 56],⟨areaIndex (7,8,9),true,(1862/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[47, 1, 80, 83, 100, 25, 23],⟨areaIndex (0,5,7),true,(155147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[47, 57, 81, 3, 82, 60, 58],⟨areaIndex (4,7,8),true,(103767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 19, 75, 38, 105, 104, 102],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 66, 21, 11, 106, 105, 103],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[47, 36, 77, 78, 15, 16],⟨areaIndex (3,4,7),false,(46787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[48, 37, 78, 79, 18, 72],⟨areaIndex (3,5,7),false,(604003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[49, 38, 79, 80, 82, 70, 22],⟨areaIndex (3,7,9),true,(77861/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(77861/500000)⟩, ⟨areaIndex (3,5,7),false,(604003/1000000)⟩, ⟨areaIndex (3,4,7),false,(46787/100000)⟩,
   ⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (4,7,8),true,(103767/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(155147/1000000)⟩, ⟨areaIndex (7,8,9),true,(1862/15625)⟩, ⟨areaIndex (3,7,9),true,(14849/100000)⟩,
   ⟨areaIndex (1,5,7),true,(39379/250000)⟩, ⟨areaIndex (1,4,7),true,(152919/1000000)⟩, ⟨areaIndex (0,7,8),true,(30729/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 5, 68, 72, 32, 99, 6],⟨areaIndex (0,5,8),true,(158107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[50, 65, 68, 73, 85, 27, 79],⟨areaIndex (2,5,8),true,(348879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[51, 66, 69, 74, 45, 83, 78],⟨areaIndex (2,7,8),true,(104143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[52, 67, 70, 75, 27, 42, 66],⟨areaIndex (5,7,8),true,(137293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 72, 74, 87, 82, 80],⟨areaIndex (2,8,9),true,(60819/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 73],⟨areaIndex (2,3,5),true,(703993/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[109, 18, 87],⟨areaIndex (0,2,4),true,(72639/200000)⟩⟩, .regular ⟨.polynomial 30,[107, 6, 77],⟨areaIndex (0,3,5),true,(344107/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 103, 15],⟨areaIndex (0,8,9),true,(83771/250000)⟩⟩, .regular ⟨.polynomial 32,[99, 96, 9],⟨areaIndex (1,3,9),true,(170861/500000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 97, 17],⟨areaIndex (1,8,9),true,(77761/250000)⟩⟩, .regular ⟨.polynomial 34,[83, 79, 16],⟨areaIndex (3,4,7),true,(289767/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(289767/1000000)⟩, ⟨areaIndex (1,8,9),true,(77761/250000)⟩, ⟨areaIndex (1,3,9),true,(170861/500000)⟩,
   ⟨areaIndex (0,8,9),true,(83771/250000)⟩, ⟨areaIndex (0,3,5),true,(344107/1000000)⟩, ⟨areaIndex (0,2,4),true,(72639/200000)⟩,
   ⟨areaIndex (2,3,5),true,(703993/1000000)⟩, ⟨areaIndex (2,8,9),true,(60819/500000)⟩, ⟨areaIndex (5,7,8),true,(137293/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(104143/1000000)⟩, ⟨areaIndex (2,5,8),true,(348879/1000000)⟩, ⟨areaIndex (0,5,8),true,(158107/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 4,[97, 92, 6, 93, 62],⟨areaIndex (2,3,7),true,(88871/500000)⟩⟩, .regular ⟨.polynomial 35,[98, 91, 96, 39, 33],⟨areaIndex (2,4,9),true,(83541/500000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 36, 97, 88, 8],⟨areaIndex (3,4,9),false,(337413/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 83, 2, 85, 16],⟨areaIndex (2,3,8),true,(135763/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 106, 96, 108, 97, 107, 73],⟨areaIndex (4,5,7),true,(106867/500000)⟩⟩, .regular ⟨.polynomial 38,[98, 7, 93, 109, 3, 107, 74],⟨areaIndex (4,7,9),true,(74523/500000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 53, 88, 11, 118, 44, 36],⟨areaIndex (0,5,8),true,(90743/500000)⟩⟩, .regular ⟨.polynomial 40,[111, 99, 7, 40, 109, 45, 39],⟨areaIndex (1,4,7),true,(108549/500000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 84, 98, 92, 103, 86, 42],⟨areaIndex (2,4,8),true,(15891/125000)⟩⟩, .regular ⟨.polynomial 13,[95, 16, 47, 88, 15, 85, 39],⟨areaIndex (5,8,9),true,(2291/12500)⟩⟩,
   .regular ⟨.polynomial 15,[122, 3, 92],⟨areaIndex (0,3,5),true,(183743/500000)⟩⟩, .regular ⟨.polynomial 18,[36, 113, 10],⟨areaIndex (1,2,3),true,(197771/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(197771/500000)⟩, ⟨areaIndex (0,3,5),true,(183743/500000)⟩, ⟨areaIndex (5,8,9),true,(2291/12500)⟩,
   ⟨areaIndex (2,4,8),true,(15891/125000)⟩, ⟨areaIndex (1,4,7),true,(108549/500000)⟩, ⟨areaIndex (0,5,8),true,(90743/500000)⟩,
   ⟨areaIndex (4,7,9),true,(74523/500000)⟩, ⟨areaIndex (4,5,7),true,(106867/500000)⟩, ⟨areaIndex (2,3,8),true,(135763/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(337413/500000)⟩, ⟨areaIndex (2,4,9),true,(83541/500000)⟩, ⟨areaIndex (2,3,7),true,(88871/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[37, 4, 105],⟨areaIndex (1,2,4),true,(217449/500000)⟩⟩, .regular ⟨.polynomial 41,[117, 115, 27],⟨areaIndex (1,4,7),true,(114283/500000)⟩⟩,
   .regular ⟨.polynomial 21,[107, 106, 9],⟨areaIndex (2,4,5),true,(199867/500000)⟩⟩, .regular ⟨.polynomial 24,[97, 94, 5],⟨areaIndex (3,5,9),true,(1154/3125)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(197771/500000)⟩⟩, .regular ⟨.polynomial 27,[23],⟨areaIndex (3,4,5),false,(296007/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(300133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[92, 103, 128, 131, 35, 121, 5],⟨areaIndex (1,7,8),true,(109113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[90, 14, 127, 44, 142, 7, 125],⟨areaIndex (1,2,7),true,(64563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[90, 20, 123, 0, 141, 26, 79],⟨areaIndex (0,4,7),true,(18059/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[90, 115, 8, 1, 23, 29, 98],⟨areaIndex (7,8,9),true,(127571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[89, 35, 122, 125, 38, 135, 26],⟨areaIndex (0,7,8),true,(131033/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(131033/1000000)⟩, ⟨areaIndex (7,8,9),true,(127571/1000000)⟩, ⟨areaIndex (0,4,7),true,(18059/100000)⟩,
   ⟨areaIndex (1,2,7),true,(64563/500000)⟩, ⟨areaIndex (1,7,8),true,(109113/1000000)⟩, ⟨areaIndex (2,3,4),false,(300133/500000)⟩,
   ⟨areaIndex (3,4,5),false,(296007/1000000)⟩, ⟨areaIndex (1,2,5),true,(197771/500000)⟩, ⟨areaIndex (3,5,9),true,(1154/3125)⟩,
   ⟨areaIndex (2,4,5),true,(199867/500000)⟩, ⟨areaIndex (1,4,7),true,(114283/500000)⟩, ⟨areaIndex (1,2,4),true,(217449/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[56, 106, 34, 20, 146, 145, 143],⟨areaIndex (0,1,8),true,(123099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[87, 20, 117, 118, 12, 8],⟨areaIndex (1,2,7),true,(65973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[88, 21, 118, 119, 7, 8],⟨areaIndex (3,4,7),false,(456549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[89, 22, 119, 120, 122, 110, 11],⟨areaIndex (3,7,9),true,(3329/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[25, 104, 107, 112, 34, 13, 118],⟨areaIndex (2,5,8),true,(11069/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[26, 105, 108, 113, 28, 122, 117],⟨areaIndex (2,7,8),true,(52339/500000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 110],⟨areaIndex (2,3,5),true,(44033/62500)⟩⟩, .regular ⟨.polynomial 0,[146, 9, 124],⟨areaIndex (0,2,4),true,(36659/100000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 139, 9],⟨areaIndex (0,8,9),true,(87901/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 19, 126],⟨areaIndex (1,2,4),true,(56689/125000)⟩⟩,
   .regular ⟨.polynomial 32,[136, 133, 6],⟨areaIndex (1,3,9),true,(7049/20000)⟩⟩, .regular ⟨.polynomial 33,[15, 134, 12],⟨areaIndex (1,8,9),true,(82421/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(82421/250000)⟩, ⟨areaIndex (1,3,9),true,(7049/20000)⟩, ⟨areaIndex (1,2,4),true,(56689/125000)⟩,
   ⟨areaIndex (0,8,9),true,(87901/250000)⟩, ⟨areaIndex (0,2,4),true,(36659/100000)⟩, ⟨areaIndex (2,3,5),true,(44033/62500)⟩,
   ⟨areaIndex (2,7,8),true,(52339/500000)⟩, ⟨areaIndex (2,5,8),true,(11069/31250)⟩, ⟨areaIndex (3,7,9),true,(3329/20000)⟩,
   ⟨areaIndex (3,4,7),false,(456549/1000000)⟩, ⟨areaIndex (1,2,7),true,(65973/500000)⟩, ⟨areaIndex (0,1,8),true,(123099/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 43,[2, 128, 19, 129, 98],⟨areaIndex (1,2,7),true,(134903/1000000)⟩⟩, .regular ⟨.polynomial 4,[134, 129, 6, 130, 99],⟨areaIndex (2,3,7),true,(177827/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[135, 128, 133, 23, 70],⟨areaIndex (2,4,9),true,(33709/200000)⟩⟩, .regular ⟨.polynomial 36,[20, 73, 134, 125, 8],⟨areaIndex (3,4,9),false,(329187/500000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 142, 132, 144, 133, 143, 109],⟨areaIndex (4,5,7),true,(107823/500000)⟩⟩, .regular ⟨.polynomial 38,[134, 6, 129, 145, 2, 143, 110],⟨areaIndex (4,7,9),true,(3767/25000)⟩⟩,
   .regular ⟨.polynomial 39,[31, 33, 124, 10, 154, 27, 23],⟨areaIndex (0,5,8),true,(49139/250000)⟩⟩, .regular ⟨.polynomial 40,[147, 135, 43, 26, 145, 28, 75],⟨areaIndex (1,4,7),true,(57307/250000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 124, 136, 128, 137, 126, 100],⟨areaIndex (2,3,8),true,(68207/500000)⟩⟩, .regular ⟨.polynomial 12,[14, 121, 135, 129, 140, 123, 79],⟨areaIndex (2,4,8),true,(127191/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[132, 53, 31, 125, 15, 122, 27],⟨areaIndex (5,8,9),true,(18993/100000)⟩⟩, .regular ⟨.polynomial 15,[159, 4, 129],⟨areaIndex (0,3,5),true,(95639/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(95639/250000)⟩, ⟨areaIndex (5,8,9),true,(18993/100000)⟩, ⟨areaIndex (2,4,8),true,(127191/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(68207/500000)⟩, ⟨areaIndex (1,4,7),true,(57307/250000)⟩, ⟨areaIndex (0,5,8),true,(49139/250000)⟩,
   ⟨areaIndex (4,7,9),true,(3767/25000)⟩, ⟨areaIndex (4,5,7),true,(107823/500000)⟩, ⟨areaIndex (3,4,9),false,(329187/500000)⟩,
   ⟨areaIndex (2,4,9),true,(33709/200000)⟩, ⟨areaIndex (2,3,7),true,(177827/1000000)⟩, ⟨areaIndex (1,2,7),true,(134903/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 18,[11, 150, 10],⟨areaIndex (1,2,3),true,(40573/100000)⟩⟩, .regular ⟨.polynomial 19,[12, 5, 142],⟨areaIndex (1,2,4),true,(457131/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[154, 152, 23],⟨areaIndex (1,4,7),true,(239887/1000000)⟩⟩, .regular ⟨.polynomial 21,[144, 143, 10],⟨areaIndex (2,4,5),true,(200823/500000)⟩⟩,
   .regular ⟨.polynomial 24,[134, 131, 5],⟨areaIndex (3,5,9),true,(37593/100000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(40573/100000)⟩⟩,
   .regular ⟨.polynomial 27,[23],⟨areaIndex (3,4,5),false,(18467/62500)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(299177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[129, 140, 165, 168, 72, 158, 5],⟨areaIndex (1,7,8),true,(110383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[126, 19, 159, 20, 177, 25, 115],⟨areaIndex (0,4,7),true,(45713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[126, 151, 7, 21, 22, 65, 134],⟨areaIndex (7,8,9),true,(8139/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[125, 31, 158, 161, 34, 171, 26],⟨areaIndex (0,7,8),true,(67141/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(67141/500000)⟩, ⟨areaIndex (7,8,9),true,(8139/62500)⟩, ⟨areaIndex (0,4,7),true,(45713/250000)⟩,
   ⟨areaIndex (1,7,8),true,(110383/1000000)⟩, ⟨areaIndex (2,3,4),false,(299177/500000)⟩, ⟨areaIndex (3,4,5),false,(18467/62500)⟩,
   ⟨areaIndex (1,2,5),true,(40573/100000)⟩, ⟨areaIndex (3,5,9),true,(37593/100000)⟩, ⟨areaIndex (2,4,5),true,(200823/500000)⟩,
   ⟨areaIndex (1,4,7),true,(239887/1000000)⟩, ⟨areaIndex (1,2,4),true,(457131/1000000)⟩, ⟨areaIndex (1,2,3),true,(40573/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[92, 142, 31, 15, 182, 181, 179],⟨areaIndex (0,1,8),true,(123559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[123, 20, 153, 154, 11, 7],⟨areaIndex (1,2,7),true,(137097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[124, 21, 154, 155, 6, 7],⟨areaIndex (3,4,7),false,(11379/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[125, 22, 155, 156, 158, 146, 10],⟨areaIndex (3,7,9),true,(83753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[24, 140, 143, 148, 33, 12, 154],⟨areaIndex (2,5,8),true,(356433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[25, 141, 144, 149, 27, 158, 153],⟨areaIndex (2,7,8),true,(52491/500000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 146],⟨areaIndex (2,3,5),true,(11013/15625)⟩⟩, .regular ⟨.polynomial 0,[182, 9, 160],⟨areaIndex (0,2,4),true,(92213/250000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 175, 26],⟨areaIndex (0,4,9),true,(106633/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 176, 10],⟨areaIndex (0,8,9),true,(178753/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 19, 163],⟨areaIndex (1,2,4),true,(14687/31250)⟩⟩, .regular ⟨.polynomial 32,[173, 170, 7],⟨areaIndex (1,3,9),true,(176753/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(176753/500000)⟩, ⟨areaIndex (1,2,4),true,(14687/31250)⟩, ⟨areaIndex (0,8,9),true,(178753/500000)⟩,
   ⟨areaIndex (0,4,9),true,(106633/250000)⟩, ⟨areaIndex (0,2,4),true,(92213/250000)⟩, ⟨areaIndex (2,3,5),true,(11013/15625)⟩,
   ⟨areaIndex (2,7,8),true,(52491/500000)⟩, ⟨areaIndex (2,5,8),true,(356433/1000000)⟩, ⟨areaIndex (3,7,9),true,(83753/500000)⟩,
   ⟨areaIndex (3,4,7),false,(11379/25000)⟩, ⟨areaIndex (1,2,7),true,(137097/1000000)⟩, ⟨areaIndex (0,1,8),true,(123559/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[15, 171, 13],⟨areaIndex (1,8,9),true,(333607/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 165, 19, 166, 135],⟨areaIndex (1,2,7),true,(139139/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[171, 166, 7, 167, 136],⟨areaIndex (2,3,7),true,(1423/8000)⟩⟩, .regular ⟨.polynomial 35,[172, 165, 170, 23, 107],⟨areaIndex (2,4,9),true,(168741/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 110, 171, 162, 9],⟨areaIndex (3,4,9),false,(131191/200000)⟩⟩, .regular ⟨.polynomial 45,[196, 10, 29, 23, 144],⟨areaIndex (0,2,5),true,(44591/200000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 180, 170, 182, 171, 181, 147],⟨areaIndex (4,5,7),true,(107951/500000)⟩⟩, .regular ⟨.polynomial 38,[172, 7, 167, 183, 3, 181, 148],⟨areaIndex (4,7,9),true,(2357/15625)⟩⟩,
   .regular ⟨.polynomial 39,[32, 34, 162, 12, 192, 28, 24],⟨areaIndex (0,5,8),true,(100537/500000)⟩⟩, .regular ⟨.polynomial 46,[157, 33, 11, 167, 12, 163, 115],⟨areaIndex (0,4,8),true,(17229/125000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 162, 174, 166, 175, 164, 138],⟨areaIndex (2,3,8),true,(136859/1000000)⟩⟩, .regular ⟨.polynomial 12,[16, 159, 173, 167, 178, 161, 117],⟨areaIndex (2,4,8),true,(127227/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(127227/1000000)⟩, ⟨areaIndex (2,3,8),true,(136859/1000000)⟩, ⟨areaIndex (0,4,8),true,(17229/125000)⟩,
   ⟨areaIndex (0,5,8),true,(100537/500000)⟩, ⟨areaIndex (4,7,9),true,(2357/15625)⟩, ⟨areaIndex (4,5,7),true,(107951/500000)⟩,
   ⟨areaIndex (0,2,5),true,(44591/200000)⟩, ⟨areaIndex (3,4,9),false,(131191/200000)⟩, ⟨areaIndex (2,4,9),true,(168741/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1423/8000)⟩, ⟨areaIndex (1,2,7),true,(139139/1000000)⟩, ⟨areaIndex (1,8,9),true,(333607/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[170, 91, 32, 163, 17, 160, 28],⟨areaIndex (5,8,9),true,(190881/1000000)⟩⟩, .regular ⟨.polynomial 47,[197, 3, 169],⟨areaIndex (0,3,4),true,(40479/125000)⟩⟩,
   .regular ⟨.polynomial 15,[198, 5, 168],⟨areaIndex (0,3,5),true,(193537/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 189, 12],⟨areaIndex (1,2,3),true,(205007/500000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 37, 181],⟨areaIndex (1,2,4),true,(236013/500000)⟩⟩, .regular ⟨.polynomial 41,[193, 191, 26],⟨areaIndex (1,4,7),true,(60319/250000)⟩⟩,
   .regular ⟨.polynomial 21,[183, 182, 11],⟨areaIndex (2,4,5),true,(200951/500000)⟩⟩, .regular ⟨.polynomial 24,[173, 170, 6],⟨areaIndex (3,5,9),true,(376881/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(205007/500000)⟩⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (3,4,5),false,(4612/15625)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(299049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[168, 179, 13, 207, 111, 197, 5],⟨areaIndex (1,7,8),true,(110539/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(110539/1000000)⟩, ⟨areaIndex (2,3,4),false,(299049/500000)⟩, ⟨areaIndex (3,4,5),false,(4612/15625)⟩,
   ⟨areaIndex (1,2,5),true,(205007/500000)⟩, ⟨areaIndex (3,5,9),true,(376881/1000000)⟩, ⟨areaIndex (2,4,5),true,(200951/500000)⟩,
   ⟨areaIndex (1,4,7),true,(60319/250000)⟩, ⟨areaIndex (1,2,4),true,(236013/500000)⟩, ⟨areaIndex (1,2,3),true,(205007/500000)⟩,
   ⟨areaIndex (0,3,5),true,(193537/500000)⟩, ⟨areaIndex (0,3,4),true,(40479/125000)⟩, ⟨areaIndex (5,8,9),true,(190881/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[165, 21, 198, 22, 216, 28, 10],⟨areaIndex (0,4,7),true,(184693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[165, 190, 7, 23, 24, 104, 173],⟨areaIndex (7,8,9),true,(26149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[164, 34, 197, 200, 37, 210, 28],⟨areaIndex (0,7,8),true,(8451/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[131, 181, 34, 16, 221, 220, 218],⟨areaIndex (0,1,8),true,(123751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[162, 21, 192, 193, 32, 22],⟨areaIndex (0,2,7),true,(9403/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[163, 22, 193, 194, 12, 8],⟨areaIndex (1,2,7),true,(8759/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[164, 23, 194, 195, 7, 8],⟨areaIndex (3,4,7),false,(454937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[165, 24, 195, 196, 198, 186, 11],⟨areaIndex (3,7,9),true,(83829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[27, 180, 183, 188, 37, 13, 194],⟨areaIndex (2,5,8),true,(178399/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[28, 181, 184, 189, 30, 198, 193],⟨areaIndex (2,7,8),true,(105033/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 186],⟨areaIndex (2,3,5),true,(704883/1000000)⟩⟩, .regular ⟨.polynomial 0,[6, 10, 200],⟨areaIndex (0,2,4),true,(371723/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(371723/1000000)⟩, ⟨areaIndex (2,3,5),true,(704883/1000000)⟩, ⟨areaIndex (2,7,8),true,(105033/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(178399/500000)⟩, ⟨areaIndex (3,7,9),true,(83829/500000)⟩, ⟨areaIndex (3,4,7),false,(454937/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8759/62500)⟩, ⟨areaIndex (0,2,7),true,(9403/100000)⟩, ⟨areaIndex (0,1,8),true,(123751/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(8451/62500)⟩, ⟨areaIndex (7,8,9),true,(26149/200000)⟩, ⟨areaIndex (0,4,7),true,(184693/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 2,[11, 215, 28],⟨areaIndex (0,4,9),true,(428541/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 216, 11],⟨areaIndex (0,8,9),true,(358961/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 20, 203],⟨areaIndex (1,2,4),true,(23721/50000)⟩⟩, .regular ⟨.polynomial 32,[213, 210, 7],⟨areaIndex (1,3,9),true,(176829/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 211, 14],⟨areaIndex (1,8,9),true,(83571/250000)⟩⟩, .regular ⟨.polynomial 48,[5, 205, 35, 206, 175],⟨areaIndex (0,2,7),true,(47243/500000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 206, 21, 207, 176],⟨areaIndex (1,2,7),true,(5621/40000)⟩⟩, .regular ⟨.polynomial 4,[212, 207, 8, 208, 177],⟨areaIndex (2,3,7),true,(44471/250000)⟩⟩,
   .regular ⟨.polynomial 35,[213, 206, 211, 25, 148],⟨areaIndex (2,4,9),true,(168767/1000000)⟩⟩, .regular ⟨.polynomial 36,[22, 151, 212, 203, 10],⟨areaIndex (3,4,9),false,(655621/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[237, 11, 31, 25, 185],⟨areaIndex (0,2,5),true,(113243/500000)⟩⟩, .regular ⟨.polynomial 8,[28, 221, 211, 223, 212, 222, 188],⟨areaIndex (4,5,7),true,(3374/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3374/15625)⟩, ⟨areaIndex (0,2,5),true,(113243/500000)⟩, ⟨areaIndex (3,4,9),false,(655621/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(168767/1000000)⟩, ⟨areaIndex (2,3,7),true,(44471/250000)⟩, ⟨areaIndex (1,2,7),true,(5621/40000)⟩,
   ⟨areaIndex (0,2,7),true,(47243/500000)⟩, ⟨areaIndex (1,8,9),true,(83571/250000)⟩, ⟨areaIndex (1,3,9),true,(176829/500000)⟩,
   ⟨areaIndex (1,2,4),true,(23721/50000)⟩, ⟨areaIndex (0,8,9),true,(358961/1000000)⟩, ⟨areaIndex (0,4,9),true,(428541/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[213, 8, 208, 224, 3, 222, 189],⟨areaIndex (4,7,9),true,(150871/1000000)⟩⟩, .regular ⟨.polynomial 39,[34, 37, 203, 13, 233, 30, 26],⟨areaIndex (0,5,8),true,(202631/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[198, 35, 12, 208, 13, 204, 156],⟨areaIndex (0,4,8),true,(5551/40000)⟩⟩, .regular ⟨.polynomial 44,[32, 203, 215, 207, 216, 205, 179],⟨areaIndex (2,3,8),true,(136919/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 200, 214, 208, 219, 202, 158],⟨areaIndex (2,4,8),true,(127233/1000000)⟩⟩, .regular ⟨.polynomial 13,[211, 132, 34, 204, 18, 201, 30],⟨areaIndex (5,8,9),true,(191011/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 29, 219],⟨areaIndex (0,2,4),true,(372179/1000000)⟩⟩, .regular ⟨.polynomial 47,[239, 4, 211],⟨areaIndex (0,3,4),true,(12991/40000)⟩⟩,
   .regular ⟨.polynomial 15,[240, 6, 210],⟨areaIndex (0,3,5),true,(388631/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 231, 13],⟨areaIndex (1,2,3),true,(411409/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 40, 223],⟨areaIndex (1,2,4),true,(474801/1000000)⟩⟩, .regular ⟨.polynomial 41,[235, 233, 28],⟨areaIndex (1,4,7),true,(241499/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(241499/1000000)⟩, ⟨areaIndex (1,2,4),true,(474801/1000000)⟩, ⟨areaIndex (1,2,3),true,(411409/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(388631/1000000)⟩, ⟨areaIndex (0,3,4),true,(12991/40000)⟩, ⟨areaIndex (0,2,4),true,(372179/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(191011/1000000)⟩, ⟨areaIndex (2,4,8),true,(127233/1000000)⟩, ⟨areaIndex (2,3,8),true,(136919/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(5551/40000)⟩, ⟨areaIndex (0,5,8),true,(202631/1000000)⟩, ⟨areaIndex (4,7,9),true,(150871/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[225, 224, 12],⟨areaIndex (2,4,5),true,(25121/62500)⟩⟩, .regular ⟨.polynomial 24,[215, 212, 7],⟨areaIndex (3,5,9),true,(377011/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(411409/1000000)⟩⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (3,4,5),false,(295117/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(37379/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[210, 221, 14, 249, 153, 239, 5],⟨areaIndex (1,7,8),true,(27641/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[207, 22, 240, 23, 258, 11, 10],⟨areaIndex (0,4,7),true,(37153/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[207, 232, 7, 24, 26, 146, 215],⟨areaIndex (7,8,9),true,(65417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[206, 36, 239, 242, 40, 252, 30],⟨areaIndex (0,7,8),true,(135461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[173, 223, 36, 17, 263, 262, 260],⟨areaIndex (0,1,8),true,(61891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[204, 22, 234, 235, 15, 23],⟨areaIndex (0,2,7),true,(1189/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[205, 23, 235, 236, 12, 8],⟨areaIndex (1,2,7),true,(140807/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(140807/1000000)⟩, ⟨areaIndex (0,2,7),true,(1189/12500)⟩, ⟨areaIndex (0,1,8),true,(61891/500000)⟩,
   ⟨areaIndex (0,7,8),true,(135461/1000000)⟩, ⟨areaIndex (7,8,9),true,(65417/500000)⟩, ⟨areaIndex (0,4,7),true,(37153/200000)⟩,
   ⟨areaIndex (1,7,8),true,(27641/250000)⟩, ⟨areaIndex (2,3,4),false,(37379/62500)⟩, ⟨areaIndex (3,4,5),false,(295117/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(411409/1000000)⟩, ⟨areaIndex (3,5,9),true,(377011/1000000)⟩, ⟨areaIndex (2,4,5),true,(25121/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[206, 24, 236, 237, 7, 8],⟨areaIndex (3,4,7),false,(90981/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[207, 25, 237, 238, 240, 228, 11],⟨areaIndex (3,7,9),true,(83839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[28, 222, 225, 230, 39, 13, 236],⟨areaIndex (2,5,8),true,(7137/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 223, 226, 231, 31, 240, 235],⟨areaIndex (2,7,8),true,(1313/12500)⟩⟩,
   .regular ⟨.polynomial 29,[0, 228],⟨areaIndex (2,3,5),true,(70489/100000)⟩⟩, .regular ⟨.polynomial 0,[6, 10, 242],⟨areaIndex (0,2,4),true,(74777/200000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 257, 29],⟨areaIndex (0,4,9),true,(107409/250000)⟩⟩, .regular ⟨.polynomial 31,[10, 258, 11],⟨areaIndex (0,8,9),true,(71859/200000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 20, 245],⟨areaIndex (1,2,4),true,(237653/500000)⟩⟩, .regular ⟨.polynomial 32,[255, 252, 7],⟨areaIndex (1,3,9),true,(176839/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 253, 14],⟨areaIndex (1,8,9),true,(167199/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 247, 36, 248, 217],⟨areaIndex (0,2,7),true,(95391/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(95391/1000000)⟩, ⟨areaIndex (1,8,9),true,(167199/500000)⟩, ⟨areaIndex (1,3,9),true,(176839/500000)⟩,
   ⟨areaIndex (1,2,4),true,(237653/500000)⟩, ⟨areaIndex (0,8,9),true,(71859/200000)⟩, ⟨areaIndex (0,4,9),true,(107409/250000)⟩,
   ⟨areaIndex (0,2,4),true,(74777/200000)⟩, ⟨areaIndex (2,3,5),true,(70489/100000)⟩, ⟨areaIndex (2,7,8),true,(1313/12500)⟩,
   ⟨areaIndex (2,5,8),true,(7137/20000)⟩, ⟨areaIndex (3,7,9),true,(83839/500000)⟩, ⟨areaIndex (3,4,7),false,(90981/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[3, 248, 21, 249, 218],⟨areaIndex (1,2,7),true,(140887/1000000)⟩⟩, .regular ⟨.polynomial 4,[254, 249, 8, 250, 219],⟨areaIndex (2,3,7),true,(35577/200000)⟩⟩,
   .regular ⟨.polynomial 35,[255, 248, 253, 25, 190],⟨areaIndex (2,4,9),true,(168771/1000000)⟩⟩, .regular ⟨.polynomial 36,[22, 193, 254, 245, 10],⟨areaIndex (3,4,9),false,(655577/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[279, 11, 31, 25, 227],⟨areaIndex (0,2,5),true,(227679/1000000)⟩⟩, .regular ⟨.polynomial 8,[28, 263, 253, 265, 254, 264, 230],⟨areaIndex (4,5,7),true,(215941/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[255, 8, 250, 266, 3, 264, 231],⟨areaIndex (4,7,9),true,(1207/8000)⟩⟩, .regular ⟨.polynomial 39,[34, 38, 245, 13, 275, 30, 26],⟨areaIndex (0,5,8),true,(203319/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[240, 35, 12, 250, 13, 246, 198],⟨areaIndex (0,4,8),true,(17391/125000)⟩⟩, .regular ⟨.polynomial 44,[32, 245, 257, 249, 258, 247, 221],⟨areaIndex (2,3,8),true,(136927/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 242, 256, 250, 261, 244, 200],⟨areaIndex (2,4,8),true,(63617/500000)⟩⟩, .regular ⟨.polynomial 13,[253, 174, 34, 246, 18, 243, 30],⟨areaIndex (5,8,9),true,(47757/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(47757/250000)⟩, ⟨areaIndex (2,4,8),true,(63617/500000)⟩, ⟨areaIndex (2,3,8),true,(136927/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(17391/125000)⟩, ⟨areaIndex (0,5,8),true,(203319/1000000)⟩, ⟨areaIndex (4,7,9),true,(1207/8000)⟩,
   ⟨areaIndex (4,5,7),true,(215941/1000000)⟩, ⟨areaIndex (0,2,5),true,(227679/1000000)⟩, ⟨areaIndex (3,4,9),false,(655577/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(168771/1000000)⟩, ⟨areaIndex (2,3,7),true,(35577/200000)⟩, ⟨areaIndex (1,2,7),true,(140887/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[12, 29, 261],⟨areaIndex (0,2,4),true,(93539/250000)⟩⟩, .regular ⟨.polynomial 47,[281, 4, 253],⟨areaIndex (0,3,4),true,(40641/125000)⟩⟩,
   .regular ⟨.polynomial 15,[282, 6, 252],⟨areaIndex (0,3,5),true,(389319/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 273, 13],⟨areaIndex (1,2,3),true,(102943/250000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 40, 265],⟨areaIndex (1,2,4),true,(237693/500000)⟩⟩, .regular ⟨.polynomial 41,[277, 275, 28],⟨areaIndex (1,4,7),true,(241531/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[267, 266, 12],⟨areaIndex (2,4,5),true,(401941/1000000)⟩⟩, .regular ⟨.polynomial 24,[257, 254, 7],⟨areaIndex (3,5,9),true,(94257/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(102943/250000)⟩⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (3,4,5),false,(29511/100000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(598059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[252, 263, 14, 291, 195, 281, 5],⟨areaIndex (1,7,8),true,(13821/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(13821/125000)⟩, ⟨areaIndex (2,3,4),false,(598059/1000000)⟩, ⟨areaIndex (3,4,5),false,(29511/100000)⟩,
   ⟨areaIndex (1,2,5),true,(102943/250000)⟩, ⟨areaIndex (3,5,9),true,(94257/250000)⟩, ⟨areaIndex (2,4,5),true,(401941/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(241531/1000000)⟩, ⟨areaIndex (1,2,4),true,(237693/500000)⟩, ⟨areaIndex (1,2,3),true,(102943/250000)⟩,
   ⟨areaIndex (0,3,5),true,(389319/1000000)⟩, ⟨areaIndex (0,3,4),true,(40641/125000)⟩, ⟨areaIndex (0,2,4),true,(93539/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[249, 22, 282, 23, 300, 11, 10],⟨areaIndex (0,4,7),true,(23277/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[249, 274, 7, 24, 26, 188, 257],⟨areaIndex (7,8,9),true,(130849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[248, 36, 281, 284, 40, 294, 30],⟨areaIndex (0,7,8),true,(135513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[215, 265, 36, 17, 305, 304, 302],⟨areaIndex (0,1,8),true,(123787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[246, 22, 276, 277, 15, 23],⟨areaIndex (0,2,7),true,(95623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[247, 23, 277, 278, 12, 8],⟨areaIndex (1,2,7),true,(70479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[248, 24, 278, 279, 7, 8],⟨areaIndex (3,4,7),false,(454901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[249, 25, 279, 280, 282, 270, 11],⟨areaIndex (3,7,9),true,(167681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[28, 264, 267, 272, 30, 281, 276],⟨areaIndex (2,7,8),true,(105041/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 269],⟨areaIndex (2,3,5),true,(704891/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 9, 283],⟨areaIndex (0,2,4),true,(374839/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 298, 28],⟨areaIndex (0,4,9),true,(430091/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(430091/1000000)⟩, ⟨areaIndex (0,2,4),true,(374839/1000000)⟩, ⟨areaIndex (2,3,5),true,(704891/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(105041/1000000)⟩, ⟨areaIndex (3,7,9),true,(167681/1000000)⟩, ⟨areaIndex (3,4,7),false,(454901/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(70479/500000)⟩, ⟨areaIndex (0,2,7),true,(95623/1000000)⟩, ⟨areaIndex (0,1,8),true,(123787/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(135513/1000000)⟩, ⟨areaIndex (7,8,9),true,(130849/1000000)⟩, ⟨areaIndex (0,4,7),true,(23277/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[9, 299, 10],⟨areaIndex (0,8,9),true,(179681/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 19, 286],⟨areaIndex (1,2,4),true,(475489/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[296, 293, 6],⟨areaIndex (1,3,9),true,(353681/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 294, 13],⟨areaIndex (1,8,9),true,(334417/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 288, 35, 289, 258],⟨areaIndex (0,2,7),true,(23933/250000)⟩⟩, .regular ⟨.polynomial 43,[3, 289, 20, 290, 259],⟨areaIndex (1,2,7),true,(70487/500000)⟩⟩,
   .regular ⟨.polynomial 45,[317, 8, 27, 21, 265],⟨areaIndex (0,2,5),true,(228107/1000000)⟩⟩, .regular ⟨.polynomial 8,[24, 301, 291, 303, 292, 302, 268],⟨areaIndex (4,5,7),true,(107971/500000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 33, 282, 9, 312, 25, 21],⟨areaIndex (0,5,8),true,(203617/1000000)⟩⟩, .regular ⟨.polynomial 46,[277, 30, 8, 287, 9, 283, 235],⟨areaIndex (0,4,8),true,(139271/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 21, 295],⟨areaIndex (0,2,4),true,(93737/250000)⟩⟩, .regular ⟨.polynomial 47,[315, 1, 287],⟨areaIndex (0,3,4),true,(325271/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(325271/1000000)⟩, ⟨areaIndex (0,2,4),true,(93737/250000)⟩, ⟨areaIndex (0,4,8),true,(139271/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(203617/1000000)⟩, ⟨areaIndex (4,5,7),true,(107971/500000)⟩, ⟨areaIndex (0,2,5),true,(228107/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(70487/500000)⟩, ⟨areaIndex (0,2,7),true,(23933/250000)⟩, ⟨areaIndex (1,8,9),true,(334417/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(353681/1000000)⟩, ⟨areaIndex (1,2,4),true,(475489/1000000)⟩, ⟨areaIndex (0,8,9),true,(179681/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[316, 3, 286],⟨areaIndex (0,3,5),true,(389617/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 307, 47],⟨areaIndex (1,2,3),true,(411859/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 32, 299],⟨areaIndex (1,2,4),true,(95101/200000)⟩⟩, .regular ⟨.polynomial 41,[311, 309, 20],⟨areaIndex (1,4,7),true,(48307/200000)⟩⟩,
   .regular ⟨.polynomial 21,[301, 300, 8],⟨areaIndex (2,4,5),true,(200971/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(411859/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20],⟨areaIndex (3,4,5),false,(295109/1000000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(299029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[281, 54, 314, 14, 332, 9, 8],⟨areaIndex (0,4,7),true,(186379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[281, 306, 5, 15, 17, 220, 289],⟨areaIndex (7,8,9),true,(32713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[280, 26, 313, 316, 30, 326, 21],⟨areaIndex (0,7,8),true,(135523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[277, 15, 307, 308, 12, 16],⟨areaIndex (0,2,7),true,(95817/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(95817/1000000)⟩, ⟨areaIndex (0,7,8),true,(135523/1000000)⟩, ⟨areaIndex (7,8,9),true,(32713/250000)⟩,
   ⟨areaIndex (0,4,7),true,(186379/1000000)⟩, ⟨areaIndex (2,3,4),false,(299029/500000)⟩, ⟨areaIndex (3,4,5),false,(295109/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(411859/1000000)⟩, ⟨areaIndex (2,4,5),true,(200971/500000)⟩, ⟨areaIndex (1,4,7),true,(48307/200000)⟩,
   ⟨areaIndex (1,2,4),true,(95101/200000)⟩, ⟨areaIndex (1,2,3),true,(411859/1000000)⟩, ⟨areaIndex (0,3,5),true,(389617/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[278, 16, 308, 309, 9, 6],⟨areaIndex (1,2,7),true,(14099/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[279, 17, 309, 310, 5, 6],⟨areaIndex (3,4,7),false,(4549/10000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 5, 311],⟨areaIndex (0,2,4),true,(93799/250000)⟩⟩, .regular ⟨.polynomial 2,[6, 326, 56],⟨areaIndex (0,4,9),true,(215127/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 327, 6],⟨areaIndex (0,8,9),true,(23/64)⟩⟩, .regular ⟨.polynomial 42,[4, 13, 314],⟨areaIndex (1,2,4),true,(19021/40000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 314, 23, 315, 284],⟨areaIndex (0,2,7),true,(95857/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 315, 13, 316, 285],⟨areaIndex (1,2,7),true,(140993/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[343, 34, 19, 14, 291],⟨areaIndex (0,2,5),true,(45653/200000)⟩⟩, .regular ⟨.polynomial 39,[20, 58, 307, 6, 337, 16, 13],⟨areaIndex (0,5,8),true,(25467/125000)⟩⟩,
   .regular ⟨.polynomial 46,[302, 21, 5, 312, 6, 308, 260],⟨areaIndex (0,4,8),true,(139327/1000000)⟩⟩, .regular ⟨.polynomial 49,[4, 14, 320],⟨areaIndex (0,2,4),true,(93809/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(93809/250000)⟩, ⟨areaIndex (0,4,8),true,(139327/1000000)⟩, ⟨areaIndex (0,5,8),true,(25467/125000)⟩,
   ⟨areaIndex (0,2,5),true,(45653/200000)⟩, ⟨areaIndex (1,2,7),true,(140993/1000000)⟩, ⟨areaIndex (0,2,7),true,(95857/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(19021/40000)⟩, ⟨areaIndex (0,8,9),true,(23/64)⟩, ⟨areaIndex (0,4,9),true,(215127/500000)⟩,
   ⟨areaIndex (0,2,4),true,(93799/250000)⟩, ⟨areaIndex (3,4,7),false,(4549/10000)⟩, ⟨areaIndex (1,2,7),true,(14099/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 47,[340, 1, 312],⟨areaIndex (0,3,4),true,(325327/1000000)⟩⟩, .regular ⟨.polynomial 15,[341, 3, 311],⟨areaIndex (0,3,5),true,(48717/125000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 332, 72],⟨areaIndex (1,2,3),true,(205939/500000)⟩⟩, .regular ⟨.polynomial 19,[7, 23, 324],⟨areaIndex (1,2,4),true,(59441/125000)⟩⟩,
   .regular ⟨.polynomial 41,[336, 334, 14],⟨areaIndex (1,4,7),true,(3774/15625)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(205939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[303, 76, 336, 10, 354, 6, 5],⟨areaIndex (0,4,7),true,(37287/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[301, 47, 334, 337, 51, 347, 14],⟨areaIndex (0,7,8),true,(5421/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[298, 36, 328, 329, 8, 11],⟨areaIndex (0,2,7),true,(5993/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[299, 37, 329, 330, 5, 3],⟨areaIndex (1,2,7),true,(140997/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 3, 331],⟨areaIndex (0,2,4),true,(375323/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 346, 76],⟨areaIndex (0,4,9),true,(43031/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(43031/100000)⟩, ⟨areaIndex (0,2,4),true,(375323/1000000)⟩, ⟨areaIndex (1,2,7),true,(140997/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(5993/62500)⟩, ⟨areaIndex (0,7,8),true,(5421/40000)⟩, ⟨areaIndex (0,4,7),true,(37287/200000)⟩,
   ⟨areaIndex (1,2,5),true,(205939/500000)⟩, ⟨areaIndex (1,4,7),true,(3774/15625)⟩, ⟨areaIndex (1,2,4),true,(59441/125000)⟩,
   ⟨areaIndex (1,2,3),true,(205939/500000)⟩, ⟨areaIndex (0,3,5),true,(48717/125000)⟩, ⟨areaIndex (0,3,4),true,(325327/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[4, 347, 26],⟨areaIndex (0,8,9),true,(359377/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 8, 334],⟨areaIndex (1,2,4),true,(475533/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 334, 17, 335, 304],⟨areaIndex (0,2,7),true,(47951/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 335, 9, 336, 305],⟨areaIndex (1,2,7),true,(70499/500000)⟩⟩,
   .regular ⟨.polynomial 45,[363, 54, 14, 10, 311],⟨areaIndex (0,2,5),true,(114161/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 78, 327, 6, 357, 36, 33],⟨areaIndex (0,5,8),true,(203781/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[322, 16, 5, 332, 6, 328, 280],⟨areaIndex (0,4,8),true,(34837/250000)⟩⟩, .regular ⟨.polynomial 49,[4, 12, 340],⟨areaIndex (0,2,4),true,(375337/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[360, 1, 332],⟨areaIndex (0,3,4),true,(81337/250000)⟩⟩, .regular ⟨.polynomial 15,[361, 3, 331],⟨areaIndex (0,3,5),true,(389781/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 352, 92],⟨areaIndex (1,2,3),true,(411883/1000000)⟩⟩, .regular ⟨.polynomial 19,[7, 18, 344],⟨areaIndex (1,2,4),true,(237767/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(237767/500000)⟩, ⟨areaIndex (1,2,3),true,(411883/1000000)⟩, ⟨areaIndex (0,3,5),true,(389781/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(81337/250000)⟩, ⟨areaIndex (0,2,4),true,(375337/1000000)⟩, ⟨areaIndex (0,4,8),true,(34837/250000)⟩,
   ⟨areaIndex (0,5,8),true,(203781/1000000)⟩, ⟨areaIndex (0,2,5),true,(114161/500000)⟩, ⟨areaIndex (1,2,7),true,(70499/500000)⟩,
   ⟨areaIndex (0,2,7),true,(47951/500000)⟩, ⟨areaIndex (1,2,4),true,(475533/1000000)⟩, ⟨areaIndex (0,8,9),true,(359377/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[1],⟨areaIndex (1,2,5),true,(411883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[322, 95, 355, 9, 373, 5, 4],⟨areaIndex (0,4,7),true,(93227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[316, 54, 346, 347, 6, 9],⟨areaIndex (0,2,7),true,(95913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[317, 55, 347, 348, 3, 2],⟨areaIndex (1,2,7),true,(140999/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[1, 2, 349],⟨areaIndex (0,2,4),true,(375367/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 359, 99],⟨areaIndex (1,2,3),true,(102971/250000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 25, 351],⟨areaIndex (1,2,4),true,(95107/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 92, 341, 2, 371, 50, 47],⟨areaIndex (0,5,8),true,(101899/500000)⟩⟩,
   .regular ⟨.polynomial 15,[372, 0, 342],⟨areaIndex (0,3,5),true,(194899/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(194899/500000)⟩, ⟨areaIndex (0,5,8),true,(101899/500000)⟩, ⟨areaIndex (1,2,4),true,(95107/200000)⟩,
   ⟨areaIndex (1,2,3),true,(102971/250000)⟩, ⟨areaIndex (0,2,4),true,(375367/1000000)⟩, ⟨areaIndex (1,2,7),true,(140999/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(95913/1000000)⟩, ⟨areaIndex (0,4,7),true,(93227/500000)⟩, ⟨areaIndex (1,2,5),true,(411883/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(194899/500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(102971/250000)⟩, ⟨areaIndex (1,2,4),true,(95107/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(353681/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(200971/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphlStage0
