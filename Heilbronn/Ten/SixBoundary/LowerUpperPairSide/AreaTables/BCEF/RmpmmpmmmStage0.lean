module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(145543/250000)), ((21139/200000),(291353/1000000)), ((451079/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(291353/1000000)), ((606427/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((338687/1000000),(102997/125000)), ((119863/1000000),(594481/1000000)), ((495121/1000000),(907/1000)), ((113351/250000),(13368/15625)), ((624263/1000000),(1)), ((119863/1000000),(722937/1000000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(133833720273/250000000000)⟩, ⟨areaIndex (3,8,9),false,(397408941423/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(822080541/1000000000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(196839817599/500000000000)⟩, ⟨areaIndex (2,3,9),false,(432076029177/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(958049653/1000000000)⟩, ⟨areaIndex (2,3,4),false,(26943259/31250000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(291353/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(256430555361/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,4),false,(291353/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(169202903071/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(236808057209/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(33291/100000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(303160182401/500000000000)⟩, ⟨areaIndex (1,3,4),true,(708647/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(80797096929/250000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(7812690811/31250000000)⟩,
   ⟨areaIndex (0,2,3),true,(169588353821/500000000000)⟩, ⟨areaIndex (0,1,8),true,(47300152209/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (133833720273/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (397408941423/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (822080541/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (196839817599/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (432076029177/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (958049653/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (26943259/31250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (291353/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (256430555361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (291353/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (169202903071/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (236808057209/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (33291/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303160182401/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (708647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (80797096929/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7812690811/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (169588353821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (47300152209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 2 3 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 2 4 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 4 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 0 2 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 8 4 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 1 2 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 1 3 4 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 2 3 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 9 0 1 4 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,2,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (4,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (5,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((-1),[(4,5,7),(2,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(2,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,2,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 2 3 5 7 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 5 0 2 3 4

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 8 1 2 3 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,4,5,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,3,4,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,4,5,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (3,5,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (1,2,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,1,2,3,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 3 8 0 1 2 5

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 3 8 1 2 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 40, 30],⟨areaIndex (2,4,8),false,(135237/200000)⟩⟩, .regular ⟨.polynomial 1,[3, 26, 22],⟨areaIndex (3,5,7),false,(636081/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 30, 26],⟨areaIndex (5,8,9),false,(636081/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 25, 24],⟨areaIndex (4,5,7),false,(69867/200000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 59, 70, 66, 21],⟨areaIndex (0,2,5),true,(109487/1000000)⟩⟩, .regular ⟨.polynomial 5,[74, 53, 71, 57, 23],⟨areaIndex (1,2,5),true,(2433/20000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 45, 56, 47, 17],⟨areaIndex (2,5,9),true,(109301/1000000)⟩⟩, .regular ⟨.polynomial 7,[49, 41, 47, 45, 6],⟨areaIndex (2,3,7),true,(108241/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 38, 64, 57, 24],⟨areaIndex (1,3,8),true,(98739/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 36, 14, 13, 15],⟨areaIndex (3,4,9),true,(325177/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 36, 2, 38, 8],⟨areaIndex (2,3,8),true,(117293/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 32, 4, 40, 13],⟨areaIndex (2,5,7),true,(23121/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(23121/200000)⟩, ⟨areaIndex (2,3,8),true,(117293/1000000)⟩, ⟨areaIndex (3,4,9),true,(325177/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(98739/1000000)⟩, ⟨areaIndex (2,3,7),true,(108241/1000000)⟩, ⟨areaIndex (2,5,9),true,(109301/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(2433/20000)⟩, ⟨areaIndex (0,2,5),true,(109487/1000000)⟩, ⟨areaIndex (4,5,7),false,(69867/200000)⟩,
   ⟨areaIndex (5,8,9),false,(636081/1000000)⟩, ⟨areaIndex (3,5,7),false,(636081/1000000)⟩, ⟨areaIndex (2,4,8),false,(135237/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 32, 65, 40, 13],⟨areaIndex (0,5,8),true,(6529/50000)⟩⟩, .regular ⟨.polynomial 13,[63, 40, 57, 52, 23],⟨areaIndex (2,5,9),true,(30743/250000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 35, 58, 36, 14],⟨areaIndex (1,7,9),true,(98973/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 36, 42, 37, 15],⟨areaIndex (3,7,9),true,(88527/500000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 76, 37, 79, 0, 11, 18],⟨areaIndex (0,2,7),true,(93513/1000000)⟩⟩, .regular ⟨.polynomial 17,[55, 8, 51, 66, 54, 64, 28],⟨areaIndex (4,7,8),true,(145581/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 9, 52, 66, 53, 65, 29],⟨areaIndex (5,7,8),true,(27017/200000)⟩⟩, .regular ⟨.polynomial 19,[40, 71, 52, 67, 5, 66, 29],⟨areaIndex (2,5,7),true,(16651/125000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 69, 42, 68, 43, 67, 30],⟨areaIndex (4,5,7),true,(26323/125000)⟩⟩, .regular ⟨.polynomial 21,[83, 49, 58, 79, 82, 53, 27],⟨areaIndex (0,4,8),true,(132601/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 52, 44, 50, 45, 48, 18],⟨areaIndex (3,8,9),true,(7737/62500)⟩⟩, .regular ⟨.polynomial 23,[57, 67, 66, 9, 74, 44, 20],⟨areaIndex (1,2,7),true,(46697/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(46697/500000)⟩, ⟨areaIndex (3,8,9),true,(7737/62500)⟩, ⟨areaIndex (0,4,8),true,(132601/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(26323/125000)⟩, ⟨areaIndex (2,5,7),true,(16651/125000)⟩, ⟨areaIndex (5,7,8),true,(27017/200000)⟩,
   ⟨areaIndex (4,7,8),true,(145581/1000000)⟩, ⟨areaIndex (0,2,7),true,(93513/1000000)⟩, ⟨areaIndex (3,7,9),true,(88527/500000)⟩,
   ⟨areaIndex (1,7,9),true,(98973/1000000)⟩, ⟨areaIndex (2,5,9),true,(30743/250000)⟩, ⟨areaIndex (0,5,8),true,(6529/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 45, 55, 68, 71, 47, 26],⟨areaIndex (1,4,7),true,(96049/500000)⟩⟩, .regular ⟨.polynomial 25,[51, 11, 59, 52, 14, 46, 22],⟨areaIndex (2,3,7),true,(34149/250000)⟩⟩,
   .regular ⟨.polynomial 26,[93, 47, 81, 11, 92, 48, 35],⟨areaIndex (0,7,9),true,(19003/200000)⟩⟩, .regular ⟨.polynomial 27,[10, 81, 61],⟨areaIndex (0,2,8),true,(279513/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[84, 15, 56],⟨areaIndex (0,3,5),true,(15829/50000)⟩⟩, .regular ⟨.polynomial 29,[5, 76, 3],⟨areaIndex (1,2,3),true,(32299/100000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 19, 60],⟨areaIndex (2,4,8),false,(162973/250000)⟩⟩, .regular ⟨.polynomial 31,[0, 65, 13],⟨areaIndex (2,4,7),false,(413311/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[70, 66, 14],⟨areaIndex (2,4,8),true,(331581/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 67, 14],⟨areaIndex (2,5,8),true,(361293/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[64, 60, 16],⟨areaIndex (3,4,7),true,(331581/1000000)⟩⟩, .regular ⟨.polynomial 34,[63, 61, 16],⟨areaIndex (3,5,7),true,(64217/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(64217/200000)⟩, ⟨areaIndex (3,4,7),true,(331581/1000000)⟩, ⟨areaIndex (2,5,8),true,(361293/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(331581/1000000)⟩, ⟨areaIndex (2,4,7),false,(413311/1000000)⟩, ⟨areaIndex (2,4,8),false,(162973/250000)⟩,
   ⟨areaIndex (1,2,3),true,(32299/100000)⟩, ⟨areaIndex (0,3,5),true,(15829/50000)⟩, ⟨areaIndex (0,2,8),true,(279513/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(19003/200000)⟩, ⟨areaIndex (2,3,7),true,(34149/250000)⟩, ⟨areaIndex (1,4,7),true,(96049/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[38, 20, 57],⟨areaIndex (3,5,7),false,(552027/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 59, 58],⟨areaIndex (4,5,9),true,(49573/125000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 59, 57],⟨areaIndex (5,8,9),true,(64217/200000)⟩⟩, .support 38 ⟨areaIndex (4,5,7), areaIndex (2,4,7), areaIndex (2,4,5), (1023/1000)⟩ [18, 7] ⟨areaIndex (2,4,5),true,(1961/15625)⟩,
   .regular ⟨.polynomial 39,[10],⟨areaIndex (1,2,5),true,(32299/100000)⟩⟩, .regular ⟨.polynomial 40,[73],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 40,[83],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 41,[85],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[60, 74, 22, 100, 109, 91, 19],⟨areaIndex (1,7,8),true,(2603/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[60, 73, 32, 101, 107, 52, 5],⟨areaIndex (2,4,8),false,(6403/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[60, 30, 19, 103, 115, 16, 96],⟨areaIndex (1,2,7),true,(60381/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[58, 21, 94, 0, 111, 19, 103],⟨areaIndex (0,7,8),true,(29577/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(29577/250000)⟩, ⟨areaIndex (1,2,7),true,(60381/500000)⟩, ⟨areaIndex (2,4,8),false,(6403/10000)⟩,
   ⟨areaIndex (1,7,8),true,(2603/25000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(32299/100000)⟩, ⟨areaIndex (2,4,5),true,(1961/15625)⟩,
   ⟨areaIndex (5,8,9),true,(64217/200000)⟩, ⟨areaIndex (4,5,9),true,(49573/125000)⟩, ⟨areaIndex (3,5,7),false,(552027/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[55, 78, 15, 37, 110, 107],⟨areaIndex (0,4,8),true,(151259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[56, 79, 16, 38, 44, 20, 104],⟨areaIndex (0,5,8),true,(180763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[57, 80, 17, 39, 6, 7],⟨areaIndex (4,5,8),false,(66093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 15, 31, 25, 120, 119, 117],⟨areaIndex (0,1,7),true,(26123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[10, 80, 18, 41, 10],⟨areaIndex (2,5,8),false,(696707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[7, 35, 87, 91, 9, 2],⟨areaIndex (4,5,7),false,(255509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 35, 88, 34, 93, 81, 31],⟨areaIndex (3,7,9),true,(179111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[18, 36, 81, 83, 82, 0],⟨areaIndex (3,8,9),true,(147093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[58, 77, 1, 20, 26, 15, 106],⟨areaIndex (1,2,7),true,(169127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[59, 18, 1, 85, 59],⟨areaIndex (5,8,9),false,(145497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,4, true⟩,[58, 79, 80, 37, 15, 61],⟨areaIndex (3,4,7),false,(31627/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 78, 80, 40, 54, 31, 119],⟨areaIndex (0,2,7),true,(62719/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(62719/500000)⟩, ⟨areaIndex (3,4,7),false,(31627/62500)⟩, ⟨areaIndex (5,8,9),false,(145497/250000)⟩,
   ⟨areaIndex (1,2,7),true,(169127/1000000)⟩, ⟨areaIndex (3,8,9),true,(147093/1000000)⟩, ⟨areaIndex (3,7,9),true,(179111/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(255509/1000000)⟩, ⟨areaIndex (2,5,8),false,(696707/1000000)⟩, ⟨areaIndex (0,1,7),true,(26123/250000)⟩,
   ⟨areaIndex (4,5,8),false,(66093/250000)⟩, ⟨areaIndex (0,5,8),true,(180763/1000000)⟩, ⟨areaIndex (0,4,8),true,(151259/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[0, 117, 34],⟨areaIndex (0,2,3),true,(177517/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 13, 95],⟨areaIndex (0,2,8),true,(168373/500000)⟩⟩,
   .regular ⟨.polynomial 44,[118, 13, 92],⟨areaIndex (0,3,4),true,(337259/1000000)⟩⟩, .regular ⟨.polynomial 45,[119, 13, 91],⟨areaIndex (0,3,5),true,(366763/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 111, 38],⟨areaIndex (1,2,3),true,(398723/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 25, 24, 107, 23],⟨areaIndex (1,2,4),true,(302311/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 105, 116, 107, 77],⟨areaIndex (2,5,9),true,(68141/500000)⟩⟩, .regular ⟨.polynomial 48,[109, 93, 41, 97, 8],⟨areaIndex (2,3,8),true,(152649/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 30, 114, 104, 76],⟨areaIndex (2,4,5),true,(33407/200000)⟩⟩, .regular ⟨.polynomial 49,[77, 25, 115, 105, 31],⟨areaIndex (1,2,4),false,(615679/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[29, 32, 116, 3, 26],⟨areaIndex (1,5,9),true,(116419/250000)⟩⟩, .regular ⟨.polynomial 51,[36, 92, 35, 93, 17],⟨areaIndex (3,7,9),true,(59389/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(59389/250000)⟩, ⟨areaIndex (1,5,9),true,(116419/250000)⟩, ⟨areaIndex (1,2,4),false,(615679/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(33407/200000)⟩, ⟨areaIndex (2,3,8),true,(152649/1000000)⟩, ⟨areaIndex (2,5,9),true,(68141/500000)⟩,
   ⟨areaIndex (1,2,4),true,(302311/1000000)⟩, ⟨areaIndex (1,2,3),true,(398723/1000000)⟩, ⟨areaIndex (0,3,5),true,(366763/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(337259/1000000)⟩, ⟨areaIndex (0,2,8),true,(168373/500000)⟩, ⟨areaIndex (0,2,3),true,(177517/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[122, 34, 1, 108, 80],⟨areaIndex (2,5,9),true,(4663/25000)⟩⟩, .regular ⟨.polynomial 53,[37, 123, 94, 8, 1, 32, 75],⟨areaIndex (1,2,7),true,(43691/250000)⟩⟩,
   .regular ⟨.polynomial 17,[112, 65, 108, 123, 41, 121, 85],⟨areaIndex (4,7,8),true,(38157/250000)⟩⟩, .regular ⟨.polynomial 18,[55, 66, 109, 123, 41, 122, 86],⟨areaIndex (5,7,8),true,(148617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[97, 11, 109, 124, 3, 123, 86],⟨areaIndex (2,5,7),true,(157421/1000000)⟩⟩, .regular ⟨.polynomial 20,[98, 126, 99, 125, 39, 124, 87],⟨areaIndex (4,5,7),true,(113059/500000)⟩⟩,
   .regular ⟨.polynomial 20,[99, 127, 100, 126, 40, 125, 24],⟨areaIndex (1,3,9),true,(622969/1000000)⟩⟩, .regular ⟨.polynomial 20,[25, 89, 100, 128, 41, 126, 101],⟨areaIndex (1,3,5),false,(414391/500000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 126, 122, 146, 17, 39, 0],⟨areaIndex (0,2,4),true,(63647/250000)⟩⟩, .regular ⟨.polynomial 21,[0, 109, 48, 17, 19, 113, 39],⟨areaIndex (0,4,8),true,(97357/500000)⟩⟩,
   .regular ⟨.polynomial 22,[103, 112, 104, 110, 44, 108, 28],⟨areaIndex (3,8,9),true,(13253/62500)⟩⟩, .regular ⟨.polynomial 24,[132, 104, 48, 12, 130, 45, 85],⟨areaIndex (1,4,7),true,(312859/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(312859/1000000)⟩, ⟨areaIndex (3,8,9),true,(13253/62500)⟩, ⟨areaIndex (0,4,8),true,(97357/500000)⟩,
   ⟨areaIndex (0,2,4),true,(63647/250000)⟩, ⟨areaIndex (1,3,5),false,(414391/500000)⟩, ⟨areaIndex (1,3,9),true,(622969/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(113059/500000)⟩, ⟨areaIndex (2,5,7),true,(157421/1000000)⟩, ⟨areaIndex (5,7,8),true,(148617/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(38157/250000)⟩, ⟨areaIndex (1,2,7),true,(43691/250000)⟩, ⟨areaIndex (2,5,9),true,(4663/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[110, 11, 118, 111, 16, 105, 26],⟨areaIndex (2,3,7),true,(165097/1000000)⟩⟩, .regular ⟨.polynomial 55,[124, 40, 6, 119, 135, 111, 96],⟨areaIndex (7,8,9),true,(13737/125000)⟩⟩,
   .regular ⟨.polynomial 56,[99, 98, 48],⟨areaIndex (0,5,9),false,(46249/62500)⟩⟩, .regular ⟨.polynomial 29,[13, 134, 2],⟨areaIndex (1,2,3),true,(432861/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[137, 9, 91],⟨areaIndex (1,4,9),true,(39851/62500)⟩⟩, .regular ⟨.polynomial 58,[98, 97, 51],⟨areaIndex (1,5,9),false,(394537/500000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 124, 14],⟨areaIndex (2,5,8),true,(199519/500000)⟩⟩, .regular ⟨.polynomial 34,[119, 117, 15],⟨areaIndex (3,5,7),true,(334617/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[120, 94, 9],⟨areaIndex (5,8,9),false,(517033/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 115, 114],⟨areaIndex (4,5,9),true,(206059/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(432861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[111, 125, 13, 151, 43, 142, 11],⟨areaIndex (1,7,8),true,(118961/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(118961/1000000)⟩, ⟨areaIndex (1,2,5),true,(432861/1000000)⟩, ⟨areaIndex (4,5,9),true,(206059/500000)⟩,
   ⟨areaIndex (5,8,9),false,(517033/1000000)⟩, ⟨areaIndex (3,5,7),true,(334617/1000000)⟩, ⟨areaIndex (2,5,8),true,(199519/500000)⟩,
   ⟨areaIndex (1,5,9),false,(394537/500000)⟩, ⟨areaIndex (1,4,9),true,(39851/62500)⟩, ⟨areaIndex (1,2,3),true,(432861/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(46249/62500)⟩, ⟨areaIndex (7,8,9),true,(13737/125000)⟩, ⟨areaIndex (2,3,7),true,(165097/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[54, 124, 5, 28, 146, 106, 6],⟨areaIndex (1,8,9),false,(82647/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[38, 22, 123, 127, 136, 133, 130],⟨areaIndex (2,8,9),true,(127183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[100, 119, 26, 6, 10, 3, 148],⟨areaIndex (1,2,7),true,(229657/1000000)⟩⟩, .regular ⟨.polynomial 60,[125, 13],⟨areaIndex (3,5,9),true,(354873/500000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 147, 15],⟨areaIndex (1,2,3),true,(243877/500000)⟩⟩, .regular ⟨.polynomial 61,[2, 5, 135],⟨areaIndex (1,2,8),true,(220809/500000)⟩⟩,
   .regular ⟨.polynomial 62,[171, 151, 169, 1, 32],⟨areaIndex (0,1,3),true,(23847/125000)⟩⟩, .regular ⟨.polynomial 63,[8, 139, 153, 34, 33],⟨areaIndex (2,5,9),true,(44277/200000)⟩⟩,
   .regular ⟨.polynomial 64,[1, 21, 160, 25, 118],⟨areaIndex (1,3,8),true,(124997/1000000)⟩⟩, .regular ⟨.polynomial 65,[172, 11, 160, 16, 117],⟨areaIndex (1,4,5),true,(1826/15625)⟩⟩,
   .regular ⟨.polynomial 66,[19, 62, 161, 2, 12],⟨areaIndex (0,2,5),false,(124871/250000)⟩⟩, .regular ⟨.polynomial 50,[12, 13, 1, 3, 63],⟨areaIndex (1,5,9),true,(333761/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(333761/500000)⟩, ⟨areaIndex (0,2,5),false,(124871/250000)⟩, ⟨areaIndex (1,4,5),true,(1826/15625)⟩,
   ⟨areaIndex (1,3,8),true,(124997/1000000)⟩, ⟨areaIndex (2,5,9),true,(44277/200000)⟩, ⟨areaIndex (0,1,3),true,(23847/125000)⟩,
   ⟨areaIndex (1,2,8),true,(220809/500000)⟩, ⟨areaIndex (1,2,3),true,(243877/500000)⟩, ⟨areaIndex (3,5,9),true,(354873/500000)⟩,
   ⟨areaIndex (1,2,7),true,(229657/1000000)⟩, ⟨areaIndex (2,8,9),true,(127183/1000000)⟩, ⟨areaIndex (1,8,9),false,(82647/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 50,[18, 64, 2, 4, 14],⟨areaIndex (1,2,5),false,(104623/200000)⟩⟩, .regular ⟨.polynomial 67,[7, 26, 4, 11, 12],⟨areaIndex (2,3,8),true,(165677/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[160, 16, 2, 146, 118],⟨areaIndex (2,5,9),true,(125553/500000)⟩⟩, .regular ⟨.polynomial 68,[180, 139, 16, 167, 177, 1, 4],⟨areaIndex (1,3,8),true,(64379/500000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 29, 1, 0, 162, 140, 22],⟨areaIndex (2,3,8),true,(84129/500000)⟩⟩, .regular ⟨.polynomial 23,[147, 5, 17, 2, 11, 134, 20],⟨areaIndex (1,2,7),true,(257279/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[140, 3, 148, 14, 1, 135, 21],⟨areaIndex (2,3,7),true,(40619/200000)⟩⟩, .regular ⟨.polynomial 29,[1, 162, 0],⟨areaIndex (1,2,3),true,(276687/500000)⟩⟩,
   .regular ⟨.polynomial 39,[0],⟨areaIndex (1,2,5),true,(276687/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(276687/500000)⟩, ⟨areaIndex (1,2,3),true,(276687/500000)⟩, ⟨areaIndex (2,3,7),true,(40619/200000)⟩,
   ⟨areaIndex (1,2,7),true,(257279/1000000)⟩, ⟨areaIndex (2,3,8),true,(84129/500000)⟩, ⟨areaIndex (1,3,8),true,(64379/500000)⟩,
   ⟨areaIndex (2,5,9),true,(125553/500000)⟩, ⟨areaIndex (2,3,8),true,(165677/1000000)⟩, ⟨areaIndex (1,2,5),false,(104623/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  exact false_of_endpoints (l := 0) (u := 8)
    (index := areaIndex (1,2,5)) (low := (276687/500000))
    (high := (104623/200000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmmStage0
