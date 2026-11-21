module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((271157/500000),(881577/1000000)), ((813863/1000000),(907/1000)), ((97577/500000),(761867/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((29257/125000),(645551/1000000)), ((278863/1000000),(634071/1000000)), ((9778/15625),(866169/1000000)), ((183711/500000),(333639/500000)), ((352667/500000),(1)), ((119863/1000000),(213/1000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(357436349/500000000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (2,5,9),false,(286599441/500000000)⟩,
   ⟨areaIndex (2,5,8),false,(171432300323/250000000000)⟩, ⟨areaIndex (2,4,9),false,(13290777/25000000)⟩, ⟨areaIndex (2,3,9),false,(180130792491/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(183363607/200000000)⟩, ⟨areaIndex (1,5,8),false,(83100194821/100000000000)⟩, ⟨areaIndex (1,4,9),false,(883582175883/1000000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,9),false,(82631433/500000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(2337138237/5000000000)⟩,
   ⟨areaIndex (0,2,8),false,(76360788849/125000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,9),false,(1420288299/2000000000)⟩,
   ⟨areaIndex (0,1,4),false,(1357598521/2000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(600863/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(143085308779/1000000000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(97957158557/1000000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(813863/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1258861673/10000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (357436349/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (186137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (286599441/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (171432300323/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (13290777/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (180130792491/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (183363607/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (83100194821/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (883582175883/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (82631433/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (2337138237/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (76360788849/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (1420288299/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1357598521/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (600863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (143085308779/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (97957158557/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1258861673/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 2 0 3 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 0 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 4 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 0 4 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 0 1 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 3 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (4,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,1,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,3) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 1 3 0 5 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 1 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 9 0 3 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,1,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,7,8,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,3,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,1,3,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,4,5) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,5,7,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 7 1 4 8 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,2,4,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,3,4,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,3,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 48, 23],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[45, 43, 30],⟨areaIndex (1,3,4),true,(283957/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 56, 67, 59, 18],⟨areaIndex (0,1,9),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 3,[64, 53, 62, 58, 18],⟨areaIndex (0,3,7),true,(119811/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 53, 61, 0, 17],⟨areaIndex (0,2,7),true,(96151/1000000)⟩⟩, .regular ⟨.polynomial 5,[69, 48, 67, 50, 12],⟨areaIndex (0,1,3),true,(283653/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 41, 67, 52, 17],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[1, 43, 68, 50, 18],⟨areaIndex (0,3,8),true,(131011/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 44, 51, 46, 19],⟨areaIndex (3,5,8),true,(54531/250000)⟩⟩, .regular ⟨.polynomial 9,[62, 35, 60, 39, 9],⟨areaIndex (0,3,5),true,(3577/31250)⟩⟩,
   .regular ⟨.polynomial 10,[68, 33, 58, 43, 9],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 11,[8, 34, 59, 52, 23],⟨areaIndex (1,8,9),true,(23073/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(23073/100000)⟩, ⟨areaIndex (2,8,9),true,(51063/500000)⟩, ⟨areaIndex (0,3,5),true,(3577/31250)⟩,
   ⟨areaIndex (3,5,8),true,(54531/250000)⟩, ⟨areaIndex (0,3,8),true,(131011/1000000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (0,1,3),true,(283653/1000000)⟩, ⟨areaIndex (0,2,7),true,(96151/1000000)⟩, ⟨areaIndex (0,3,7),true,(119811/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(101599/1000000)⟩, ⟨areaIndex (1,3,4),true,(283957/1000000)⟩, ⟨areaIndex (0,4,8),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 35, 60, 39, 24],⟨areaIndex (3,8,9),true,(118689/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 59, 0, 79, 61, 60, 26],⟨areaIndex (1,2,8),true,(128393/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 8, 62, 12, 66, 57, 23],⟨areaIndex (0,4,8),true,(30213/125000)⟩⟩, .regular ⟨.polynomial 15,[36, 13, 38, 60, 39, 58, 24],⟨areaIndex (4,5,8),true,(22737/125000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 79, 64, 58, 68, 56, 15],⟨areaIndex (1,7,9),true,(1951/10000)⟩⟩, .regular ⟨.polynomial 17,[42, 77, 67, 55, 9, 49, 20],⟨areaIndex (0,3,7),true,(70379/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 41, 61, 70, 80, 45, 26],⟨areaIndex (0,3,8),true,(148081/1000000)⟩⟩, .regular ⟨.polynomial 19,[75, 39, 46, 69, 71, 44, 32],⟨areaIndex (4,7,8),true,(56887/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 40, 46, 70, 71, 45, 33],⟨areaIndex (5,7,8),true,(117479/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 34, 70],⟨areaIndex (3,7,9),false,(553379/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 35, 9],⟨areaIndex (0,8,9),false,(520367/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 66, 59],⟨areaIndex (1,2,3),true,(314393/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(314393/1000000)⟩, ⟨areaIndex (0,8,9),false,(520367/1000000)⟩, ⟨areaIndex (3,7,9),false,(553379/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(117479/1000000)⟩, ⟨areaIndex (4,7,8),true,(56887/500000)⟩, ⟨areaIndex (0,3,8),true,(148081/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(70379/500000)⟩, ⟨areaIndex (1,7,9),true,(1951/10000)⟩, ⟨areaIndex (4,5,8),true,(22737/125000)⟩,
   ⟨areaIndex (0,4,8),true,(30213/125000)⟩, ⟨areaIndex (1,2,8),true,(128393/1000000)⟩, ⟨areaIndex (3,8,9),true,(118689/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66, 64, 4],⟨areaIndex (1,4,8),true,(149887/500000)⟩⟩, .regular ⟨.polynomial 25,[33, 13, 48],⟨areaIndex (1,4,8),false,(559853/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[59, 15, 49],⟨areaIndex (2,4,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 27,[52, 14, 47],⟨areaIndex (3,7,9),true,(304689/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 51, 49],⟨areaIndex (4,5,9),true,(45987/125000)⟩⟩, .regular ⟨.polynomial 29,[9, 52, 49],⟨areaIndex (4,7,9),true,(149887/500000)⟩⟩,
   .support 30 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [81, 32] ⟨areaIndex (0,2,5),true,(122673/1000000)⟩, .support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [93, 8] ⟨areaIndex (0,1,9),true,(137081/1000000)⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [94, 6] ⟨areaIndex (0,1,4),true,(15789/125000)⟩, .regular ⟨.polynomial 33,[9],⟨areaIndex (1,2,5),true,(314393/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[74],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(314393/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(15789/125000)⟩, ⟨areaIndex (0,1,9),true,(137081/1000000)⟩, ⟨areaIndex (0,2,5),true,(122673/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(149887/500000)⟩, ⟨areaIndex (4,5,9),true,(45987/125000)⟩, ⟨areaIndex (3,7,9),true,(304689/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(144063/500000)⟩, ⟨areaIndex (1,4,8),false,(559853/1000000)⟩, ⟨areaIndex (1,4,8),true,(149887/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[51, 67, 86, 31, 26, 74, 27],⟨areaIndex (3,5,7),true,(118627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[50, 9, 86, 19, 50],⟨areaIndex (0,3,7),false,(48681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[51, 25, 86, 19, 104, 14, 84],⟨areaIndex (1,2,8),true,(10717/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[51, 62, 87, 24, 6, 47],⟨areaIndex (1,4,8),false,(24839/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[52, 63, 88, 25, 8, 81],⟨areaIndex (1,8,9),true,(2931/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[53, 64, 89, 26, 34, 14],⟨areaIndex (2,8,9),true,(51239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[19, 62, 91, 92, 23, 96],⟨areaIndex (0,3,7),true,(4703/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 23, 83, 85, 89, 16, 1],⟨areaIndex (2,7,9),true,(131303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[52, 14, 27, 86, 108, 97, 95],⟨areaIndex (0,5,7),true,(112577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[53, 68, 4, 20, 109, 98, 96],⟨areaIndex (0,5,8),true,(19513/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[54, 69, 5, 21, 14, 58],⟨areaIndex (0,8,9),false,(474467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[55, 70, 6, 22, 13, 11, 49],⟨areaIndex (2,5,8),false,(561877/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(561877/1000000)⟩, ⟨areaIndex (0,8,9),false,(474467/1000000)⟩, ⟨areaIndex (0,5,8),true,(19513/125000)⟩,
   ⟨areaIndex (0,5,7),true,(112577/1000000)⟩, ⟨areaIndex (2,7,9),true,(131303/1000000)⟩, ⟨areaIndex (0,3,7),true,(4703/31250)⟩,
   ⟨areaIndex (2,8,9),true,(51239/500000)⟩, ⟨areaIndex (1,8,9),true,(2931/12500)⟩, ⟨areaIndex (1,4,8),false,(24839/50000)⟩,
   ⟨areaIndex (1,2,8),true,(10717/62500)⟩, ⟨areaIndex (0,3,7),false,(48681/125000)⟩, ⟨areaIndex (3,5,7),true,(118627/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[13, 11, 80, 85, 109, 17],⟨areaIndex (0,2,7),true,(21779/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 28, 80, 81, 115, 113, 111],⟨areaIndex (0,1,7),true,(61893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 29, 81, 82, 89, 80, 78],⟨areaIndex (3,4,7),true,(131889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, false⟩,[53, 73, 7, 83, 55, 51],⟨areaIndex (4,7,9),false,(569157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[30, 72, 39, 77, 9, 106],⟨areaIndex (0,3,8),true,(14891/100000)⟩⟩, .regular ⟨.polynomial 36,[103, 33],⟨areaIndex (0,4,9),true,(89203/125000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 11, 98],⟨areaIndex (0,1,3),true,(183641/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 105, 95],⟨areaIndex (0,1,8),true,(154893/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 106, 87],⟨areaIndex (0,2,8),true,(58979/200000)⟩⟩, .regular ⟨.polynomial 40,[70, 14, 106],⟨areaIndex (3,7,9),false,(543641/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 107, 80],⟨areaIndex (0,5,9),true,(298577/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 102, 95],⟨areaIndex (1,2,3),true,(11171/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(11171/31250)⟩, ⟨areaIndex (0,5,9),true,(298577/1000000)⟩, ⟨areaIndex (3,7,9),false,(543641/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(58979/200000)⟩, ⟨areaIndex (0,1,8),true,(154893/500000)⟩, ⟨areaIndex (0,1,3),true,(183641/500000)⟩,
   ⟨areaIndex (0,4,9),true,(89203/125000)⟩, ⟨areaIndex (0,3,8),true,(14891/100000)⟩, ⟨areaIndex (4,7,9),false,(569157/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(131889/1000000)⟩, ⟨areaIndex (0,1,7),true,(61893/500000)⟩, ⟨areaIndex (0,2,7),true,(21779/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 1,[104, 102, 9],⟨areaIndex (1,3,4),true,(317889/1000000)⟩⟩, .regular ⟨.polynomial 43,[94, 19, 84],⟨areaIndex (2,4,9),true,(144239/500000)⟩⟩,
   .regular ⟨.polynomial 44,[94, 18, 84],⟨areaIndex (2,5,9),true,(317303/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 112, 117, 113, 16],⟨areaIndex (0,3,7),true,(82609/500000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 51, 118, 89, 6],⟨areaIndex (0,3,8),true,(19349/125000)⟩⟩, .regular ⟨.polynomial 47,[129, 2, 6, 31, 71],⟨areaIndex (0,2,5),true,(134573/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 96, 119, 104, 30],⟨areaIndex (0,3,5),true,(3823/31250)⟩⟩, .regular ⟨.polynomial 49,[117, 39, 116, 92, 29],⟨areaIndex (7,8,9),true,(94967/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 91, 116, 101, 67],⟨areaIndex (2,8,9),true,(21007/200000)⟩⟩, .regular ⟨.polynomial 50,[37, 7, 15, 115, 77],⟨areaIndex (0,2,9),true,(59933/500000)⟩⟩,
   .regular ⟨.polynomial 14,[93, 15, 118, 9, 16, 113, 79],⟨areaIndex (0,4,8),true,(134397/500000)⟩⟩, .regular ⟨.polynomial 51,[26, 114, 121, 116, 25, 115, 90],⟨areaIndex (5,7,8),true,(12211/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(12211/100000)⟩, ⟨areaIndex (0,4,8),true,(134397/500000)⟩, ⟨areaIndex (0,2,9),true,(59933/500000)⟩,
   ⟨areaIndex (2,8,9),true,(21007/200000)⟩, ⟨areaIndex (7,8,9),true,(94967/1000000)⟩, ⟨areaIndex (0,3,5),true,(3823/31250)⟩,
   ⟨areaIndex (0,2,5),true,(134573/1000000)⟩, ⟨areaIndex (0,3,8),true,(19349/125000)⟩, ⟨areaIndex (0,3,7),true,(82609/500000)⟩,
   ⟨areaIndex (2,5,9),true,(317303/1000000)⟩, ⟨areaIndex (2,4,9),true,(144239/500000)⟩, ⟨areaIndex (1,3,4),true,(317889/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[93, 11, 95, 117, 43, 115, 81],⟨areaIndex (4,5,8),true,(198123/1000000)⟩⟩, .regular ⟨.polynomial 16,[96, 23, 121, 115, 19, 113, 72],⟨areaIndex (1,7,9),true,(204327/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[114, 8, 124, 40, 18, 106, 26],⟨areaIndex (0,1,7),true,(62793/500000)⟩⟩, .regular ⟨.polynomial 17,[100, 9, 125, 113, 10, 107, 27],⟨areaIndex (0,3,7),true,(91301/500000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 99, 101, 22, 126, 103, 24],⟨areaIndex (0,3,8),true,(169823/1000000)⟩⟩, .regular ⟨.polynomial 19,[133, 9, 104, 127, 23, 102, 90],⟨areaIndex (4,7,8),true,(116407/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[3, 128, 118],⟨areaIndex (0,1,8),true,(155793/500000)⟩⟩, .regular ⟨.polynomial 55,[129, 128, 11],⟨areaIndex (0,8,9),true,(280967/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[122, 120, 2],⟨areaIndex (1,4,8),true,(302407/1000000)⟩⟩, .regular ⟨.polynomial 26,[114, 12, 104],⟨areaIndex (2,4,9),true,(58207/200000)⟩⟩,
   .regular ⟨.polynomial 27,[107, 69, 14],⟨areaIndex (3,7,9),true,(9583/31250)⟩⟩, .regular ⟨.polynomial 28,[10, 106, 104],⟨areaIndex (4,5,9),true,(384123/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(384123/1000000)⟩, ⟨areaIndex (3,7,9),true,(9583/31250)⟩, ⟨areaIndex (2,4,9),true,(58207/200000)⟩,
   ⟨areaIndex (1,4,8),true,(302407/1000000)⟩, ⟨areaIndex (0,8,9),true,(280967/1000000)⟩, ⟨areaIndex (0,1,8),true,(155793/500000)⟩,
   ⟨areaIndex (4,7,8),true,(116407/1000000)⟩, ⟨areaIndex (0,3,8),true,(169823/1000000)⟩, ⟨areaIndex (0,3,7),true,(91301/500000)⟩,
   ⟨areaIndex (0,1,7),true,(62793/500000)⟩, ⟨areaIndex (1,7,9),true,(204327/1000000)⟩, ⟨areaIndex (4,5,8),true,(198123/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[6, 107, 16],⟨areaIndex (4,7,9),true,(152187/500000)⟩⟩, .support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 38] ⟨areaIndex (0,1,9),true,(5221/31250)⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 46] ⟨areaIndex (0,1,4),true,(40069/250000)⟩, .regular ⟨.polynomial 33,[27],⟨areaIndex (1,2,5),true,(11171/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[103, 119, 138, 39, 21, 126, 79],⟨areaIndex (3,5,7),true,(244687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[102, 6, 138, 13, 101, 116],⟨areaIndex (4,7,9),false,(138767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[103, 77, 10, 13, 156, 30, 136],⟨areaIndex (1,2,8),true,(93701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[103, 114, 11, 20, 109, 108],⟨areaIndex (0,1,8),false,(625101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[104, 115, 12, 21, 104],⟨areaIndex (0,4,8),false,(50617/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[105, 116, 13, 22, 6, 101],⟨areaIndex (1,4,8),false,(30701/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[106, 117, 14, 23, 8, 135],⟨areaIndex (1,8,9),true,(299/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[107, 118, 15, 24, 25, 13],⟨areaIndex (2,8,9),true,(105573/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(105573/1000000)⟩, ⟨areaIndex (1,8,9),true,(299/1250)⟩, ⟨areaIndex (1,4,8),false,(30701/62500)⟩,
   ⟨areaIndex (0,4,8),false,(50617/100000)⟩, ⟨areaIndex (0,1,8),false,(625101/1000000)⟩, ⟨areaIndex (1,2,8),true,(93701/500000)⟩,
   ⟨areaIndex (4,7,9),false,(138767/250000)⟩, ⟨areaIndex (3,5,7),true,(244687/1000000)⟩, ⟨areaIndex (1,2,5),true,(11171/31250)⟩,
   ⟨areaIndex (0,1,4),true,(40069/250000)⟩, ⟨areaIndex (0,1,9),true,(5221/31250)⟩, ⟨areaIndex (4,7,9),true,(152187/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[108, 119, 16, 25, 150, 123],⟨areaIndex (3,8,9),true,(119009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 19, 137, 139, 143, 15, 1],⟨areaIndex (2,7,9),true,(132873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[106, 13, 24, 140, 162, 151, 39],⟨areaIndex (0,5,7),true,(114637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[107, 122, 4, 18, 163, 152, 40],⟨areaIndex (0,5,8),true,(81679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[108, 123, 5, 19, 14, 112],⟨areaIndex (0,8,9),false,(468687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[109, 124, 6, 20, 13, 65, 103],⟨areaIndex (2,5,8),false,(556903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[67, 13, 134, 139, 163, 36],⟨areaIndex (0,2,7),true,(22511/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 31, 134, 135, 169, 167, 24],⟨areaIndex (0,1,7),true,(64751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 32, 135, 136, 143, 134, 132],⟨areaIndex (3,4,7),true,(133783/1000000)⟩⟩, .regular ⟨.polynomial 36,[155, 27],⟨areaIndex (0,4,9),true,(716257/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[146, 38],⟨areaIndex (1,4,9),true,(694817/1000000)⟩⟩, .regular ⟨.polynomial 37,[3, 31, 151],⟨areaIndex (0,1,3),true,(25319/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(25319/62500)⟩, ⟨areaIndex (1,4,9),true,(694817/1000000)⟩, ⟨areaIndex (0,4,9),true,(716257/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(133783/1000000)⟩, ⟨areaIndex (0,1,7),true,(64751/500000)⟩, ⟨areaIndex (0,2,7),true,(22511/200000)⟩,
   ⟨areaIndex (2,5,8),false,(556903/1000000)⟩, ⟨areaIndex (0,8,9),false,(468687/1000000)⟩, ⟨areaIndex (0,5,8),true,(81679/500000)⟩,
   ⟨areaIndex (0,5,7),true,(114637/1000000)⟩, ⟨areaIndex (2,7,9),true,(132873/1000000)⟩, ⟨areaIndex (3,8,9),true,(119009/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[4, 158, 148],⟨areaIndex (0,1,8),true,(157751/500000)⟩⟩, .regular ⟨.polynomial 39,[6, 159, 140],⟨areaIndex (0,2,8),true,(59711/200000)⟩⟩,
   .regular ⟨.polynomial 57,[123, 30, 13],⟨areaIndex (0,3,8),false,(387161/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 160, 133],⟨areaIndex (0,5,9),true,(300637/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 155, 148],⟨areaIndex (1,2,3),true,(186701/500000)⟩⟩, .regular ⟨.polynomial 1,[157, 155, 8],⟨areaIndex (1,3,4),true,(319783/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[147, 18, 137],⟨areaIndex (2,4,9),true,(291573/1000000)⟩⟩, .regular ⟨.polynomial 44,[147, 17, 137],⟨areaIndex (2,5,9),true,(318873/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[180, 0, 4, 28, 122],⟨areaIndex (0,2,5),true,(29913/200000)⟩⟩, .regular ⟨.polynomial 48,[0, 147, 170, 155, 81],⟨areaIndex (0,3,5),true,(12427/100000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 143, 168, 154, 7],⟨areaIndex (2,7,8),true,(18811/200000)⟩⟩, .regular ⟨.polynomial 59,[169, 22, 39, 144, 8],⟨areaIndex (7,8,9),true,(48039/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(48039/500000)⟩, ⟨areaIndex (2,7,8),true,(18811/200000)⟩, ⟨areaIndex (0,3,5),true,(12427/100000)⟩,
   ⟨areaIndex (0,2,5),true,(29913/200000)⟩, ⟨areaIndex (2,5,9),true,(318873/1000000)⟩, ⟨areaIndex (2,4,9),true,(291573/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(319783/1000000)⟩, ⟨areaIndex (1,2,3),true,(186701/500000)⟩, ⟨areaIndex (0,5,9),true,(300637/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(387161/1000000)⟩, ⟨areaIndex (0,2,8),true,(59711/200000)⟩, ⟨areaIndex (0,1,8),true,(157751/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[34, 5, 14, 166, 128],⟨areaIndex (0,2,9),true,(3263/25000)⟩⟩, .regular ⟨.polynomial 60,[0, 144, 41, 6, 133],⟨areaIndex (2,8,9),true,(10687/100000)⟩⟩,
   .regular ⟨.polynomial 14,[145, 14, 42, 8, 16, 165, 131],⟨areaIndex (0,4,8),true,(275783/1000000)⟩⟩, .regular ⟨.polynomial 51,[24, 166, 173, 168, 23, 167, 142],⟨areaIndex (5,7,8),true,(3079/25000)⟩⟩,
   .regular ⟨.polynomial 15,[145, 10, 147, 169, 40, 167, 133],⟨areaIndex (4,5,8),true,(200517/1000000)⟩⟩, .regular ⟨.polynomial 16,[148, 21, 45, 167, 19, 165, 32],⟨areaIndex (1,7,9),true,(25877/125000)⟩⟩,
   .regular ⟨.polynomial 52,[166, 9, 176, 38, 17, 158, 24],⟨areaIndex (0,1,7),true,(137359/1000000)⟩⟩, .regular ⟨.polynomial 17,[152, 10, 177, 165, 50, 159, 25],⟨areaIndex (0,3,7),true,(189247/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 151, 153, 22, 178, 155, 38],⟨areaIndex (0,3,8),true,(21961/125000)⟩⟩, .regular ⟨.polynomial 19,[185, 9, 156, 179, 23, 154, 142],⟨areaIndex (4,7,8),true,(3653/31250)⟩⟩,
   .regular ⟨.polynomial 61,[3, 2, 174],⟨areaIndex (0,1,3),true,(209803/500000)⟩⟩, .regular ⟨.polynomial 54,[4, 181, 171],⟨areaIndex (0,1,8),true,(323359/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(323359/1000000)⟩, ⟨areaIndex (0,1,3),true,(209803/500000)⟩, ⟨areaIndex (4,7,8),true,(3653/31250)⟩,
   ⟨areaIndex (0,3,8),true,(21961/125000)⟩, ⟨areaIndex (0,3,7),true,(189247/1000000)⟩, ⟨areaIndex (0,1,7),true,(137359/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(25877/125000)⟩, ⟨areaIndex (4,5,8),true,(200517/1000000)⟩, ⟨areaIndex (5,7,8),true,(3079/25000)⟩,
   ⟨areaIndex (0,4,8),true,(275783/1000000)⟩, ⟨areaIndex (2,8,9),true,(10687/100000)⟩, ⟨areaIndex (0,2,9),true,(3263/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 55,[182, 181, 12],⟨areaIndex (0,8,9),true,(141039/500000)⟩⟩, .regular ⟨.polynomial 24,[175, 173, 3],⟨areaIndex (1,4,8),true,(18931/62500)⟩⟩,
   .regular ⟨.polynomial 62,[170, 15, 159],⟨areaIndex (2,3,7),true,(56011/200000)⟩⟩, .regular ⟨.polynomial 26,[168, 13, 158],⟨areaIndex (2,4,9),true,(29287/100000)⟩⟩,
   .regular ⟨.polynomial 27,[161, 39, 16],⟨areaIndex (3,7,9),true,(308087/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 160, 158],⟨areaIndex (4,5,9),true,(386517/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 161, 18],⟨areaIndex (4,7,9),true,(152987/500000)⟩⟩, .support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 38] ⟨areaIndex (0,1,9),true,(43803/250000)⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [8, 46] ⟨areaIndex (0,1,4),true,(168091/1000000)⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (1,2,5),true,(186701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[50, 182, 192, 15, 24, 187, 133],⟨areaIndex (3,5,7),true,(3867/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[156, 6, 192, 15, 155, 170],⟨areaIndex (4,7,9),false,(273819/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(273819/500000)⟩, ⟨areaIndex (3,5,7),true,(3867/15625)⟩, ⟨areaIndex (1,2,5),true,(186701/500000)⟩,
   ⟨areaIndex (0,1,4),true,(168091/1000000)⟩, ⟨areaIndex (0,1,9),true,(43803/250000)⟩, ⟨areaIndex (4,7,9),true,(152987/500000)⟩,
   ⟨areaIndex (4,5,9),true,(386517/1000000)⟩, ⟨areaIndex (3,7,9),true,(308087/1000000)⟩, ⟨areaIndex (2,4,9),true,(29287/100000)⟩,
   ⟨areaIndex (2,3,7),true,(56011/200000)⟩, ⟨areaIndex (1,4,8),true,(18931/62500)⟩, ⟨areaIndex (0,8,9),true,(141039/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[157, 47, 11, 15, 210, 31, 190],⟨areaIndex (1,2,8),true,(48371/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[157, 168, 12, 22, 163, 162],⟨areaIndex (0,1,8),false,(625061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[158, 169, 13, 23, 158],⟨areaIndex (0,4,8),false,(505059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[159, 170, 14, 24, 6, 155],⟨areaIndex (1,4,8),false,(19571/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[160, 171, 15, 25, 8, 41],⟨areaIndex (1,8,9),true,(120599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[161, 172, 16, 26, 28, 13],⟨areaIndex (2,8,9),true,(53827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[162, 173, 17, 27, 204, 177],⟨areaIndex (3,8,9),true,(119189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 21, 191, 193, 197, 15, 1],⟨areaIndex (2,7,9),true,(8361/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[160, 13, 26, 194, 216, 205, 40],⟨areaIndex (0,5,7),true,(57427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[161, 176, 4, 19, 217, 206, 41],⟨areaIndex (0,5,8),true,(82089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[162, 177, 5, 20, 14, 166],⟨areaIndex (0,8,9),false,(467343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[163, 178, 6, 21, 13, 119, 157],⟨areaIndex (2,5,8),false,(69393/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(69393/125000)⟩, ⟨areaIndex (0,8,9),false,(467343/1000000)⟩, ⟨areaIndex (0,5,8),true,(82089/500000)⟩,
   ⟨areaIndex (0,5,7),true,(57427/500000)⟩, ⟨areaIndex (2,7,9),true,(8361/62500)⟩, ⟨areaIndex (3,8,9),true,(119189/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(53827/500000)⟩, ⟨areaIndex (1,8,9),true,(120599/500000)⟩, ⟨areaIndex (1,4,8),false,(19571/40000)⟩,
   ⟨areaIndex (0,4,8),false,(505059/1000000)⟩, ⟨areaIndex (0,1,8),false,(625061/1000000)⟩, ⟨areaIndex (1,2,8),true,(48371/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[121, 13, 188, 21, 217, 39],⟨areaIndex (0,2,7),true,(117341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[1, 33, 38, 189, 196, 187, 185],⟨areaIndex (3,4,7),true,(16783/125000)⟩⟩,
   .regular ⟨.polynomial 36,[208, 28],⟨areaIndex (0,4,9),true,(358373/500000)⟩⟩, .regular ⟨.polynomial 56,[199, 39],⟨areaIndex (1,4,9),true,(86991/125000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 210, 41],⟨areaIndex (0,2,8),true,(76099/250000)⟩⟩, .regular ⟨.polynomial 57,[174, 28, 10],⟨areaIndex (0,3,8),false,(38587/100000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 211, 184],⟨areaIndex (0,5,9),true,(150427/500000)⟩⟩, .regular ⟨.polynomial 42,[18, 206, 199],⟨areaIndex (1,2,3),true,(94871/250000)⟩⟩,
   .regular ⟨.polynomial 1,[208, 206, 6],⟨areaIndex (1,3,4),true,(40033/125000)⟩⟩, .regular ⟨.polynomial 43,[198, 15, 188],⟨areaIndex (2,4,9),true,(146827/500000)⟩⟩,
   .regular ⟨.polynomial 44,[198, 14, 188],⟨areaIndex (2,5,9),true,(9993/31250)⟩⟩, .regular ⟨.polynomial 47,[231, 0, 4, 25, 173],⟨areaIndex (0,2,5),true,(154969/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(154969/1000000)⟩, ⟨areaIndex (2,5,9),true,(9993/31250)⟩, ⟨areaIndex (2,4,9),true,(146827/500000)⟩,
   ⟨areaIndex (1,3,4),true,(40033/125000)⟩, ⟨areaIndex (1,2,3),true,(94871/250000)⟩, ⟨areaIndex (0,5,9),true,(150427/500000)⟩,
   ⟨areaIndex (0,3,8),false,(38587/100000)⟩, ⟨areaIndex (0,2,8),true,(76099/250000)⟩, ⟨areaIndex (1,4,9),true,(86991/125000)⟩,
   ⟨areaIndex (0,4,9),true,(358373/500000)⟩, ⟨areaIndex (3,4,7),true,(16783/125000)⟩, ⟨areaIndex (0,2,7),true,(117341/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 48,[0, 198, 221, 206, 132],⟨areaIndex (0,3,5),true,(124967/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 194, 219, 205, 7],⟨areaIndex (2,7,8),true,(95777/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[220, 19, 37, 195, 8],⟨areaIndex (7,8,9),true,(9671/100000)⟩⟩, .regular ⟨.polynomial 50,[31, 5, 12, 217, 179],⟨areaIndex (0,2,9),true,(13367/100000)⟩⟩,
   .regular ⟨.polynomial 60,[0, 195, 39, 6, 184],⟨areaIndex (2,8,9),true,(54119/500000)⟩⟩, .regular ⟨.polynomial 14,[196, 42, 40, 8, 14, 216, 182],⟨areaIndex (0,4,8),true,(278461/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 217, 224, 219, 20, 218, 193],⟨areaIndex (5,7,8),true,(123277/1000000)⟩⟩, .regular ⟨.polynomial 15,[196, 10, 198, 220, 37, 218, 184],⟨areaIndex (4,5,8),true,(200897/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[199, 49, 43, 218, 17, 216, 29],⟨areaIndex (1,7,9),true,(209213/1000000)⟩⟩, .regular ⟨.polynomial 52,[217, 9, 227, 35, 45, 209, 21],⟨areaIndex (0,1,7),true,(28537/200000)⟩⟩,
   .regular ⟨.polynomial 17,[203, 10, 228, 216, 49, 210, 22],⟨areaIndex (0,3,7),true,(95867/500000)⟩⟩, .regular ⟨.polynomial 53,[0, 202, 204, 20, 229, 206, 35],⟨areaIndex (0,3,8),true,(178577/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(178577/1000000)⟩, ⟨areaIndex (0,3,7),true,(95867/500000)⟩, ⟨areaIndex (0,1,7),true,(28537/200000)⟩,
   ⟨areaIndex (1,7,9),true,(209213/1000000)⟩, ⟨areaIndex (4,5,8),true,(200897/1000000)⟩, ⟨areaIndex (5,7,8),true,(123277/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(278461/1000000)⟩, ⟨areaIndex (2,8,9),true,(54119/500000)⟩, ⟨areaIndex (0,2,9),true,(13367/100000)⟩,
   ⟨areaIndex (7,8,9),true,(9671/100000)⟩, ⟨areaIndex (2,7,8),true,(95777/1000000)⟩, ⟨areaIndex (0,3,5),true,(124967/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[236, 9, 207, 230, 21, 205, 193],⟨areaIndex (4,7,8),true,(23411/200000)⟩⟩, .regular ⟨.polynomial 61,[3, 2, 225],⟨areaIndex (0,1,3),true,(427419/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 232, 222],⟨areaIndex (0,1,8),true,(65737/200000)⟩⟩, .regular ⟨.polynomial 55,[233, 232, 12],⟨areaIndex (0,8,9),true,(28271/100000)⟩⟩,
   .regular ⟨.polynomial 24,[226, 224, 3],⟨areaIndex (1,4,8),true,(60611/200000)⟩⟩, .regular ⟨.polynomial 62,[221, 15, 210],⟨areaIndex (2,3,7),true,(281777/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[219, 13, 209],⟨areaIndex (2,4,9),true,(147119/500000)⟩⟩, .regular ⟨.polynomial 27,[212, 36, 16],⟨areaIndex (3,7,9),true,(308899/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 211, 209],⟨areaIndex (4,5,9),true,(386897/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 212, 18],⟨areaIndex (4,7,9),true,(61353/200000)⟩⟩,
   .support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 35] ⟨areaIndex (0,1,9),true,(178529/1000000)⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [8, 43] ⟨areaIndex (0,1,4),true,(171483/1000000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(171483/1000000)⟩, ⟨areaIndex (0,1,9),true,(178529/1000000)⟩, ⟨areaIndex (4,7,9),true,(61353/200000)⟩,
   ⟨areaIndex (4,5,9),true,(386897/1000000)⟩, ⟨areaIndex (3,7,9),true,(308899/1000000)⟩, ⟨areaIndex (2,4,9),true,(147119/500000)⟩,
   ⟨areaIndex (2,3,7),true,(281777/1000000)⟩, ⟨areaIndex (1,4,8),true,(60611/200000)⟩, ⟨areaIndex (0,8,9),true,(28271/100000)⟩,
   ⟨areaIndex (0,1,8),true,(65737/200000)⟩, ⟨areaIndex (0,1,3),true,(427419/1000000)⟩, ⟨areaIndex (4,7,8),true,(23411/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[28],⟨areaIndex (1,2,5),true,(94871/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[47, 233, 243, 15, 24, 238, 184],⟨areaIndex (3,5,7),true,(24873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[207, 6, 243, 15, 206, 221],⟨areaIndex (4,7,9),false,(544857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[208, 44, 11, 15, 261, 31, 241],⟨areaIndex (1,2,8),true,(97947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[208, 219, 12, 22, 214, 213],⟨areaIndex (0,1,8),false,(625039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[209, 220, 13, 23, 209],⟨areaIndex (0,4,8),false,(504427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[210, 221, 14, 24, 6, 206],⟨areaIndex (1,4,8),false,(244141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[211, 222, 15, 25, 8, 39],⟨areaIndex (1,8,9),true,(60601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[212, 223, 16, 26, 28, 13],⟨areaIndex (2,8,9),true,(27159/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[213, 224, 17, 27, 255, 228],⟨areaIndex (3,8,9),true,(29823/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 21, 242, 244, 248, 15, 1],⟨areaIndex (2,7,9),true,(67153/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[211, 13, 26, 245, 267, 256, 40],⟨areaIndex (0,5,7),true,(114877/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(114877/1000000)⟩, ⟨areaIndex (2,7,9),true,(67153/500000)⟩, ⟨areaIndex (3,8,9),true,(29823/250000)⟩,
   ⟨areaIndex (2,8,9),true,(27159/250000)⟩, ⟨areaIndex (1,8,9),true,(60601/250000)⟩, ⟨areaIndex (1,4,8),false,(244141/500000)⟩,
   ⟨areaIndex (0,4,8),false,(504427/1000000)⟩, ⟨areaIndex (0,1,8),false,(625039/1000000)⟩, ⟨areaIndex (1,2,8),true,(97947/500000)⟩,
   ⟨areaIndex (4,7,9),false,(544857/1000000)⟩, ⟨areaIndex (3,5,7),true,(24873/100000)⟩, ⟨areaIndex (1,2,5),true,(94871/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[212, 227, 4, 19, 268, 257, 41],⟨areaIndex (0,5,8),true,(16429/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[213, 228, 5, 20, 14, 217],⟨areaIndex (0,8,9),false,(116709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[214, 229, 6, 21, 13, 170, 208],⟨areaIndex (2,5,8),false,(554477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[172, 13, 239, 21, 268, 39],⟨areaIndex (0,2,7),true,(119303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[1, 33, 38, 240, 247, 238, 236],⟨areaIndex (3,4,7),true,(134353/1000000)⟩⟩, .regular ⟨.polynomial 36,[259, 28],⟨areaIndex (0,4,9),true,(143381/200000)⟩⟩,
   .regular ⟨.polynomial 56,[250, 39],⟨areaIndex (1,4,9),true,(8707/12500)⟩⟩, .regular ⟨.polynomial 39,[3, 261, 41],⟨areaIndex (0,2,8),true,(3851/12500)⟩⟩,
   .regular ⟨.polynomial 57,[225, 28, 10],⟨areaIndex (0,3,8),false,(77027/200000)⟩⟩, .regular ⟨.polynomial 41,[9, 262, 235],⟨areaIndex (0,5,9),true,(300877/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 257, 250],⟨areaIndex (1,2,3),true,(190947/500000)⟩⟩, .regular ⟨.polynomial 1,[259, 257, 6],⟨areaIndex (1,3,4),true,(320353/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(320353/1000000)⟩, ⟨areaIndex (1,2,3),true,(190947/500000)⟩, ⟨areaIndex (0,5,9),true,(300877/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(77027/200000)⟩, ⟨areaIndex (0,2,8),true,(3851/12500)⟩, ⟨areaIndex (1,4,9),true,(8707/12500)⟩,
   ⟨areaIndex (0,4,9),true,(143381/200000)⟩, ⟨areaIndex (3,4,7),true,(134353/1000000)⟩, ⟨areaIndex (0,2,7),true,(119303/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(554477/1000000)⟩, ⟨areaIndex (0,8,9),false,(116709/250000)⟩, ⟨areaIndex (0,5,8),true,(16429/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[249, 15, 239],⟨areaIndex (2,4,9),true,(73659/250000)⟩⟩, .regular ⟨.polynomial 44,[249, 14, 239],⟨areaIndex (2,5,9),true,(160153/500000)⟩⟩,
   .regular ⟨.polynomial 47,[282, 0, 4, 25, 224],⟨areaIndex (0,2,5),true,(39257/250000)⟩⟩, .regular ⟨.polynomial 48,[0, 249, 272, 257, 183],⟨areaIndex (0,3,5),true,(7827/62500)⟩⟩,
   .regular ⟨.polynomial 58,[8, 245, 270, 256, 7],⟨areaIndex (2,7,8),true,(1937/20000)⟩⟩, .regular ⟨.polynomial 10,[9, 244, 37, 254, 23],⟨areaIndex (2,8,9),true,(54461/500000)⟩⟩,
   .regular ⟨.polynomial 59,[272, 20, 38, 247, 9],⟨areaIndex (7,8,9),true,(6067/62500)⟩⟩, .regular ⟨.polynomial 50,[32, 6, 13, 269, 231],⟨areaIndex (0,2,9),true,(33747/250000)⟩⟩,
   .regular ⟨.polynomial 14,[247, 42, 40, 8, 14, 267, 233],⟨areaIndex (0,4,8),true,(279837/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 268, 275, 270, 20, 269, 244],⟨areaIndex (5,7,8),true,(30823/250000)⟩⟩,
   .regular ⟨.polynomial 15,[247, 10, 249, 271, 37, 269, 235],⟨areaIndex (4,5,8),true,(200959/1000000)⟩⟩, .regular ⟨.polynomial 16,[250, 49, 43, 269, 17, 267, 29],⟨areaIndex (1,7,9),true,(210603/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(210603/1000000)⟩, ⟨areaIndex (4,5,8),true,(200959/1000000)⟩, ⟨areaIndex (5,7,8),true,(30823/250000)⟩,
   ⟨areaIndex (0,4,8),true,(279837/1000000)⟩, ⟨areaIndex (0,2,9),true,(33747/250000)⟩, ⟨areaIndex (7,8,9),true,(6067/62500)⟩,
   ⟨areaIndex (2,8,9),true,(54461/500000)⟩, ⟨areaIndex (2,7,8),true,(1937/20000)⟩, ⟨areaIndex (0,3,5),true,(7827/62500)⟩,
   ⟨areaIndex (0,2,5),true,(39257/250000)⟩, ⟨areaIndex (2,5,9),true,(160153/500000)⟩, ⟨areaIndex (2,4,9),true,(73659/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[268, 9, 278, 35, 45, 260, 21],⟨areaIndex (0,1,7),true,(29023/200000)⟩⟩, .regular ⟨.polynomial 17,[254, 10, 279, 267, 49, 261, 22],⟨areaIndex (0,3,7),true,(38559/200000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 253, 255, 20, 280, 257, 35],⟨areaIndex (0,3,8),true,(11231/62500)⟩⟩, .regular ⟨.polynomial 19,[287, 8, 258, 281, 21, 256, 244],⟨areaIndex (4,7,8),true,(29283/250000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 2, 276],⟨areaIndex (0,1,3),true,(43091/100000)⟩⟩, .regular ⟨.polynomial 54,[4, 283, 273],⟨areaIndex (0,1,8),true,(66223/200000)⟩⟩,
   .regular ⟨.polynomial 55,[284, 283, 11],⟨areaIndex (0,8,9),true,(4423/15625)⟩⟩, .regular ⟨.polynomial 24,[277, 275, 3],⟨areaIndex (1,4,8),true,(75783/250000)⟩⟩,
   .regular ⟨.polynomial 62,[272, 15, 261],⟨areaIndex (2,3,7),true,(5657/20000)⟩⟩, .regular ⟨.polynomial 26,[270, 15, 260],⟨areaIndex (2,4,9),true,(147461/500000)⟩⟩,
   .regular ⟨.polynomial 27,[263, 36, 15],⟨areaIndex (3,7,9),true,(77341/250000)⟩⟩, .regular ⟨.polynomial 28,[12, 262, 260],⟨areaIndex (4,5,9),true,(386959/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(386959/1000000)⟩, ⟨areaIndex (3,7,9),true,(77341/250000)⟩, ⟨areaIndex (2,4,9),true,(147461/500000)⟩,
   ⟨areaIndex (2,3,7),true,(5657/20000)⟩, ⟨areaIndex (1,4,8),true,(75783/250000)⟩, ⟨areaIndex (0,8,9),true,(4423/15625)⟩,
   ⟨areaIndex (0,1,8),true,(66223/200000)⟩, ⟨areaIndex (0,1,3),true,(43091/100000)⟩, ⟨areaIndex (4,7,8),true,(29283/250000)⟩,
   ⟨areaIndex (0,3,8),true,(11231/62500)⟩, ⟨areaIndex (0,3,7),true,(38559/200000)⟩, ⟨areaIndex (0,1,7),true,(29023/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[8, 263, 17],⟨areaIndex (4,7,9),true,(76801/250000)⟩⟩, .support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 35] ⟨areaIndex (0,1,9),true,(180013/1000000)⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [8, 43] ⟨areaIndex (0,1,4),true,(10817/62500)⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (1,2,5),true,(190947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[47, 284, 294, 15, 24, 289, 235],⟨areaIndex (3,5,7),true,(12463/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[258, 6, 294, 15, 257, 272],⟨areaIndex (4,7,9),false,(54367/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[259, 44, 11, 15, 312, 31, 292],⟨areaIndex (1,2,8),true,(49223/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[259, 270, 12, 22, 265, 264],⟨areaIndex (0,1,8),false,(312513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[260, 271, 13, 23, 260],⟨areaIndex (0,4,8),false,(100813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[261, 272, 14, 24, 6, 257],⟨areaIndex (1,4,8),false,(487751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[262, 273, 15, 25, 8, 39],⟨areaIndex (1,8,9),true,(4861/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[263, 274, 16, 26, 27, 13],⟨areaIndex (2,8,9),true,(109117/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(109117/1000000)⟩, ⟨areaIndex (1,8,9),true,(4861/20000)⟩, ⟨areaIndex (1,4,8),false,(487751/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(100813/200000)⟩, ⟨areaIndex (0,1,8),false,(312513/500000)⟩, ⟨areaIndex (1,2,8),true,(49223/250000)⟩,
   ⟨areaIndex (4,7,9),false,(54367/100000)⟩, ⟨areaIndex (3,5,7),true,(12463/50000)⟩, ⟨areaIndex (1,2,5),true,(190947/500000)⟩,
   ⟨areaIndex (0,1,4),true,(10817/62500)⟩, ⟨areaIndex (0,1,9),true,(180013/1000000)⟩, ⟨areaIndex (4,7,9),true,(76801/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[264, 275, 17, 27, 306, 279],⟨areaIndex (3,8,9),true,(119351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 21, 293, 295, 299, 15, 1],⟨areaIndex (2,7,9),true,(134573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[262, 13, 26, 296, 318, 307, 40],⟨areaIndex (0,5,7),true,(114879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[263, 278, 4, 19, 319, 308, 41],⟨areaIndex (0,5,8),true,(41079/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[264, 279, 5, 20, 14, 268],⟨areaIndex (0,8,9),false,(466603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[265, 280, 6, 21, 13, 221, 259],⟨areaIndex (2,5,8),false,(554211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[223, 13, 290, 21, 319, 39],⟨areaIndex (0,2,7),true,(120129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[1, 33, 38, 291, 298, 289, 287],⟨areaIndex (3,4,7),true,(67189/500000)⟩⟩,
   .regular ⟨.polynomial 36,[310, 28],⟨areaIndex (0,4,9),true,(358491/500000)⟩⟩, .regular ⟨.polynomial 56,[301, 38],⟨areaIndex (1,4,9),true,(348461/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 312, 41],⟨areaIndex (0,2,8),true,(309979/1000000)⟩⟩, .regular ⟨.polynomial 57,[276, 28, 10],⟨areaIndex (0,3,8),false,(192357/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(192357/500000)⟩, ⟨areaIndex (0,2,8),true,(309979/1000000)⟩, ⟨areaIndex (1,4,9),true,(348461/500000)⟩,
   ⟨areaIndex (0,4,9),true,(358491/500000)⟩, ⟨areaIndex (3,4,7),true,(67189/500000)⟩, ⟨areaIndex (0,2,7),true,(120129/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(554211/1000000)⟩, ⟨areaIndex (0,8,9),false,(466603/1000000)⟩, ⟨areaIndex (0,5,8),true,(41079/250000)⟩,
   ⟨areaIndex (0,5,7),true,(114879/1000000)⟩, ⟨areaIndex (2,7,9),true,(134573/1000000)⟩, ⟨areaIndex (3,8,9),true,(119351/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 41,[9, 313, 286],⟨areaIndex (0,5,9),true,(300879/1000000)⟩⟩, .regular ⟨.polynomial 42,[18, 308, 301],⟨areaIndex (1,2,3),true,(95723/250000)⟩⟩,
   .regular ⟨.polynomial 1,[310, 308, 6],⟨areaIndex (1,3,4),true,(160189/500000)⟩⟩, .regular ⟨.polynomial 44,[299, 13, 289],⟨areaIndex (2,5,9),true,(320573/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[332, 0, 3, 24, 274],⟨areaIndex (0,2,5),true,(157847/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 299, 322, 307, 233],⟨areaIndex (0,3,5),true,(62669/500000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 295, 320, 306, 6],⟨areaIndex (2,7,8),true,(19483/200000)⟩⟩, .regular ⟨.polynomial 10,[8, 294, 36, 304, 22],⟨areaIndex (2,8,9),true,(109417/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[322, 19, 37, 297, 8],⟨areaIndex (7,8,9),true,(304/3125)⟩⟩, .regular ⟨.polynomial 14,[296, 40, 38, 6, 12, 316, 282],⟨areaIndex (0,4,8),true,(280483/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 317, 324, 319, 18, 318, 293],⟨areaIndex (5,7,8),true,(24659/200000)⟩⟩, .regular ⟨.polynomial 15,[296, 8, 298, 320, 35, 318, 284],⟨areaIndex (4,5,8),true,(20097/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(20097/100000)⟩, ⟨areaIndex (5,7,8),true,(24659/200000)⟩, ⟨areaIndex (0,4,8),true,(280483/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(304/3125)⟩, ⟨areaIndex (2,8,9),true,(109417/1000000)⟩, ⟨areaIndex (2,7,8),true,(19483/200000)⟩,
   ⟨areaIndex (0,3,5),true,(62669/500000)⟩, ⟨areaIndex (0,2,5),true,(157847/1000000)⟩, ⟨areaIndex (2,5,9),true,(320573/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(160189/500000)⟩, ⟨areaIndex (1,2,3),true,(95723/250000)⟩, ⟨areaIndex (0,5,9),true,(300879/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 52,[316, 7, 326, 32, 42, 308, 18],⟨areaIndex (0,1,7),true,(73067/500000)⟩⟩, .regular ⟨.polynomial 17,[302, 8, 327, 315, 46, 309, 19],⟨areaIndex (0,3,7),true,(48303/250000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 301, 303, 17, 328, 305, 32],⟨areaIndex (0,3,8),true,(180173/1000000)⟩⟩, .regular ⟨.polynomial 19,[335, 6, 306, 329, 18, 304, 292],⟨areaIndex (4,7,8),true,(58587/500000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 2, 324],⟨areaIndex (0,1,3),true,(216173/500000)⟩⟩, .regular ⟨.polynomial 54,[4, 331, 321],⟨areaIndex (0,1,8),true,(166067/500000)⟩⟩,
   .regular ⟨.polynomial 55,[332, 331, 9],⟨areaIndex (0,8,9),true,(3541/12500)⟩⟩, .regular ⟨.polynomial 24,[325, 323, 3],⟨areaIndex (1,4,8),true,(151587/500000)⟩⟩,
   .regular ⟨.polynomial 62,[320, 13, 309],⟨areaIndex (2,3,7),true,(56683/200000)⟩⟩, .regular ⟨.polynomial 26,[318, 13, 308],⟨areaIndex (2,4,9),true,(295417/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[311, 33, 13],⟨areaIndex (3,7,9),true,(309631/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 310, 308],⟨areaIndex (4,5,9),true,(38697/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(38697/100000)⟩, ⟨areaIndex (3,7,9),true,(309631/1000000)⟩, ⟨areaIndex (2,4,9),true,(295417/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(56683/200000)⟩, ⟨areaIndex (1,4,8),true,(151587/500000)⟩, ⟨areaIndex (0,8,9),true,(3541/12500)⟩,
   ⟨areaIndex (0,1,8),true,(166067/500000)⟩, ⟨areaIndex (0,1,3),true,(216173/500000)⟩, ⟨areaIndex (4,7,8),true,(58587/500000)⟩,
   ⟨areaIndex (0,3,8),true,(180173/1000000)⟩, ⟨areaIndex (0,3,7),true,(48303/250000)⟩, ⟨areaIndex (0,1,7),true,(73067/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 31] ⟨areaIndex (0,1,9),true,(180643/1000000)⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 39] ⟨areaIndex (0,1,4),true,(173777/1000000)⟩,
   .regular ⟨.polynomial 33,[24],⟨areaIndex (1,2,5),true,(95723/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[43, 331, 341, 14, 21, 336, 282],⟨areaIndex (3,5,7),true,(6237/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[305, 5, 341, 14, 304, 319],⟨areaIndex (4,7,9),false,(135801/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[306, 40, 10, 14, 359, 27, 339],⟨areaIndex (1,2,8),true,(12333/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[306, 317, 11, 20, 312, 311],⟨areaIndex (0,1,8),false,(312509/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[307, 318, 12, 21, 307],⟨areaIndex (0,4,8),false,(503857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[308, 319, 13, 22, 6, 304],⟨areaIndex (1,4,8),false,(121867/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[309, 320, 14, 23, 8, 35],⟨areaIndex (1,8,9),true,(121699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[310, 321, 15, 24, 352, 325],⟨areaIndex (3,8,9),true,(23877/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[2, 19, 339, 341, 345, 13, 27],⟨areaIndex (2,7,9),true,(134749/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(134749/1000000)⟩, ⟨areaIndex (3,8,9),true,(23877/200000)⟩, ⟨areaIndex (1,8,9),true,(121699/500000)⟩,
   ⟨areaIndex (1,4,8),false,(121867/250000)⟩, ⟨areaIndex (0,4,8),false,(503857/1000000)⟩, ⟨areaIndex (0,1,8),false,(312509/500000)⟩,
   ⟨areaIndex (1,2,8),true,(12333/62500)⟩, ⟨areaIndex (4,7,9),false,(135801/250000)⟩, ⟨areaIndex (3,5,7),true,(6237/25000)⟩,
   ⟨areaIndex (1,2,5),true,(95723/250000)⟩, ⟨areaIndex (0,1,4),true,(173777/1000000)⟩, ⟨areaIndex (0,1,9),true,(180643/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[308, 323, 2, 16, 364, 353, 35],⟨areaIndex (0,5,8),true,(164327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[309, 324, 3, 17, 12, 313],⟨areaIndex (0,8,9),false,(93299/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[310, 325, 4, 18, 11, 266, 304],⟨areaIndex (2,5,8),false,(554099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[268, 11, 335, 18, 364, 34],⟨areaIndex (0,2,7),true,(120483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[1, 29, 33, 336, 343, 334, 332],⟨areaIndex (3,4,7),true,(134387/1000000)⟩⟩, .regular ⟨.polynomial 36,[355, 25],⟨areaIndex (0,4,9),true,(22407/31250)⟩⟩,
   .regular ⟨.polynomial 56,[346, 33],⟨areaIndex (1,4,9),true,(69713/100000)⟩⟩, .regular ⟨.polynomial 39,[3, 357, 36],⟨areaIndex (0,2,8),true,(155449/500000)⟩⟩,
   .regular ⟨.polynomial 57,[321, 25, 9],⟨areaIndex (0,3,8),false,(48059/125000)⟩⟩, .regular ⟨.polynomial 42,[15, 352, 345],⟨areaIndex (1,2,3),true,(11979/31250)⟩⟩,
   .regular ⟨.polynomial 1,[354, 352, 5],⟨areaIndex (1,3,4),true,(320387/1000000)⟩⟩, .regular ⟨.polynomial 44,[343, 11, 333],⟨areaIndex (2,5,9),true,(320749/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(320749/1000000)⟩, ⟨areaIndex (1,3,4),true,(320387/1000000)⟩, ⟨areaIndex (1,2,3),true,(11979/31250)⟩,
   ⟨areaIndex (0,3,8),false,(48059/125000)⟩, ⟨areaIndex (0,2,8),true,(155449/500000)⟩, ⟨areaIndex (1,4,9),true,(69713/100000)⟩,
   ⟨areaIndex (0,4,9),true,(22407/31250)⟩, ⟨areaIndex (3,4,7),true,(134387/1000000)⟩, ⟨areaIndex (0,2,7),true,(120483/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(554099/1000000)⟩, ⟨areaIndex (0,8,9),false,(93299/200000)⟩, ⟨areaIndex (0,5,8),true,(164327/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[376, 0, 47, 21, 318],⟨areaIndex (0,2,5),true,(9887/62500)⟩⟩, .regular ⟨.polynomial 48,[0, 343, 366, 351, 277],⟨areaIndex (0,3,5),true,(62691/500000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 339, 364, 350, 5],⟨areaIndex (2,7,8),true,(48849/500000)⟩⟩, .regular ⟨.polynomial 10,[7, 338, 32, 348, 19],⟨areaIndex (2,8,9),true,(109671/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[366, 17, 33, 341, 7],⟨areaIndex (7,8,9),true,(487/5000)⟩⟩, .regular ⟨.polynomial 14,[340, 36, 34, 6, 11, 360, 326],⟨areaIndex (0,4,8),true,(280777/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[63, 361, 368, 363, 17, 362, 337],⟨areaIndex (5,7,8),true,(123297/1000000)⟩⟩, .regular ⟨.polynomial 15,[340, 8, 342, 364, 31, 362, 328],⟨areaIndex (4,5,8),true,(200973/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[360, 7, 370, 29, 38, 352, 17],⟨areaIndex (0,1,7),true,(458/3125)⟩⟩, .regular ⟨.polynomial 17,[346, 8, 371, 359, 42, 353, 18],⟨areaIndex (0,3,7),true,(193389/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 345, 347, 16, 372, 349, 29],⟨areaIndex (0,3,8),true,(36073/200000)⟩⟩, .regular ⟨.polynomial 19,[379, 6, 350, 373, 17, 348, 336],⟨areaIndex (4,7,8),true,(58599/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(58599/500000)⟩, ⟨areaIndex (0,3,8),true,(36073/200000)⟩, ⟨areaIndex (0,3,7),true,(193389/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(458/3125)⟩, ⟨areaIndex (4,5,8),true,(200973/1000000)⟩, ⟨areaIndex (5,7,8),true,(123297/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(280777/1000000)⟩, ⟨areaIndex (7,8,9),true,(487/5000)⟩, ⟨areaIndex (2,8,9),true,(109671/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(48849/500000)⟩, ⟨areaIndex (0,3,5),true,(62691/500000)⟩, ⟨areaIndex (0,2,5),true,(9887/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 61,[3, 2, 368],⟨areaIndex (0,1,3),true,(432949/1000000)⟩⟩, .regular ⟨.polynomial 54,[4, 375, 365],⟨areaIndex (0,1,8),true,(4157/12500)⟩⟩,
   .regular ⟨.polynomial 55,[376, 375, 9],⟨areaIndex (0,8,9),true,(1417/5000)⟩⟩, .regular ⟨.polynomial 24,[369, 367, 3],⟨areaIndex (1,4,8),true,(151599/500000)⟩⟩,
   .regular ⟨.polynomial 62,[364, 13, 353],⟨areaIndex (2,3,7),true,(141849/500000)⟩⟩, .regular ⟨.polynomial 26,[362, 13, 352],⟨areaIndex (2,4,9),true,(295671/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[355, 31, 13],⟨areaIndex (3,7,9),true,(61957/200000)⟩⟩, .regular ⟨.polynomial 28,[11, 354, 352],⟨areaIndex (4,5,9),true,(386973/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 30] ⟨areaIndex (0,1,9),true,(18091/100000)⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 36] ⟨areaIndex (0,1,4),true,(43523/250000)⟩,
   .regular ⟨.polynomial 33,[24],⟨areaIndex (1,2,5),true,(11979/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[40, 375, 385, 14, 21, 380, 326],⟨areaIndex (3,5,7),true,(62393/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(62393/250000)⟩, ⟨areaIndex (1,2,5),true,(11979/31250)⟩, ⟨areaIndex (0,1,4),true,(43523/250000)⟩,
   ⟨areaIndex (0,1,9),true,(18091/100000)⟩, ⟨areaIndex (4,5,9),true,(386973/1000000)⟩, ⟨areaIndex (3,7,9),true,(61957/200000)⟩,
   ⟨areaIndex (2,4,9),true,(295671/1000000)⟩, ⟨areaIndex (2,3,7),true,(141849/500000)⟩, ⟨areaIndex (1,4,8),true,(151599/500000)⟩,
   ⟨areaIndex (0,8,9),true,(1417/5000)⟩, ⟨areaIndex (0,1,8),true,(4157/12500)⟩, ⟨areaIndex (0,1,3),true,(432949/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[349, 5, 385, 14, 348, 363],⟨areaIndex (4,7,9),false,(271503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[350, 38, 10, 14, 403, 27, 383],⟨areaIndex (1,2,8),true,(197529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[350, 361, 11, 20, 356, 355],⟨areaIndex (0,1,8),false,(312507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[351, 362, 12, 21, 351],⟨areaIndex (0,4,8),false,(503737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[352, 363, 13, 22, 6, 348],⟨areaIndex (1,4,8),false,(243657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[353, 364, 14, 23, 8, 34],⟨areaIndex (1,8,9),true,(60897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[354, 365, 15, 24, 396, 369],⟨areaIndex (3,8,9),true,(29851/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[2, 19, 383, 385, 389, 13, 27],⟨areaIndex (2,7,9),true,(134859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[352, 367, 2, 16, 11, 356],⟨areaIndex (0,8,9),false,(466443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[353, 368, 3, 17, 10, 309, 347],⟨areaIndex (2,5,8),false,(554049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[311, 10, 378, 17, 407, 33],⟨areaIndex (0,2,7),true,(377/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[1, 28, 32, 379, 386, 377, 375],⟨areaIndex (3,4,7),true,(16799/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16799/125000)⟩, ⟨areaIndex (0,2,7),true,(377/3125)⟩, ⟨areaIndex (2,5,8),false,(554049/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(466443/1000000)⟩, ⟨areaIndex (2,7,9),true,(134859/1000000)⟩, ⟨areaIndex (3,8,9),true,(29851/250000)⟩,
   ⟨areaIndex (1,8,9),true,(60897/250000)⟩, ⟨areaIndex (1,4,8),false,(243657/500000)⟩, ⟨areaIndex (0,4,8),false,(503737/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(312507/500000)⟩, ⟨areaIndex (1,2,8),true,(197529/1000000)⟩, ⟨areaIndex (4,7,9),false,(271503/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 36,[398, 24],⟨areaIndex (0,4,9),true,(89631/125000)⟩⟩, .regular ⟨.polynomial 56,[389, 32],⟨areaIndex (1,4,9),true,(2789/4000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 400, 35],⟨areaIndex (0,2,8),true,(155669/500000)⟩⟩, .regular ⟨.polynomial 57,[364, 24, 8],⟨areaIndex (0,3,8),false,(384333/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 395, 388],⟨areaIndex (1,2,3),true,(383529/1000000)⟩⟩, .regular ⟨.polynomial 1,[397, 395, 5],⟨areaIndex (1,3,4),true,(40049/125000)⟩⟩,
   .regular ⟨.polynomial 44,[386, 10, 376],⟨areaIndex (2,5,9),true,(320859/1000000)⟩⟩, .regular ⟨.polynomial 47,[419, 0, 90, 20, 361],⟨areaIndex (0,2,5),true,(79173/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 386, 409, 394, 320],⟨areaIndex (0,3,5),true,(62701/500000)⟩⟩, .regular ⟨.polynomial 58,[6, 382, 407, 393, 5],⟨areaIndex (2,7,8),true,(1223/12500)⟩⟩,
   .regular ⟨.polynomial 10,[7, 381, 31, 391, 18],⟨areaIndex (2,8,9),true,(549/5000)⟩⟩, .regular ⟨.polynomial 59,[409, 16, 32, 384, 7],⟨areaIndex (7,8,9),true,(97469/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(97469/1000000)⟩, ⟨areaIndex (2,8,9),true,(549/5000)⟩, ⟨areaIndex (2,7,8),true,(1223/12500)⟩,
   ⟨areaIndex (0,3,5),true,(62701/500000)⟩, ⟨areaIndex (0,2,5),true,(79173/500000)⟩, ⟨areaIndex (2,5,9),true,(320859/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(40049/125000)⟩, ⟨areaIndex (1,2,3),true,(383529/1000000)⟩, ⟨areaIndex (0,3,8),false,(384333/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(155669/500000)⟩, ⟨areaIndex (1,4,9),true,(2789/4000)⟩, ⟨areaIndex (0,4,9),true,(89631/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 14,[383, 35, 33, 6, 11, 403, 369],⟨areaIndex (0,4,8),true,(70229/250000)⟩⟩, .regular ⟨.polynomial 15,[382, 7, 384, 406, 29, 404, 370],⟨areaIndex (4,5,8),true,(100487/500000)⟩⟩,
   .regular ⟨.polynomial 52,[402, 6, 412, 27, 36, 394, 16],⟨areaIndex (0,1,7),true,(18343/125000)⟩⟩, .regular ⟨.polynomial 17,[388, 7, 413, 401, 40, 395, 17],⟨areaIndex (0,3,7),true,(38693/200000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 387, 389, 15, 414, 391, 27],⟨areaIndex (0,3,8),true,(5639/31250)⟩⟩, .regular ⟨.polynomial 19,[421, 5, 392, 415, 16, 390, 378],⟨areaIndex (4,7,8),true,(29303/250000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 2, 410],⟨areaIndex (0,1,3),true,(433209/1000000)⟩⟩, .regular ⟨.polynomial 54,[4, 417, 407],⟨areaIndex (0,1,8),true,(41593/125000)⟩⟩,
   .regular ⟨.polynomial 55,[418, 417, 8],⟨areaIndex (0,8,9),true,(283469/1000000)⟩⟩, .regular ⟨.polynomial 24,[411, 409, 3],⟨areaIndex (1,4,8),true,(75803/250000)⟩⟩,
   .regular ⟨.polynomial 62,[406, 12, 395],⟨areaIndex (2,3,7),true,(887/3125)⟩⟩, .regular ⟨.polynomial 26,[404, 12, 394],⟨areaIndex (2,4,9),true,(1479/5000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(1479/5000)⟩, ⟨areaIndex (2,3,7),true,(887/3125)⟩, ⟨areaIndex (1,4,8),true,(75803/250000)⟩,
   ⟨areaIndex (0,8,9),true,(283469/1000000)⟩, ⟨areaIndex (0,1,8),true,(41593/125000)⟩, ⟨areaIndex (0,1,3),true,(433209/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(29303/250000)⟩, ⟨areaIndex (0,3,8),true,(5639/31250)⟩, ⟨areaIndex (0,3,7),true,(38693/200000)⟩,
   ⟨areaIndex (0,1,7),true,(18343/125000)⟩, ⟨areaIndex (4,5,8),true,(100487/500000)⟩, ⟨areaIndex (0,4,8),true,(70229/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 27,[397, 29, 12],⟨areaIndex (3,7,9),true,(309873/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 396, 394],⟨areaIndex (4,5,9),true,(193487/500000)⟩⟩,
   .support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [6, 29] ⟨areaIndex (0,1,9),true,(181027/1000000)⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [7, 34] ⟨areaIndex (0,1,4),true,(87119/500000)⟩,
   .regular ⟨.polynomial 33,[23],⟨areaIndex (1,2,5),true,(383529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[38, 417, 427, 14, 20, 422, 368],⟨areaIndex (3,5,7),true,(62403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[391, 5, 427, 14, 390, 405],⟨areaIndex (4,7,9),false,(542921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[392, 36, 10, 14, 445, 26, 425],⟨areaIndex (1,2,8),true,(197627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[392, 403, 11, 19, 398, 397],⟨areaIndex (0,1,8),false,(156253/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[393, 404, 12, 20, 393],⟨areaIndex (0,4,8),false,(125917/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[394, 405, 13, 21, 6, 390],⟨areaIndex (1,4,8),false,(487229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[395, 406, 14, 22, 8, 33],⟨areaIndex (1,8,9),true,(121847/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(121847/500000)⟩, ⟨areaIndex (1,4,8),false,(487229/1000000)⟩, ⟨areaIndex (0,4,8),false,(125917/250000)⟩,
   ⟨areaIndex (0,1,8),false,(156253/250000)⟩, ⟨areaIndex (1,2,8),true,(197627/1000000)⟩, ⟨areaIndex (4,7,9),false,(542921/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(62403/250000)⟩, ⟨areaIndex (1,2,5),true,(383529/1000000)⟩, ⟨areaIndex (0,1,4),true,(87119/500000)⟩,
   ⟨areaIndex (0,1,9),true,(181027/1000000)⟩, ⟨areaIndex (4,5,9),true,(193487/500000)⟩, ⟨areaIndex (3,7,9),true,(309873/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[396, 407, 15, 23, 438, 411],⟨areaIndex (3,8,9),true,(23883/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[40, 25, 434, 435, 438, 23, 11],⟨areaIndex (4,5,7),true,(8657/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 20, 426, 428, 432, 14, 27],⟨areaIndex (2,7,9),true,(33729/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[395, 410, 3, 17, 451, 440, 122],⟨areaIndex (0,5,8),true,(10271/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[396, 411, 4, 18, 13, 400],⟨areaIndex (0,8,9),false,(466417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[397, 412, 5, 19, 12, 353, 391],⟨areaIndex (2,5,8),false,(22161/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[355, 12, 422, 19, 451, 34],⟨areaIndex (0,2,7),true,(120713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[1, 72, 33, 423, 430, 421, 419],⟨areaIndex (3,4,7),true,(134393/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[442, 26],⟨areaIndex (0,4,9),true,(358531/500000)⟩⟩, .regular ⟨.polynomial 56,[433, 33],⟨areaIndex (1,4,9),true,(697319/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 444, 36],⟨areaIndex (0,2,8),true,(311553/1000000)⟩⟩, .regular ⟨.polynomial 57,[408, 26, 10],⟨areaIndex (0,3,8),false,(384253/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(384253/1000000)⟩, ⟨areaIndex (0,2,8),true,(311553/1000000)⟩, ⟨areaIndex (1,4,9),true,(697319/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(358531/500000)⟩, ⟨areaIndex (3,4,7),true,(134393/1000000)⟩, ⟨areaIndex (0,2,7),true,(120713/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(22161/40000)⟩, ⟨areaIndex (0,8,9),false,(466417/1000000)⟩, ⟨areaIndex (0,5,8),true,(10271/62500)⟩,
   ⟨areaIndex (2,7,9),true,(33729/250000)⟩, ⟨areaIndex (4,5,7),true,(8657/50000)⟩, ⟨areaIndex (3,8,9),true,(23883/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 42,[16, 439, 432],⟨areaIndex (1,2,3),true,(383627/1000000)⟩⟩, .regular ⟨.polynomial 1,[441, 439, 5],⟨areaIndex (1,3,4),true,(320393/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[432, 430, 12],⟨areaIndex (2,4,5),true,(17957/50000)⟩⟩, .regular ⟨.polynomial 44,[431, 12, 421],⟨areaIndex (2,5,9),true,(80229/250000)⟩⟩,
   .regular ⟨.polynomial 47,[464, 0, 135, 23, 406],⟨areaIndex (0,2,5),true,(79209/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 431, 454, 439, 365],⟨areaIndex (0,3,5),true,(31353/250000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 427, 452, 438, 6],⟨areaIndex (2,7,8),true,(97913/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 426, 34, 436, 21],⟨areaIndex (2,8,9),true,(27467/250000)⟩⟩,
   .regular ⟨.polynomial 59,[454, 19, 35, 429, 8],⟨areaIndex (7,8,9),true,(97509/1000000)⟩⟩, .regular ⟨.polynomial 14,[428, 38, 36, 7, 12, 448, 414],⟨areaIndex (0,4,8),true,(35123/125000)⟩⟩,
   .regular ⟨.polynomial 51,[151, 449, 456, 451, 18, 450, 425],⟨areaIndex (5,7,8),true,(61649/500000)⟩⟩, .regular ⟨.polynomial 52,[447, 6, 457, 30, 39, 439, 17],⟨areaIndex (0,1,7),true,(146827/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(146827/1000000)⟩, ⟨areaIndex (5,7,8),true,(61649/500000)⟩, ⟨areaIndex (0,4,8),true,(35123/125000)⟩,
   ⟨areaIndex (7,8,9),true,(97509/1000000)⟩, ⟨areaIndex (2,8,9),true,(27467/250000)⟩, ⟨areaIndex (2,7,8),true,(97913/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(31353/250000)⟩, ⟨areaIndex (0,2,5),true,(79209/500000)⟩, ⟨areaIndex (2,5,9),true,(80229/250000)⟩,
   ⟨areaIndex (2,4,5),true,(17957/50000)⟩, ⟨areaIndex (1,3,4),true,(320393/1000000)⟩, ⟨areaIndex (1,2,3),true,(383627/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 17,[433, 7, 458, 446, 43, 440, 18],⟨areaIndex (0,3,7),true,(193499/1000000)⟩⟩, .regular ⟨.polynomial 53,[0, 432, 434, 16, 459, 436, 30],⟨areaIndex (0,3,8),true,(36097/200000)⟩⟩,
   .regular ⟨.polynomial 19,[466, 5, 437, 460, 17, 435, 423],⟨areaIndex (4,7,8),true,(5861/50000)⟩⟩, .regular ⟨.polynomial 61,[3, 2, 455],⟨areaIndex (0,1,3),true,(216663/500000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 462, 452],⟨areaIndex (0,1,8),true,(332827/1000000)⟩⟩, .regular ⟨.polynomial 55,[463, 462, 8],⟨areaIndex (0,8,9),true,(283509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[456, 454, 3],⟨areaIndex (1,4,8),true,(15161/50000)⟩⟩, .regular ⟨.polynomial 25,[0, 423, 438],⟨areaIndex (1,8,9),false,(487363/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[452, 13, 441],⟨areaIndex (2,3,7),true,(283913/1000000)⟩⟩, .regular ⟨.polynomial 26,[450, 13, 440],⟨areaIndex (2,4,9),true,(73967/250000)⟩⟩,
   .regular ⟨.polynomial 64,[450, 15, 11],⟨areaIndex (2,5,8),true,(314211/1000000)⟩⟩, .regular ⟨.polynomial 27,[444, 34, 14],⟨areaIndex (3,7,9),true,(77481/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(77481/250000)⟩, ⟨areaIndex (2,5,8),true,(314211/1000000)⟩, ⟨areaIndex (2,4,9),true,(73967/250000)⟩,
   ⟨areaIndex (2,3,7),true,(283913/1000000)⟩, ⟨areaIndex (1,8,9),false,(487363/1000000)⟩, ⟨areaIndex (1,4,8),true,(15161/50000)⟩,
   ⟨areaIndex (0,8,9),true,(283509/1000000)⟩, ⟨areaIndex (0,1,8),true,(332827/1000000)⟩, ⟨areaIndex (0,1,3),true,(216663/500000)⟩,
   ⟨areaIndex (4,7,8),true,(5861/50000)⟩, ⟨areaIndex (0,3,8),true,(36097/200000)⟩, ⟨areaIndex (0,3,7),true,(193499/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [7, 31] ⟨areaIndex (0,1,9),true,(4527/25000)⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [8, 38] ⟨areaIndex (0,1,4),true,(174309/1000000)⟩,
   .regular ⟨.polynomial 33,[25],⟨areaIndex (1,2,5),true,(383627/1000000)⟩⟩, .regular ⟨.polynomial 35,[24],⟨areaIndex (2,3,4),false,(32043/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[43, 464, 474, 16, 22, 469, 415],⟨areaIndex (3,5,7),true,(249631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[438, 5, 474, 16, 437, 452],⟨areaIndex (4,7,9),false,(542883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[439, 41, 12, 16, 492, 29, 472],⟨areaIndex (1,2,8),true,(197677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[439, 450, 13, 21, 445, 444],⟨areaIndex (0,1,8),false,(62501/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[440, 451, 14, 22, 440],⟨areaIndex (0,4,8),false,(125907/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[441, 452, 15, 23, 7, 437],⟨areaIndex (1,4,8),false,(487181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[442, 453, 16, 24, 9, 36],⟨areaIndex (1,8,9),true,(243753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[443, 454, 17, 25, 485, 458],⟨areaIndex (3,8,9),true,(59711/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(59711/500000)⟩, ⟨areaIndex (1,8,9),true,(243753/1000000)⟩, ⟨areaIndex (1,4,8),false,(487181/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(125907/250000)⟩, ⟨areaIndex (0,1,8),false,(62501/100000)⟩, ⟨areaIndex (1,2,8),true,(197677/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(542883/1000000)⟩, ⟨areaIndex (3,5,7),true,(249631/1000000)⟩, ⟨areaIndex (2,3,4),false,(32043/50000)⟩,
   ⟨areaIndex (1,2,5),true,(383627/1000000)⟩, ⟨areaIndex (0,1,4),true,(174309/1000000)⟩, ⟨areaIndex (0,1,9),true,(4527/25000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[43, 27, 481, 482, 485, 70, 58],⟨areaIndex (4,5,7),true,(34629/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[3, 22, 473, 475, 479, 15, 29],⟨areaIndex (2,7,9),true,(67473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[442, 457, 3, 19, 13, 446],⟨areaIndex (0,8,9),false,(466403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[443, 458, 4, 20, 12, 399, 437],⟨areaIndex (2,5,8),false,(277007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[401, 11, 468, 19, 497, 35],⟨areaIndex (0,2,7),true,(30187/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[402, 428, 18, 473, 13, 438],⟨areaIndex (3,4,8),false,(372223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 31, 35, 470, 477, 468, 466],⟨areaIndex (3,4,7),true,(26879/200000)⟩⟩, .regular ⟨.polynomial 36,[489, 28],⟨areaIndex (0,4,9),true,(71707/100000)⟩⟩,
   .regular ⟨.polynomial 56,[480, 35],⟨areaIndex (1,4,9),true,(697359/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 491, 38],⟨areaIndex (0,2,8),true,(311661/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[455, 28, 10],⟨areaIndex (0,3,8),false,(192103/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 486, 479],⟨areaIndex (1,2,3),true,(383677/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(383677/1000000)⟩, ⟨areaIndex (0,3,8),false,(192103/500000)⟩, ⟨areaIndex (0,2,8),true,(311661/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(697359/1000000)⟩, ⟨areaIndex (0,4,9),true,(71707/100000)⟩, ⟨areaIndex (3,4,7),true,(26879/200000)⟩,
   ⟨areaIndex (3,4,8),false,(372223/1000000)⟩, ⟨areaIndex (0,2,7),true,(30187/250000)⟩, ⟨areaIndex (2,5,8),false,(277007/500000)⟩,
   ⟨areaIndex (0,8,9),false,(466403/1000000)⟩, ⟨areaIndex (2,7,9),true,(67473/500000)⟩, ⟨areaIndex (4,5,7),true,(34629/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 1,[488, 486, 5],⟨areaIndex (1,3,4),true,(64079/200000)⟩⟩, .regular ⟨.polynomial 63,[479, 477, 12],⟨areaIndex (2,4,5),true,(71829/200000)⟩⟩,
   .regular ⟨.polynomial 44,[478, 12, 468],⟨areaIndex (2,5,9),true,(160473/500000)⟩⟩, .regular ⟨.polynomial 65,[3, 479, 24, 30, 412],⟨areaIndex (1,2,7),true,(6377/40000)⟩⟩,
   .regular ⟨.polynomial 47,[512, 1, 183, 25, 454],⟨areaIndex (0,2,5),true,(158453/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 479, 502, 487, 413],⟨areaIndex (0,3,5),true,(15677/125000)⟩⟩,
   .regular ⟨.polynomial 66,[27, 476, 495, 3, 415],⟨areaIndex (1,5,9),true,(542131/1000000)⟩⟩, .regular ⟨.polynomial 58,[9, 476, 501, 487, 8],⟨areaIndex (2,7,8),true,(97951/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 475, 38, 485, 23],⟨areaIndex (2,8,9),true,(6869/62500)⟩⟩, .regular ⟨.polynomial 59,[503, 21, 39, 478, 10],⟨areaIndex (7,8,9),true,(24383/250000)⟩⟩,
   .regular ⟨.polynomial 11,[33, 477, 40, 13, 466],⟨areaIndex (1,8,9),true,(121883/500000)⟩⟩, .regular ⟨.polynomial 67,[40, 504, 478, 47, 14, 505, 39],⟨areaIndex (0,4,7),true,(218951/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(218951/1000000)⟩, ⟨areaIndex (1,8,9),true,(121883/500000)⟩, ⟨areaIndex (7,8,9),true,(24383/250000)⟩,
   ⟨areaIndex (2,8,9),true,(6869/62500)⟩, ⟨areaIndex (2,7,8),true,(97951/1000000)⟩, ⟨areaIndex (1,5,9),true,(542131/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(15677/125000)⟩, ⟨areaIndex (0,2,5),true,(158453/1000000)⟩, ⟨areaIndex (1,2,7),true,(6377/40000)⟩,
   ⟨areaIndex (2,5,9),true,(160473/500000)⟩, ⟨areaIndex (2,4,5),true,(71829/200000)⟩, ⟨areaIndex (1,3,4),true,(64079/200000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 14,[479, 44, 42, 11, 16, 499, 465],⟨areaIndex (0,4,8),true,(14051/50000)⟩⟩, .regular ⟨.polynomial 15,[478, 12, 480, 502, 83, 500, 466],⟨areaIndex (4,5,8),true,(8039/40000)⟩⟩,
   .regular ⟨.polynomial 52,[498, 9, 508, 35, 45, 490, 22],⟨areaIndex (0,1,7),true,(73433/500000)⟩⟩, .regular ⟨.polynomial 17,[484, 10, 509, 497, 49, 491, 23],⟨areaIndex (0,3,7),true,(38703/200000)⟩⟩,
   .regular ⟨.polynomial 53,[0, 483, 485, 20, 510, 487, 34],⟨areaIndex (0,3,8),true,(180501/1000000)⟩⟩, .regular ⟨.polynomial 19,[517, 7, 488, 511, 21, 486, 474],⟨areaIndex (4,7,8),true,(4689/40000)⟩⟩,
   .regular ⟨.polynomial 61,[3, 2, 506],⟨areaIndex (0,1,3),true,(433381/1000000)⟩⟩, .regular ⟨.polynomial 54,[4, 513, 503],⟨areaIndex (0,1,8),true,(166433/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 477, 513],⟨areaIndex (3,7,9),false,(250311/500000)⟩⟩, .regular ⟨.polynomial 55,[515, 514, 11],⟨areaIndex (0,8,9),true,(70883/250000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 508, 500],⟨areaIndex (1,2,4),true,(13817/40000)⟩⟩, .regular ⟨.polynomial 69,[510, 37, 29],⟨areaIndex (1,3,4),false,(191601/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(191601/250000)⟩, ⟨areaIndex (1,2,4),true,(13817/40000)⟩, ⟨areaIndex (0,8,9),true,(70883/250000)⟩,
   ⟨areaIndex (3,7,9),false,(250311/500000)⟩, ⟨areaIndex (0,1,8),true,(166433/500000)⟩, ⟨areaIndex (0,1,3),true,(433381/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(4689/40000)⟩, ⟨areaIndex (0,3,8),true,(180501/1000000)⟩, ⟨areaIndex (0,3,7),true,(38703/200000)⟩,
   ⟨areaIndex (0,1,7),true,(73433/500000)⟩, ⟨areaIndex (4,5,8),true,(8039/40000)⟩, ⟨areaIndex (0,4,8),true,(14051/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 70,[511, 13, 36],⟨areaIndex (1,3,9),true,(114047/250000)⟩⟩, .regular ⟨.polynomial 24,[511, 509, 7],⟨areaIndex (1,4,8),true,(12129/40000)⟩⟩,
   .regular ⟨.polynomial 62,[506, 18, 495],⟨areaIndex (2,3,7),true,(283951/1000000)⟩⟩, .regular ⟨.polynomial 26,[504, 18, 494],⟨areaIndex (2,4,9),true,(9247/31250)⟩⟩,
   .regular ⟨.polynomial 64,[504, 20, 65],⟨areaIndex (2,5,8),true,(314249/1000000)⟩⟩, .regular ⟨.polynomial 27,[498, 41, 19],⟨areaIndex (3,7,9),true,(154977/500000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 497, 495],⟨areaIndex (4,5,9),true,(15479/40000)⟩⟩, .regular ⟨.polynomial 29,[13, 498, 21],⟨areaIndex (4,7,9),true,(307757/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 41] ⟨areaIndex (0,1,9),true,(90553/500000)⟩, .regular ⟨.polynomial 33,[33],⟨areaIndex (1,2,5),true,(383677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[50, 518, 528, 19, 28, 523, 469],⟨areaIndex (3,5,7),true,(249639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[492, 5, 528, 19, 492],⟨areaIndex (0,3,7),false,(384183/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(384183/1000000)⟩, ⟨areaIndex (3,5,7),true,(249639/1000000)⟩, ⟨areaIndex (1,2,5),true,(383677/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(90553/500000)⟩, ⟨areaIndex (4,7,9),true,(307757/1000000)⟩, ⟨areaIndex (4,5,9),true,(15479/40000)⟩,
   ⟨areaIndex (3,7,9),true,(154977/500000)⟩, ⟨areaIndex (2,5,8),true,(314249/1000000)⟩, ⟨areaIndex (2,4,9),true,(9247/31250)⟩,
   ⟨areaIndex (2,3,7),true,(283951/1000000)⟩, ⟨areaIndex (1,4,8),true,(12129/40000)⟩, ⟨areaIndex (1,3,9),true,(114047/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[493, 6, 529, 20, 492, 507],⟨areaIndex (4,7,9),false,(108573/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[494, 49, 15, 20, 494],⟨areaIndex (0,3,8),false,(384183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[494, 505, 16, 25, 5, 41],⟨areaIndex (1,8,9),true,(243787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[495, 506, 17, 26, 537, 510],⟨areaIndex (3,8,9),true,(59713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,2,9, true⟩,[493, 0, 1, 527, 494, 489],⟨areaIndex (2,8,9),false,(8737/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[493, 508, 2, 15, 8, 497],⟨areaIndex (0,8,9),false,(93279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[494, 509, 3, 16, 8, 450, 488],⟨areaIndex (2,5,8),false,(69251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, true⟩,[495, 510, 4, 17, 36, 487],⟨areaIndex (5,8,9),false,(168621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[453, 9, 520, 17, 549, 39],⟨areaIndex (0,2,7),true,(60383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[454, 10, 521, 18, 491, 515],⟨areaIndex (5,7,9),false,(273367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, true⟩,[455, 481, 17, 526, 454, 491],⟨areaIndex (4,5,8),false,(230879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[4, 84, 39, 523, 6, 3],⟨areaIndex (7,8,9),false,(133899/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(133899/500000)⟩, ⟨areaIndex (4,5,8),false,(230879/500000)⟩, ⟨areaIndex (5,7,9),false,(273367/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(60383/500000)⟩, ⟨areaIndex (5,8,9),false,(168621/500000)⟩, ⟨areaIndex (2,5,8),false,(69251/125000)⟩,
   ⟨areaIndex (0,8,9),false,(93279/200000)⟩, ⟨areaIndex (2,8,9),false,(8737/31250)⟩, ⟨areaIndex (3,8,9),true,(59713/500000)⟩,
   ⟨areaIndex (1,8,9),true,(243787/1000000)⟩, ⟨areaIndex (0,3,8),false,(384183/1000000)⟩, ⟨areaIndex (4,7,9),false,(108573/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(433381/1000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(73433/500000)⟩, ⟨areaIndex (0,1,9),true,(90553/500000)⟩,
   ⟨areaIndex (0,1,9),false,(1420288299/2000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,2,5),true,(158453/1000000)⟩, ⟨areaIndex (0,2,7),true,(60383/500000)⟩, ⟨areaIndex (0,2,9),false,(2337138237/5000000000)⟩,
   ⟨areaIndex (0,3,7),true,(38703/200000)⟩, ⟨areaIndex (0,3,7),false,(384183/1000000)⟩, ⟨areaIndex (0,3,8),true,(180501/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(384183/1000000)⟩, ⟨areaIndex (0,4,7),true,(218951/1000000)⟩, ⟨areaIndex (0,4,8),true,(14051/50000)⟩,
   ⟨areaIndex (0,4,9),true,(71707/100000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,9),true,(300879/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(70883/250000)⟩,
   ⟨areaIndex (0,8,9),false,(93279/200000)⟩, ⟨areaIndex (1,2,3),true,(383677/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,2,4),true,(13817/40000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(64079/200000)⟩,
   ⟨areaIndex (1,3,4),false,(191601/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(114047/250000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(12129/40000)⟩, ⟨areaIndex (1,4,9),false,(883582175883/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(183363607/200000000)⟩,
   ⟨areaIndex (2,3,5),true,(813863/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(180130792491/500000000000)⟩, ⟨areaIndex (2,4,5),true,(71829/200000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(9247/31250)⟩, ⟨areaIndex (2,4,9),false,(13290777/25000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(314249/1000000)⟩, ⟨areaIndex (2,5,8),false,(69251/125000)⟩,
   ⟨areaIndex (2,8,9),true,(6869/62500)⟩, ⟨areaIndex (3,4,7),true,(26879/200000)⟩, ⟨areaIndex (3,4,9),true,(143085308779/1000000000000)⟩,
   ⟨areaIndex (3,5,9),true,(600863/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(154977/500000)⟩,
   ⟨areaIndex (3,7,9),false,(250311/500000)⟩, ⟨areaIndex (4,5,8),true,(8039/40000)⟩, ⟨areaIndex (4,5,8),false,(230879/500000)⟩,
   ⟨areaIndex (4,5,9),true,(15479/40000)⟩, ⟨areaIndex (4,5,9),false,(357436349/500000000)⟩, ⟨areaIndex (4,7,9),true,(307757/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(108573/200000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),false,(273367/1000000)⟩, ⟨areaIndex (7,8,9),true,(24383/250000)⟩, ⟨areaIndex (7,8,9),false,(133899/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmppStage0
