module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmmpStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(357436349/500000000)⟩, ⟨areaIndex (3,5,9),false,(407270469/500000000)⟩, ⟨areaIndex (3,4,9),false,(330464001951/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(286599441/500000000)⟩, ⟨areaIndex (2,5,8),false,(171432300323/250000000000)⟩, ⟨areaIndex (2,3,5),false,(474782399/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(183363607/200000000)⟩, ⟨areaIndex (1,5,8),false,(83100194821/100000000000)⟩, ⟨areaIndex (1,4,9),false,(883582175883/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(821497629883/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(109483/200000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(76360788849/125000000000)⟩, ⟨areaIndex (0,2,4),false,(86722820027/100000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(600863/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(178502370117/1000000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (407270469/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (330464001951/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474782399/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (821497629883/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (109483/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (76360788849/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (86722820027/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (600863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (178502370117/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 2 0 3 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 0 3 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,3) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,1,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,3) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,7,9) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 7 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 3 4 5 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 1 3 7 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 8 9 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 0 1 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 8 9 2 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,1,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 51, 58, 56, 15],⟨areaIndex (0,3,7),true,(119811/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 51, 58, 0, 15],⟨areaIndex (0,2,7),true,(96151/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 45, 63, 47, 9],⟨areaIndex (0,1,3),true,(283653/1000000)⟩⟩, .regular ⟨.polynomial 3,[48, 44, 47, 45, 13],⟨areaIndex (1,5,7),true,(112343/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 40, 64, 50, 16],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 42, 65, 48, 17],⟨areaIndex (0,3,8),true,(131011/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 43, 49, 45, 18],⟨areaIndex (3,5,8),true,(54531/250000)⟩⟩, .regular ⟨.polynomial 7,[46, 33, 43, 35, 8],⟨areaIndex (2,3,4),true,(144693/500000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 33, 60, 36, 8],⟨areaIndex (0,3,5),true,(3577/31250)⟩⟩, .regular ⟨.polynomial 9,[3, 55, 31, 72, 58, 57, 23],⟨areaIndex (1,2,8),true,(62679/500000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 57, 42, 54, 46, 6, 15],⟨areaIndex (1,7,9),true,(12147/125000)⟩⟩, .regular ⟨.polynomial 11,[35, 70, 62, 50, 5, 44, 15],⟨areaIndex (0,3,7),true,(70379/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(70379/500000)⟩, ⟨areaIndex (1,7,9),true,(12147/125000)⟩, ⟨areaIndex (1,2,8),true,(62679/500000)⟩,
   ⟨areaIndex (0,3,5),true,(3577/31250)⟩, ⟨areaIndex (2,3,4),true,(144693/500000)⟩, ⟨areaIndex (3,5,8),true,(54531/250000)⟩,
   ⟨areaIndex (0,3,8),true,(131011/1000000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,5,7),true,(112343/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(283653/1000000)⟩, ⟨areaIndex (0,2,7),true,(96151/1000000)⟩, ⟨areaIndex (0,3,7),true,(119811/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 32, 44, 39, 48, 33, 13],⟨areaIndex (2,4,8),true,(27079/200000)⟩⟩, .regular ⟨.polynomial 13,[4, 31, 38, 64, 65, 37, 27],⟨areaIndex (5,7,8),true,(117479/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 33, 42, 44, 49, 37, 19],⟨areaIndex (4,7,9),true,(59713/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 66, 46],⟨areaIndex (0,2,8),true,(282151/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 30, 66],⟨areaIndex (3,7,9),false,(553379/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 60, 54],⟨areaIndex (1,2,3),true,(155679/500000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 5, 45],⟨areaIndex (2,3,4),true,(64279/200000)⟩⟩, .regular ⟨.polynomial 19,[52, 50, 5],⟨areaIndex (2,5,8),true,(303479/1000000)⟩⟩,
   .support 20 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [72, 23] ⟨areaIndex (0,2,5),true,(122673/1000000)⟩, .support 21 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [82, 34] ⟨areaIndex (0,1,9),true,(25941/200000)⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(155679/500000)⟩⟩, .regular ⟨.polynomial 23,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(155679/500000)⟩, ⟨areaIndex (0,1,9),true,(25941/200000)⟩,
   ⟨areaIndex (0,2,5),true,(122673/1000000)⟩, ⟨areaIndex (2,5,8),true,(303479/1000000)⟩, ⟨areaIndex (2,3,4),true,(64279/200000)⟩,
   ⟨areaIndex (1,2,3),true,(155679/500000)⟩, ⟨areaIndex (3,7,9),false,(553379/1000000)⟩, ⟨areaIndex (0,2,8),true,(282151/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(59713/500000)⟩, ⟨areaIndex (5,7,8),true,(117479/1000000)⟩, ⟨areaIndex (2,4,8),true,(27079/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(135721/200000)⟩⟩, .regular ⟨.polynomial 24,[60],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[43, 63, 20, 10, 80, 61, 54],⟨areaIndex (4,5,8),true,(120359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[43, 61, 80, 25, 76, 56, 47],⟨areaIndex (7,8,9),true,(56473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[43, 59, 79, 26, 19, 67, 21],⟨areaIndex (3,5,7),true,(118627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[44, 60, 80, 27, 83, 64, 2],⟨areaIndex (4,5,7),true,(62811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[44, 52, 79, 24, 93, 12, 76],⟨areaIndex (1,2,8),true,(42599/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,0,9, true⟩,[43, 68, 74, 0, 9, 26, 45],⟨areaIndex (0,8,9),false,(272331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,1,5, false⟩,[44, 69, 75, 1, 43, 41],⟨areaIndex (1,5,8),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[45, 70, 76, 2, 75, 68, 61],⟨areaIndex (4,5,8),true,(64691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[42, 19, 23, 75, 96, 88, 86],⟨areaIndex (0,5,7),true,(112577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[2, 21, 75, 31, 81, 67, 64],⟨areaIndex (2,7,9),true,(113871/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(113871/1000000)⟩, ⟨areaIndex (0,5,7),true,(112577/1000000)⟩, ⟨areaIndex (4,5,8),true,(64691/500000)⟩,
   ⟨areaIndex (1,5,8),false,(414383/500000)⟩, ⟨areaIndex (0,8,9),false,(272331/500000)⟩, ⟨areaIndex (1,2,8),true,(42599/250000)⟩,
   ⟨areaIndex (4,5,7),true,(62811/500000)⟩, ⟨areaIndex (3,5,7),true,(118627/500000)⟩, ⟨areaIndex (7,8,9),true,(56473/500000)⟩,
   ⟨areaIndex (4,5,8),true,(120359/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(135721/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[12, 7, 69, 74, 13, 81],⟨areaIndex (1,5,7),true,(32979/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[13, 30, 17, 74, 13],⟨areaIndex (2,5,8),false,(148969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 24, 69, 71, 101, 100, 99],⟨areaIndex (0,1,7),true,(122029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[41, 59, 61, 66, 78, 74, 71],⟨areaIndex (2,5,8),true,(354261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[42, 60, 62, 67, 78, 74, 4],⟨areaIndex (2,7,8),true,(122109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[24, 13, 63, 65, 29, 96],⟨areaIndex (0,3,8),true,(2192/15625)⟩⟩,
   .regular ⟨.polynomial 25,[3, 30, 86],⟨areaIndex (0,1,3),true,(355787/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 94, 83],⟨areaIndex (0,1,8),true,(308029/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 94, 63],⟨areaIndex (0,5,9),true,(298577/1000000)⟩⟩, .regular ⟨.polynomial 28,[96, 95, 17],⟨areaIndex (0,8,9),true,(149473/500000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 89, 83],⟨areaIndex (1,2,3),true,(89099/250000)⟩⟩, .regular ⟨.polynomial 30,[84, 6, 71],⟨areaIndex (2,3,7),true,(308109/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(308109/1000000)⟩, ⟨areaIndex (1,2,3),true,(89099/250000)⟩, ⟨areaIndex (0,8,9),true,(149473/500000)⟩,
   ⟨areaIndex (0,5,9),true,(298577/1000000)⟩, ⟨areaIndex (0,1,8),true,(308029/1000000)⟩, ⟨areaIndex (0,1,3),true,(355787/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(2192/15625)⟩, ⟨areaIndex (2,7,8),true,(122109/1000000)⟩, ⟨areaIndex (2,5,8),true,(354261/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122029/1000000)⟩, ⟨areaIndex (2,5,8),false,(148969/250000)⟩, ⟨areaIndex (1,5,7),true,(32979/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[82, 81, 18],⟨areaIndex (2,4,5),true,(155811/500000)⟩⟩, .regular ⟨.polynomial 32,[82, 13, 68],⟨areaIndex (2,5,9),true,(299871/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[74, 72, 22],⟨areaIndex (3,7,9),true,(149473/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 101, 106, 102, 19],⟨areaIndex (0,3,7),true,(142453/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[112, 85, 31, 4, 28],⟨areaIndex (0,2,7),true,(1763/15625)⟩⟩, .regular ⟨.polynomial 36,[6, 13, 30, 90, 29],⟨areaIndex (1,2,8),true,(21391/125000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 91, 114, 97, 66],⟨areaIndex (0,3,8),true,(140677/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 80, 100, 91, 31],⟨areaIndex (1,3,9),true,(4993/15625)⟩⟩,
   .regular ⟨.polynomial 38,[118, 6, 11, 33, 62],⟨areaIndex (0,2,5),true,(131817/1000000)⟩⟩, .regular ⟨.polynomial 39,[0, 85, 111, 96, 32],⟨areaIndex (0,3,5),true,(129601/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 83, 8, 86, 34],⟨areaIndex (4,5,9),true,(59297/250000)⟩⟩, .regular ⟨.polynomial 41,[40, 24, 87, 6, 10, 7, 35],⟨areaIndex (0,4,7),true,(25101/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(25101/250000)⟩, ⟨areaIndex (4,5,9),true,(59297/250000)⟩, ⟨areaIndex (0,3,5),true,(129601/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(131817/1000000)⟩, ⟨areaIndex (1,3,9),true,(4993/15625)⟩, ⟨areaIndex (0,3,8),true,(140677/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(21391/125000)⟩, ⟨areaIndex (0,2,7),true,(1763/15625)⟩, ⟨areaIndex (0,3,7),true,(142453/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(149473/500000)⟩, ⟨areaIndex (2,5,9),true,(299871/1000000)⟩, ⟨areaIndex (2,4,5),true,(155811/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[26, 96, 80, 99, 1, 97, 34],⟨areaIndex (5,8,9),true,(152261/1000000)⟩⟩, .regular ⟨.polynomial 11,[85, 4, 112, 100, 6, 94, 23],⟨areaIndex (0,3,7),true,(3391/20000)⟩⟩,
   .regular ⟨.polynomial 43,[106, 12, 11, 39, 6, 95, 38],⟨areaIndex (1,7,9),true,(20767/125000)⟩⟩, .regular ⟨.polynomial 12,[102, 83, 13, 90, 99, 29, 64],⟨areaIndex (2,4,8),true,(35483/250000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 36, 89, 115, 19, 88, 78],⟨areaIndex (5,7,8),true,(1951/15625)⟩⟩, .regular ⟨.polynomial 14,[46, 84, 93, 29, 16, 14, 41],⟨areaIndex (4,7,9),true,(7367/50000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 5, 111, 95, 43, 88, 42],⟨areaIndex (1,8,9),true,(43801/250000)⟩⟩, .regular ⟨.polynomial 16,[5, 81, 117],⟨areaIndex (3,7,9),false,(524587/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 111, 105],⟨areaIndex (1,2,3),true,(44641/125000)⟩⟩, .regular ⟨.polynomial 45,[112, 2, 91],⟨areaIndex (1,3,9),true,(90301/250000)⟩⟩,
   .regular ⟨.polynomial 18,[107, 6, 97],⟨areaIndex (2,3,4),true,(81983/250000)⟩⟩, .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(44641/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(44641/125000)⟩, ⟨areaIndex (2,3,4),true,(81983/250000)⟩, ⟨areaIndex (1,3,9),true,(90301/250000)⟩,
   ⟨areaIndex (1,2,3),true,(44641/125000)⟩, ⟨areaIndex (3,7,9),false,(524587/1000000)⟩, ⟨areaIndex (1,8,9),true,(43801/250000)⟩,
   ⟨areaIndex (4,7,9),true,(7367/50000)⟩, ⟨areaIndex (5,7,8),true,(1951/15625)⟩, ⟨areaIndex (2,4,8),true,(35483/250000)⟩,
   ⟨areaIndex (1,7,9),true,(20767/125000)⟩, ⟨areaIndex (0,3,7),true,(3391/20000)⟩, ⟨areaIndex (5,8,9),true,(152261/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[1],⟨areaIndex (2,4,5),false,(168017/250000)⟩⟩, .regular ⟨.polynomial 24,[24],⟨areaIndex (2,3,4),false,(344189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[91, 26, 12, 21, 128, 25, 102],⟨areaIndex (4,5,7),true,(67309/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[91, 109, 15, 22, 29, 104, 95],⟨areaIndex (7,8,9),true,(23017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[91, 35, 127, 23, 18, 115, 69],⟨areaIndex (3,5,7),true,(250121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[91, 99, 31, 22, 140, 8, 123],⟨areaIndex (1,2,8),true,(6041/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[86, 12, 15, 119, 140, 132, 33],⟨areaIndex (0,5,7),true,(114637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[46, 14, 119, 42, 125, 29, 108],⟨areaIndex (2,7,9),true,(58107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[56, 3, 113, 32, 8, 125],⟨areaIndex (1,5,7),true,(90967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[57, 4, 114, 33, 57],⟨areaIndex (2,3,7),false,(563879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 106, 41, 119, 33, 110, 7],⟨areaIndex (4,5,8),true,(135921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[45, 18, 42, 116, 146, 145, 39],⟨areaIndex (0,1,7),true,(791/6250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(791/6250)⟩, ⟨areaIndex (4,5,8),true,(135921/1000000)⟩, ⟨areaIndex (2,3,7),false,(563879/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(90967/500000)⟩, ⟨areaIndex (2,7,9),true,(58107/500000)⟩, ⟨areaIndex (0,5,7),true,(114637/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(6041/31250)⟩, ⟨areaIndex (3,5,7),true,(250121/1000000)⟩, ⟨areaIndex (7,8,9),true,(23017/200000)⟩,
   ⟨areaIndex (4,5,7),true,(67309/500000)⟩, ⟨areaIndex (2,3,4),false,(344189/500000)⟩, ⟨areaIndex (2,4,5),false,(168017/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[86, 104, 106, 111, 36, 118, 4],⟨areaIndex (2,7,8),true,(63267/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[17, 9, 107, 109, 23, 140],⟨areaIndex (0,3,8),true,(38273/250000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 137, 126],⟨areaIndex (0,1,8),true,(3907/12500)⟩⟩, .regular ⟨.polynomial 27,[8, 137, 106],⟨areaIndex (0,5,9),true,(300637/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[139, 138, 12],⟨areaIndex (0,8,9),true,(60217/200000)⟩⟩, .regular ⟨.polynomial 29,[11, 132, 126],⟨areaIndex (1,2,3),true,(23707/62500)⟩⟩,
   .regular ⟨.polynomial 30,[127, 5, 114],⟨areaIndex (2,3,7),true,(156267/500000)⟩⟩, .regular ⟨.polynomial 31,[125, 124, 16],⟨areaIndex (2,4,5),true,(160309/500000)⟩⟩,
   .regular ⟨.polynomial 32,[125, 12, 111],⟨areaIndex (2,5,9),true,(151107/500000)⟩⟩, .regular ⟨.polynomial 33,[117, 115, 17],⟨areaIndex (3,7,9),true,(60217/200000)⟩⟩,
   .regular ⟨.polynomial 35,[154, 127, 37, 3, 70],⟨areaIndex (0,2,7),true,(116581/1000000)⟩⟩, .regular ⟨.polynomial 38,[157, 2, 7, 23, 101],⟨areaIndex (0,2,5),true,(147763/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(147763/1000000)⟩, ⟨areaIndex (0,2,7),true,(116581/1000000)⟩, ⟨areaIndex (3,7,9),true,(60217/200000)⟩,
   ⟨areaIndex (2,5,9),true,(151107/500000)⟩, ⟨areaIndex (2,4,5),true,(160309/500000)⟩, ⟨areaIndex (2,3,7),true,(156267/500000)⟩,
   ⟨areaIndex (1,2,3),true,(23707/62500)⟩, ⟨areaIndex (0,8,9),true,(60217/200000)⟩, ⟨areaIndex (0,5,9),true,(300637/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(3907/12500)⟩, ⟨areaIndex (0,3,8),true,(38273/250000)⟩, ⟨areaIndex (2,7,8),true,(63267/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[0, 124, 150, 135, 23],⟨areaIndex (0,3,5),true,(33267/250000)⟩⟩, .regular ⟨.polynomial 40,[5, 122, 4, 125, 73],⟨areaIndex (4,5,9),true,(60847/250000)⟩⟩,
   .regular ⟨.polynomial 41,[27, 19, 126, 3, 6, 36, 74],⟨areaIndex (0,4,7),true,(14167/125000)⟩⟩, .regular ⟨.polynomial 42,[16, 135, 119, 138, 1, 136, 25],⟨areaIndex (5,8,9),true,(161197/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[140, 4, 151, 28, 13, 133, 62],⟨areaIndex (0,1,7),true,(127581/1000000)⟩⟩, .regular ⟨.polynomial 11,[125, 5, 152, 140, 15, 134, 63],⟨areaIndex (0,3,7),true,(173977/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[146, 9, 8, 30, 32, 135, 78],⟨areaIndex (1,7,9),true,(7463/40000)⟩⟩, .regular ⟨.polynomial 12,[142, 123, 10, 130, 139, 20, 104],⟨areaIndex (2,4,8),true,(71473/500000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 28, 129, 155, 16, 128, 118],⟨areaIndex (5,7,8),true,(125967/1000000)⟩⟩, .regular ⟨.polynomial 14,[34, 124, 133, 25, 13, 11, 81],⟨areaIndex (4,7,9),true,(37993/250000)⟩⟩,
   .regular ⟨.polynomial 44,[16, 6, 151, 135, 34, 128, 82],⟨areaIndex (1,8,9),true,(187481/1000000)⟩⟩, .regular ⟨.polynomial 47,[135, 136, 15, 129, 146, 127, 33],⟨areaIndex (5,8,9),true,(20729/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(20729/125000)⟩, ⟨areaIndex (1,8,9),true,(187481/1000000)⟩, ⟨areaIndex (4,7,9),true,(37993/250000)⟩,
   ⟨areaIndex (5,7,8),true,(125967/1000000)⟩, ⟨areaIndex (2,4,8),true,(71473/500000)⟩, ⟨areaIndex (1,7,9),true,(7463/40000)⟩,
   ⟨areaIndex (0,3,7),true,(173977/1000000)⟩, ⟨areaIndex (0,1,7),true,(127581/1000000)⟩, ⟨areaIndex (5,8,9),true,(161197/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(14167/125000)⟩, ⟨areaIndex (4,5,9),true,(60847/250000)⟩, ⟨areaIndex (0,3,5),true,(33267/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 48,[7, 159, 148],⟨areaIndex (0,1,8),true,(313581/1000000)⟩⟩, .regular ⟨.polynomial 16,[7, 123, 159],⟨areaIndex (3,7,9),false,(3251/6250)⟩⟩,
   .regular ⟨.polynomial 45,[153, 3, 132],⟨areaIndex (1,3,9),true,(373481/1000000)⟩⟩, .regular ⟨.polynomial 18,[148, 7, 138],⟨areaIndex (2,3,4),true,(164473/500000)⟩⟩,
   .regular ⟨.polynomial 22,[22],⟨areaIndex (1,2,5),true,(23707/62500)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (2,4,5),false,(335527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[131, 23, 12, 19, 168, 22, 142],⟨areaIndex (4,5,7),true,(68731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[131, 149, 16, 20, 26, 144, 135],⟨areaIndex (7,8,9),true,(57657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[131, 31, 167, 21, 19, 155, 109],⟨areaIndex (3,5,7),true,(126471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[131, 139, 28, 31, 180, 27, 163],⟨areaIndex (1,2,8),true,(50629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[126, 12, 15, 159, 180, 172, 30],⟨areaIndex (0,5,7),true,(57427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[86, 14, 159, 38, 165, 26, 148],⟨areaIndex (2,7,9),true,(29119/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(29119/250000)⟩, ⟨areaIndex (0,5,7),true,(57427/500000)⟩, ⟨areaIndex (1,2,8),true,(50629/250000)⟩,
   ⟨areaIndex (3,5,7),true,(126471/500000)⟩, ⟨areaIndex (7,8,9),true,(57657/500000)⟩, ⟨areaIndex (4,5,7),true,(68731/500000)⟩,
   ⟨areaIndex (2,4,5),false,(335527/500000)⟩, ⟨areaIndex (1,2,5),true,(23707/62500)⟩, ⟨areaIndex (2,3,4),true,(164473/500000)⟩,
   ⟨areaIndex (1,3,9),true,(373481/1000000)⟩, ⟨areaIndex (3,7,9),false,(3251/6250)⟩, ⟨areaIndex (0,1,8),true,(313581/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[96, 3, 153, 29, 7, 165],⟨areaIndex (1,5,7),true,(189231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[97, 4, 154, 30, 97],⟨areaIndex (2,3,7),false,(280529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 146, 37, 159, 30, 150, 7],⟨areaIndex (4,5,8),true,(138099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[125, 143, 145, 150, 32, 157, 3],⟨areaIndex (2,7,8),true,(63597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[14, 8, 146, 148, 22, 179],⟨areaIndex (0,3,8),true,(77593/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 175, 144],⟨areaIndex (0,5,9),true,(150427/500000)⟩⟩,
   .regular ⟨.polynomial 28,[177, 176, 10],⟨areaIndex (0,8,9),true,(150657/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 170, 164],⟨areaIndex (1,2,3),true,(97129/250000)⟩⟩,
   .regular ⟨.polynomial 30,[165, 4, 152],⟨areaIndex (2,3,7),true,(156597/500000)⟩⟩, .regular ⟨.polynomial 31,[163, 162, 14],⟨areaIndex (2,4,5),true,(161731/500000)⟩⟩,
   .regular ⟨.polynomial 32,[163, 10, 149],⟨areaIndex (2,5,9),true,(75619/250000)⟩⟩, .regular ⟨.polynomial 33,[155, 153, 15],⟨areaIndex (3,7,9),true,(150657/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(150657/500000)⟩, ⟨areaIndex (2,5,9),true,(75619/250000)⟩, ⟨areaIndex (2,4,5),true,(161731/500000)⟩,
   ⟨areaIndex (2,3,7),true,(156597/500000)⟩, ⟨areaIndex (1,2,3),true,(97129/250000)⟩, ⟨areaIndex (0,8,9),true,(150657/500000)⟩,
   ⟨areaIndex (0,5,9),true,(150427/500000)⟩, ⟨areaIndex (0,3,8),true,(77593/500000)⟩, ⟨areaIndex (2,7,8),true,(63597/500000)⟩,
   ⟨areaIndex (4,5,8),true,(138099/1000000)⟩, ⟨areaIndex (2,3,7),false,(280529/500000)⟩, ⟨areaIndex (1,5,7),true,(189231/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 35,[192, 165, 36, 3, 108],⟨areaIndex (0,2,7),true,(122183/1000000)⟩⟩, .regular ⟨.polynomial 38,[195, 2, 7, 20, 139],⟨areaIndex (0,2,5),true,(155153/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[0, 162, 188, 173, 20],⟨areaIndex (0,3,5),true,(134293/1000000)⟩⟩, .regular ⟨.polynomial 41,[23, 16, 163, 2, 5, 33, 111],⟨areaIndex (0,4,7),true,(116227/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[176, 2, 187, 23, 27, 169, 98],⟨areaIndex (0,1,7),true,(33089/250000)⟩⟩, .regular ⟨.polynomial 11,[161, 3, 188, 176, 12, 170, 99],⟨areaIndex (0,3,7),true,(175457/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[182, 7, 6, 25, 27, 171, 114],⟨areaIndex (1,7,9),true,(4883/25000)⟩⟩, .regular ⟨.polynomial 12,[178, 159, 8, 166, 175, 16, 140],⟨areaIndex (2,4,8),true,(5729/40000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 24, 165, 191, 14, 164, 154],⟨areaIndex (5,7,8),true,(126211/1000000)⟩⟩, .regular ⟨.polynomial 14,[29, 160, 169, 21, 11, 9, 117],⟨areaIndex (4,7,9),true,(19141/125000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 34, 187, 171, 29, 164, 118],⟨areaIndex (1,8,9),true,(193377/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 194, 183],⟨areaIndex (0,1,8),true,(79589/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(79589/250000)⟩, ⟨areaIndex (1,8,9),true,(193377/1000000)⟩, ⟨areaIndex (4,7,9),true,(19141/125000)⟩,
   ⟨areaIndex (5,7,8),true,(126211/1000000)⟩, ⟨areaIndex (2,4,8),true,(5729/40000)⟩, ⟨areaIndex (1,7,9),true,(4883/25000)⟩,
   ⟨areaIndex (0,3,7),true,(175457/1000000)⟩, ⟨areaIndex (0,1,7),true,(33089/250000)⟩, ⟨areaIndex (0,4,7),true,(116227/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(134293/1000000)⟩, ⟨areaIndex (0,2,5),true,(155153/1000000)⟩, ⟨areaIndex (0,2,7),true,(122183/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[6, 158, 194],⟨areaIndex (3,7,9),false,(12967/25000)⟩⟩, .regular ⟨.polynomial 45,[188, 2, 167],⟨areaIndex (1,3,9),true,(379377/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[183, 6, 173],⟨areaIndex (2,3,4),true,(13169/40000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (1,2,5),true,(97129/250000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (2,4,5),false,(26831/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[166, 20, 11, 16, 203, 19, 177],⟨areaIndex (4,5,7),true,(173/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[166, 184, 14, 17, 23, 179, 170],⟨areaIndex (7,8,9),true,(115339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[166, 27, 202, 18, 16, 190, 144],⟨areaIndex (3,5,7),true,(63629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[166, 174, 25, 27, 215, 24, 198],⟨areaIndex (1,2,8),true,(103061/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[161, 11, 14, 194, 215, 207, 27],⟨areaIndex (0,5,7),true,(114877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[121, 13, 194, 33, 200, 23, 183],⟨areaIndex (2,7,9),true,(58253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[131, 3, 188, 26, 7, 200],⟨areaIndex (1,5,7),true,(24059/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(24059/125000)⟩, ⟨areaIndex (2,7,9),true,(58253/500000)⟩, ⟨areaIndex (0,5,7),true,(114877/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(103061/500000)⟩, ⟨areaIndex (3,5,7),true,(63629/250000)⟩, ⟨areaIndex (7,8,9),true,(115339/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(173/1250)⟩, ⟨areaIndex (2,4,5),false,(26831/40000)⟩, ⟨areaIndex (1,2,5),true,(97129/250000)⟩,
   ⟨areaIndex (2,3,4),true,(13169/40000)⟩, ⟨areaIndex (1,3,9),true,(379377/1000000)⟩, ⟨areaIndex (3,7,9),false,(12967/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[132, 4, 189, 27, 132],⟨areaIndex (2,3,7),false,(139871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[0, 181, 33, 194, 27, 185, 7],⟨areaIndex (4,5,8),true,(27771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[160, 178, 180, 185, 29, 192, 3],⟨areaIndex (2,7,8),true,(127291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[14, 8, 181, 183, 21, 214],⟨areaIndex (0,3,8),true,(77947/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 210, 179],⟨areaIndex (0,5,9),true,(300877/1000000)⟩⟩, .regular ⟨.polynomial 28,[212, 211, 10],⟨areaIndex (0,8,9),true,(301339/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 205, 199],⟨areaIndex (1,2,3),true,(196061/500000)⟩⟩, .regular ⟨.polynomial 30,[200, 4, 187],⟨areaIndex (2,3,7),true,(313291/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[198, 197, 14],⟨areaIndex (2,4,5),true,(811/2500)⟩⟩, .regular ⟨.polynomial 32,[198, 10, 184],⟨areaIndex (2,5,9),true,(151253/500000)⟩⟩,
   .regular ⟨.polynomial 33,[190, 188, 15],⟨areaIndex (3,7,9),true,(301339/1000000)⟩⟩, .regular ⟨.polynomial 35,[227, 200, 33, 3, 143],⟨areaIndex (0,2,7),true,(124751/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(124751/1000000)⟩, ⟨areaIndex (3,7,9),true,(301339/1000000)⟩, ⟨areaIndex (2,5,9),true,(151253/500000)⟩,
   ⟨areaIndex (2,4,5),true,(811/2500)⟩, ⟨areaIndex (2,3,7),true,(313291/1000000)⟩, ⟨areaIndex (1,2,3),true,(196061/500000)⟩,
   ⟨areaIndex (0,8,9),true,(301339/1000000)⟩, ⟨areaIndex (0,5,9),true,(300877/1000000)⟩, ⟨areaIndex (0,3,8),true,(77947/500000)⟩,
   ⟨areaIndex (2,7,8),true,(127291/1000000)⟩, ⟨areaIndex (4,5,8),true,(27771/200000)⟩, ⟨areaIndex (2,3,7),false,(139871/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[230, 2, 7, 20, 174],⟨areaIndex (0,2,5),true,(79093/500000)⟩⟩, .regular ⟨.polynomial 39,[0, 197, 223, 208, 20],⟨areaIndex (0,3,5),true,(13477/100000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 16, 198, 2, 5, 32, 146],⟨areaIndex (0,4,7),true,(29311/250000)⟩⟩, .regular ⟨.polynomial 46,[211, 2, 222, 23, 27, 204, 133],⟨areaIndex (0,1,7),true,(135011/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[196, 3, 223, 211, 12, 205, 134],⟨areaIndex (0,3,7),true,(176041/1000000)⟩⟩, .regular ⟨.polynomial 43,[217, 7, 6, 25, 27, 206, 149],⟨areaIndex (1,7,9),true,(49749/250000)⟩⟩,
   .regular ⟨.polynomial 12,[213, 194, 8, 201, 210, 16, 175],⟨areaIndex (2,4,8),true,(71657/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 24, 200, 226, 14, 199, 189],⟨areaIndex (5,7,8),true,(7893/62500)⟩⟩,
   .regular ⟨.polynomial 14,[29, 195, 204, 21, 11, 9, 152],⟨areaIndex (4,7,9),true,(153481/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 228, 217],⟨areaIndex (0,1,8),true,(321011/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 192, 228],⟨areaIndex (3,7,9),false,(32381/62500)⟩⟩, .regular ⟨.polynomial 18,[216, 4, 206],⟨areaIndex (2,3,4),true,(164657/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(164657/500000)⟩, ⟨areaIndex (3,7,9),false,(32381/62500)⟩, ⟨areaIndex (0,1,8),true,(321011/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(153481/1000000)⟩, ⟨areaIndex (5,7,8),true,(7893/62500)⟩, ⟨areaIndex (2,4,8),true,(71657/500000)⟩,
   ⟨areaIndex (1,7,9),true,(49749/250000)⟩, ⟨areaIndex (0,3,7),true,(176041/1000000)⟩, ⟨areaIndex (0,1,7),true,(135011/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(29311/250000)⟩, ⟨areaIndex (0,3,5),true,(13477/100000)⟩, ⟨areaIndex (0,2,5),true,(79093/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[17],⟨areaIndex (1,2,5),true,(196061/500000)⟩⟩, .regular ⟨.polynomial 24,[1],⟨areaIndex (2,4,5),false,(335343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[199, 18, 9, 14, 236, 17, 210],⟨areaIndex (4,5,7),true,(138737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[199, 217, 12, 15, 21, 212, 203],⟨areaIndex (7,8,9),true,(115341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[199, 25, 235, 16, 14, 223, 177],⟨areaIndex (3,5,7),true,(10207/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[199, 207, 23, 25, 248, 22, 231],⟨areaIndex (1,2,8),true,(25939/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[194, 9, 12, 227, 248, 240, 25],⟨areaIndex (0,5,7),true,(114879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[154, 11, 227, 31, 233, 21, 216],⟨areaIndex (2,7,9),true,(116509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[164, 3, 221, 24, 7, 233],⟨areaIndex (1,5,7),true,(193769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[191, 209, 211, 216, 25, 223, 1],⟨areaIndex (2,7,8),true,(25461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[11, 6, 212, 214, 17, 245],⟨areaIndex (0,3,8),true,(6247/40000)⟩⟩, .regular ⟨.polynomial 27,[4, 241, 210],⟨areaIndex (0,5,9),true,(300879/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(300879/1000000)⟩, ⟨areaIndex (0,3,8),true,(6247/40000)⟩, ⟨areaIndex (2,7,8),true,(25461/200000)⟩,
   ⟨areaIndex (1,5,7),true,(193769/1000000)⟩, ⟨areaIndex (2,7,9),true,(116509/1000000)⟩, ⟨areaIndex (0,5,7),true,(114879/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(25939/125000)⟩, ⟨areaIndex (3,5,7),true,(10207/40000)⟩, ⟨areaIndex (7,8,9),true,(115341/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(138737/1000000)⟩, ⟨areaIndex (2,4,5),false,(335343/500000)⟩, ⟨areaIndex (1,2,5),true,(196061/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[243, 242, 8],⟨areaIndex (0,8,9),true,(301341/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 236, 230],⟨areaIndex (1,2,3),true,(49189/125000)⟩⟩,
   .regular ⟨.polynomial 30,[231, 4, 218],⟨areaIndex (2,3,7),true,(62661/200000)⟩⟩, .regular ⟨.polynomial 31,[229, 228, 12],⟨areaIndex (2,4,5),true,(324737/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[229, 8, 215],⟨areaIndex (2,5,9),true,(302509/1000000)⟩⟩, .regular ⟨.polynomial 35,[257, 230, 28, 2, 173],⟨areaIndex (0,2,7),true,(62901/500000)⟩⟩,
   .regular ⟨.polynomial 38,[260, 1, 6, 17, 204],⟨areaIndex (0,2,5),true,(159371/1000000)⟩⟩, .regular ⟨.polynomial 39,[0, 227, 253, 238, 17],⟨areaIndex (0,3,5),true,(16869/125000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 13, 228, 2, 4, 27, 176],⟨areaIndex (0,4,7),true,(58819/500000)⟩⟩, .regular ⟨.polynomial 46,[241, 2, 252, 20, 23, 234, 163],⟨areaIndex (0,1,7),true,(68087/500000)⟩⟩,
   .regular ⟨.polynomial 11,[226, 3, 253, 241, 11, 235, 164],⟨areaIndex (0,3,7),true,(176269/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 19, 228, 254, 11, 227, 217],⟨areaIndex (5,7,8),true,(25263/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25263/200000)⟩, ⟨areaIndex (0,3,7),true,(176269/1000000)⟩, ⟨areaIndex (0,1,7),true,(68087/500000)⟩,
   ⟨areaIndex (0,4,7),true,(58819/500000)⟩, ⟨areaIndex (0,3,5),true,(16869/125000)⟩, ⟨areaIndex (0,2,5),true,(159371/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(62901/500000)⟩, ⟨areaIndex (2,5,9),true,(302509/1000000)⟩, ⟨areaIndex (2,4,5),true,(324737/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(62661/200000)⟩, ⟨areaIndex (1,2,3),true,(49189/125000)⟩, ⟨areaIndex (0,8,9),true,(301341/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 48,[2, 255, 244],⟨areaIndex (0,1,8),true,(161087/500000)⟩⟩, .regular ⟨.polynomial 16,[2, 219, 255],⟨areaIndex (3,7,9),false,(129467/250000)⟩⟩,
   .regular ⟨.polynomial 22,[12],⟨areaIndex (1,2,5),true,(49189/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[223, 241, 6, 9, 14, 236, 227],⟨areaIndex (7,8,9),true,(57671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[222, 230, 15, 17, 271, 14, 254],⟨areaIndex (1,2,8),true,(41609/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[176, 5, 249, 20, 255, 12, 238],⟨areaIndex (2,7,9),true,(11651/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[212, 230, 232, 237, 15, 244, 0],⟨areaIndex (2,7,8),true,(127307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[5, 3, 233, 235, 8, 266],⟨areaIndex (0,3,8),true,(31257/200000)⟩⟩,
   .regular ⟨.polynomial 28,[263, 262, 4],⟨areaIndex (0,8,9),true,(150671/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 256, 250],⟨areaIndex (1,2,3),true,(78809/200000)⟩⟩,
   .regular ⟨.polynomial 30,[251, 3, 238],⟨areaIndex (2,3,7),true,(313307/1000000)⟩⟩, .regular ⟨.polynomial 32,[248, 5, 234],⟨areaIndex (2,5,9),true,(30251/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(30251/100000)⟩, ⟨areaIndex (2,3,7),true,(313307/1000000)⟩, ⟨areaIndex (1,2,3),true,(78809/200000)⟩,
   ⟨areaIndex (0,8,9),true,(150671/500000)⟩, ⟨areaIndex (0,3,8),true,(31257/200000)⟩, ⟨areaIndex (2,7,8),true,(127307/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(11651/100000)⟩, ⟨areaIndex (1,2,8),true,(41609/200000)⟩, ⟨areaIndex (7,8,9),true,(57671/500000)⟩,
   ⟨areaIndex (1,2,5),true,(49189/125000)⟩, ⟨areaIndex (3,7,9),false,(129467/250000)⟩, ⟨areaIndex (0,1,8),true,(161087/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 38,[278, 0, 24, 9, 222],⟨areaIndex (0,2,5),true,(159827/1000000)⟩⟩, .regular ⟨.polynomial 46,[257, 0, 268, 10, 12, 250, 179],⟨areaIndex (0,1,7),true,(136643/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[242, 1, 269, 257, 6, 251, 180],⟨areaIndex (0,3,7),true,(88179/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 270, 259],⟨areaIndex (0,1,8),true,(322643/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 234, 270],⟨areaIndex (3,7,9),false,(517779/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (1,2,5),true,(78809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[236, 244, 9, 10, 285, 8, 268],⟨areaIndex (1,2,8),true,(208249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[2, 15, 245, 247, 4, 278],⟨areaIndex (0,3,8),true,(156327/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 267, 261],⟨areaIndex (1,2,3),true,(394249/1000000)⟩⟩, .regular ⟨.polynomial 38,[287, 9, 33, 3, 231],⟨areaIndex (0,2,5),true,(80001/500000)⟩⟩,
   .regular ⟨.polynomial 46,[266, 0, 277, 4, 6, 259, 188],⟨areaIndex (0,1,7),true,(136827/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 278, 267],⟨areaIndex (0,1,8),true,(322827/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(322827/1000000)⟩, ⟨areaIndex (0,1,7),true,(136827/1000000)⟩, ⟨areaIndex (0,2,5),true,(80001/500000)⟩,
   ⟨areaIndex (1,2,3),true,(394249/1000000)⟩, ⟨areaIndex (0,3,8),true,(156327/1000000)⟩, ⟨areaIndex (1,2,8),true,(208249/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(78809/200000)⟩, ⟨areaIndex (3,7,9),false,(517779/1000000)⟩, ⟨areaIndex (0,1,8),true,(322643/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(88179/500000)⟩, ⟨areaIndex (0,1,7),true,(136643/1000000)⟩, ⟨areaIndex (0,2,5),true,(159827/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(394249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[243, 251, 16, 5, 292, 4, 275],⟨areaIndex (1,2,8),true,(26041/125000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 273, 267],⟨areaIndex (1,2,3),true,(49291/125000)⟩⟩, .regular ⟨.polynomial 38,[293, 15, 39, 2, 237],⟨areaIndex (0,2,5),true,(160069/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[272, 0, 283, 3, 4, 265, 194],⟨areaIndex (0,1,7),true,(68449/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 284, 273],⟨areaIndex (0,1,8),true,(161449/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (1,2,5),true,(49291/125000)⟩⟩, .regular ⟨.polynomial 38,[297, 19, 43, 0, 241],⟨areaIndex (0,2,5),true,(32019/200000)⟩⟩,
   .regular ⟨.polynomial 46,[276, 0, 287, 1, 2, 269, 198],⟨areaIndex (0,1,7),true,(5477/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5477/40000)⟩, ⟨areaIndex (0,2,5),true,(32019/200000)⟩, ⟨areaIndex (1,2,5),true,(49291/125000)⟩,
   ⟨areaIndex (0,1,8),true,(161449/500000)⟩, ⟨areaIndex (0,1,7),true,(68449/500000)⟩, ⟨areaIndex (0,2,5),true,(160069/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(49291/125000)⟩, ⟨areaIndex (1,2,8),true,(26041/125000)⟩, ⟨areaIndex (1,2,5),true,(394249/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(5477/40000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(300879/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(150671/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(313307/1000000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(127307/1000000)⟩, ⟨areaIndex (2,7,9),true,(11651/100000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmmmpStage0
