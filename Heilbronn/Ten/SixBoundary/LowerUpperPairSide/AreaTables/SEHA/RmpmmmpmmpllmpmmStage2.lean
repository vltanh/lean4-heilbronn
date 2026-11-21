module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((29401/40000),(881577/1000000)), ((368283/500000),(907/1000)), ((73293/500000),(78551/200000)), ((819843/1000000),(1)), ((136043/1000000),(582333/1000000)), ((146179/1000000),(37043/62500)), ((182291/250000),(866169/1000000)), ((352397/1000000),(333639/500000)), ((43061/200000),(590013/1000000)), ((203113/500000),(153911/200000)), ((436289/500000),(1)), ((119863/1000000),(451079/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(4550776449/10000000000)⟩, ⟨areaIndex (3,4,9),false,(341801990859/500000000000)⟩, ⟨areaIndex (2,5,9),false,(23861173679/40000000000)⟩,
   ⟨areaIndex (2,4,5),false,(240409852527/500000000000)⟩, ⟨areaIndex (2,3,8),false,(139088343153/200000000000)⟩, ⟨areaIndex (2,3,5),false,(37265707/40000000)⟩,
   ⟨areaIndex (2,3,4),false,(798689173/1000000000)⟩, ⟨areaIndex (1,4,9),false,(889403682067/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(432093039847/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),false,(762347385153/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(110580227153/250000000000)⟩, ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩, ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(285487/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(746427912171/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(119618166313/250000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(139219200113/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(157427108373/200000000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(28060766361/100000000000)⟩, ⟨areaIndex (0,5,9),true,(1207211663/3125000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(2767/6250)⟩, ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(81352567/250000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(110596317933/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (4550776449/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (341801990859/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (23861173679/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (240409852527/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (139088343153/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37265707/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (798689173/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (889403682067/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (432093039847/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (762347385153/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (110580227153/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844250376029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (285487/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (746427912171/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119618166313/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (139219200113/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (157427108373/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (28060766361/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (1207211663/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (2767/6250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82953031773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (81352567/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (110596317933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 2 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 7 0 1 3 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 0 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,5,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,4,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (3,5,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[(0,2,8),(0,2,9)]), ((-105741/100000),[(0,2,8)]), ((-105741/100000),[(0,8,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 2 9 3 8 0 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation25 : Relation := .fan (2,5,9) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,8,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 3 1 5 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 8 9 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .six 2 5 0 3 8 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,5,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 37, 33],⟨areaIndex (3,5,7),false,(559643/1000000)⟩⟩, .regular ⟨.polynomial 1,[47, 42, 45, 44, 9],⟨areaIndex (1,4,7),true,(438687/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 39, 59, 46, 14],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 28, 54, 39, 7],⟨areaIndex (0,3,9),true,(145429/500000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 41, 48, 43, 16],⟨areaIndex (3,4,7),true,(36373/250000)⟩⟩, .regular ⟨.polynomial 5,[50, 42, 49, 43, 17],⟨areaIndex (3,5,7),true,(102753/500000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 40, 62, 48, 17],⟨areaIndex (0,4,8),true,(96441/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 28, 56, 39, 9],⟨areaIndex (0,5,8),true,(55479/500000)⟩⟩,
   .regular ⟨.polynomial 8,[56, 29, 48, 40, 10],⟨areaIndex (1,5,8),true,(151943/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 30, 41, 37, 11],⟨areaIndex (3,5,8),true,(160877/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 43, 51, 47, 9],⟨areaIndex (1,2,7),true,(16169/100000)⟩⟩, .regular ⟨.polynomial 11,[5, 73, 44, 72, 48, 70, 16],⟨areaIndex (0,1,7),true,(2267/20000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2267/20000)⟩, ⟨areaIndex (1,2,7),true,(16169/100000)⟩, ⟨areaIndex (3,5,8),true,(160877/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(151943/1000000)⟩, ⟨areaIndex (0,5,8),true,(55479/500000)⟩, ⟨areaIndex (0,4,8),true,(96441/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(102753/500000)⟩, ⟨areaIndex (3,4,7),true,(36373/250000)⟩, ⟨areaIndex (0,3,9),true,(145429/500000)⟩,
   ⟨areaIndex (0,3,7),true,(130387/1000000)⟩, ⟨areaIndex (1,4,7),true,(438687/1000000)⟩, ⟨areaIndex (3,5,7),false,(559643/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 63, 34, 69, 44, 9, 29],⟨areaIndex (2,7,8),true,(116589/1000000)⟩⟩, .regular ⟨.polynomial 13,[45, 9, 34, 70, 44, 64, 30],⟨areaIndex (2,8,9),true,(66773/500000)⟩⟩,
   .regular ⟨.polynomial 14,[75, 36, 65, 55, 72, 8, 28],⟨areaIndex (1,3,8),true,(143767/1000000)⟩⟩, .regular ⟨.polynomial 15,[72, 38, 68, 45, 71, 41, 21],⟨areaIndex (0,7,9),true,(41983/200000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 46, 51, 42, 54, 39, 22],⟨areaIndex (5,7,9),true,(13023/100000)⟩⟩, .regular ⟨.polynomial 17,[14, 1, 43],⟨areaIndex (0,3,9),true,(216651/500000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 5, 40],⟨areaIndex (2,5,7),true,(302589/1000000)⟩⟩, .regular ⟨.polynomial 19,[51, 5, 40],⟨areaIndex (2,5,9),true,(159773/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 46, 43],⟨areaIndex (3,4,9),true,(82873/250000)⟩⟩, .regular ⟨.polynomial 21,[15, 47, 4],⟨areaIndex (3,5,9),true,(6699/15625)⟩⟩,
   .support 22 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (105741/100000)⟩ [76, 40] ⟨areaIndex (0,8,9),true,(40573/250000)⟩, .regular ⟨.polynomial 23,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,8,9),true,(40573/250000)⟩, ⟨areaIndex (3,5,9),true,(6699/15625)⟩,
   ⟨areaIndex (3,4,9),true,(82873/250000)⟩, ⟨areaIndex (2,5,9),true,(159773/500000)⟩, ⟨areaIndex (2,5,7),true,(302589/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(216651/500000)⟩, ⟨areaIndex (5,7,9),true,(13023/100000)⟩, ⟨areaIndex (0,7,9),true,(41983/200000)⟩,
   ⟨areaIndex (1,3,8),true,(143767/1000000)⟩, ⟨areaIndex (2,8,9),true,(66773/500000)⟩, ⟨areaIndex (2,7,8),true,(116589/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[59],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[42, 15, 17, 76, 13, 69, 66],⟨areaIndex (1,7,8),true,(5007/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[39, 47, 3, 18, 79, 55, 5],⟨areaIndex (3,4,8),true,(31413/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[39, 64, 71, 16, 37, 35],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[40, 65, 72, 17, 71, 63, 57],⟨areaIndex (4,5,7),true,(62059/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[38, 2, 71, 14, 88, 81, 79],⟨areaIndex (0,5,8),true,(26127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 52, 4, 21, 77, 10, 60],⟨areaIndex (2,8,9),true,(136797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[7, 25, 12, 68, 7],⟨areaIndex (2,5,7),false,(304247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[34, 53, 1, 64, 70, 10],⟨areaIndex (3,5,8),true,(18321/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[34, 56, 59, 28, 71, 68, 13],⟨areaIndex (2,5,7),true,(17561/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[35, 57, 60, 29, 1, 58, 55],⟨areaIndex (5,7,8),true,(13159/125000)⟩⟩, .regular ⟨.polynomial 25,[67, 4, 56],⟨areaIndex (2,5,9),true,(322797/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(322797/1000000)⟩, ⟨areaIndex (5,7,8),true,(13159/125000)⟩, ⟨areaIndex (2,5,7),true,(17561/50000)⟩,
   ⟨areaIndex (3,5,8),true,(18321/100000)⟩, ⟨areaIndex (2,5,7),false,(304247/500000)⟩, ⟨areaIndex (2,8,9),true,(136797/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(26127/200000)⟩, ⟨areaIndex (4,5,7),true,(62059/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (3,4,8),true,(31413/200000)⟩, ⟨areaIndex (1,7,8),true,(5007/31250)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[2, 87, 1, 93, 68, 33, 53],⟨areaIndex (2,7,8),true,(133897/1000000)⟩⟩, .regular ⟨.polynomial 13,[69, 19, 58, 94, 1, 88, 54],⟨areaIndex (2,8,9),true,(6129/40000)⟩⟩,
   .regular ⟨.polynomial 15,[95, 61, 91, 68, 94, 64, 13],⟨areaIndex (0,7,9),true,(116267/500000)⟩⟩, .regular ⟨.polynomial 16,[68, 69, 74, 65, 77, 62, 14],⟨areaIndex (5,7,9),true,(144263/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[37, 1, 66],⟨areaIndex (0,3,9),true,(455921/1000000)⟩⟩, .regular ⟨.polynomial 26,[78, 4, 68],⟨areaIndex (2,3,8),true,(319897/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 4, 63],⟨areaIndex (2,5,9),true,(13569/40000)⟩⟩, .regular ⟨.polynomial 21,[37, 69, 3],⟨areaIndex (3,5,9),true,(442769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[63, 78, 37, 98, 5, 74, 67],⟨areaIndex (7,8,9),true,(108767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[47, 66, 7, 77, 83, 1],⟨areaIndex (3,5,8),true,(185397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[47, 69, 72, 41, 4, 80, 8],⟨areaIndex (2,7,8),true,(27337/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[48, 70, 73, 42, 1, 71, 68],⟨areaIndex (5,7,8),true,(10557/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(10557/100000)⟩, ⟨areaIndex (2,7,8),true,(27337/200000)⟩, ⟨areaIndex (3,5,8),true,(185397/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(108767/1000000)⟩, ⟨areaIndex (3,5,9),true,(442769/1000000)⟩, ⟨areaIndex (2,5,9),true,(13569/40000)⟩,
   ⟨areaIndex (2,3,8),true,(319897/1000000)⟩, ⟨areaIndex (0,3,9),true,(455921/1000000)⟩, ⟨areaIndex (5,7,9),true,(144263/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(116267/500000)⟩, ⟨areaIndex (2,8,9),true,(6129/40000)⟩, ⟨areaIndex (2,7,8),true,(133897/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[85, 1, 75],⟨areaIndex (2,3,8),true,(64537/200000)⟩⟩, .regular ⟨.polynomial 28,[76, 75, 4],⟨areaIndex (3,8,9),true,(294767/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[82, 9, 71, 107, 7, 101, 67],⟨areaIndex (2,8,9),true,(157351/1000000)⟩⟩, .regular ⟨.polynomial 19,[83, 0, 72],⟨areaIndex (2,5,9),true,(343351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[53, 75, 78, 47, 3, 86, 1],⟨areaIndex (2,7,8),true,(137943/1000000)⟩⟩, .regular ⟨.polynomial 27,[90, 0, 80],⟨areaIndex (2,3,8),true,(323943/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[86, 13, 75, 111, 2, 105, 71],⟨areaIndex (2,8,9),true,(157787/1000000)⟩⟩, .regular ⟨.polynomial 19,[87, 0, 76],⟨areaIndex (2,5,9),true,(343787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[57, 79, 82, 51, 94, 91, 0],⟨areaIndex (2,5,7),true,(356379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[58, 80, 83, 52, 3, 91, 2],⟨areaIndex (2,7,8),true,(138207/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[34, 95, 1],⟨areaIndex (3,5,7),false,(457621/1000000)⟩⟩, .regular ⟨.polynomial 27,[96, 1, 86],⟨areaIndex (2,3,8),true,(324207/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(324207/1000000)⟩, ⟨areaIndex (3,5,7),false,(457621/1000000)⟩, ⟨areaIndex (2,7,8),true,(138207/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(356379/1000000)⟩, ⟨areaIndex (2,5,9),true,(343787/1000000)⟩, ⟨areaIndex (2,8,9),true,(157787/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(323943/1000000)⟩, ⟨areaIndex (2,7,8),true,(137943/1000000)⟩, ⟨areaIndex (2,5,9),true,(343351/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(157351/1000000)⟩, ⟨areaIndex (3,8,9),true,(294767/1000000)⟩, ⟨areaIndex (2,3,8),true,(64537/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 10,[104, 3, 101, 97, 1],⟨areaIndex (1,2,7),true,(213463/1000000)⟩⟩, .regular ⟨.polynomial 13,[93, 20, 82, 118, 5, 112, 78],⟨areaIndex (2,8,9),true,(157833/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 106, 99],⟨areaIndex (1,2,3),true,(399463/1000000)⟩⟩, .regular ⟨.polynomial 19,[95, 1, 84],⟨areaIndex (2,5,9),true,(343833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[65, 87, 90, 59, 102, 99, 0],⟨areaIndex (2,5,7),true,(356389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[66, 88, 91, 60, 5, 99, 3],⟨areaIndex (2,7,8),true,(34563/250000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 103, 1],⟨areaIndex (3,5,7),false,(457611/1000000)⟩⟩, .regular ⟨.polynomial 27,[104, 1, 94],⟨areaIndex (2,3,8),true,(81063/250000)⟩⟩,
   .regular ⟨.polynomial 10,[112, 3, 109, 105, 1],⟨areaIndex (1,2,7),true,(213469/1000000)⟩⟩, .regular ⟨.polynomial 13,[101, 28, 90, 126, 5, 120, 86],⟨areaIndex (2,8,9),true,(78919/500000)⟩⟩,
   .regular ⟨.polynomial 30,[111, 106, 30, 7, 110, 107, 46],⟨areaIndex (1,7,9),true,(6433/31250)⟩⟩, .regular ⟨.polynomial 31,[110, 92, 100, 1, 106, 21, 47],⟨areaIndex (4,8,9),true,(155917/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(155917/1000000)⟩, ⟨areaIndex (1,7,9),true,(6433/31250)⟩, ⟨areaIndex (2,8,9),true,(78919/500000)⟩,
   ⟨areaIndex (1,2,7),true,(213469/1000000)⟩, ⟨areaIndex (2,3,8),true,(81063/250000)⟩, ⟨areaIndex (3,5,7),false,(457611/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(34563/250000)⟩, ⟨areaIndex (2,5,7),true,(356389/1000000)⟩, ⟨areaIndex (2,5,9),true,(343833/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(399463/1000000)⟩, ⟨areaIndex (2,8,9),true,(157833/1000000)⟩, ⟨areaIndex (1,2,7),true,(213463/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 29,[3, 116, 109],⟨areaIndex (1,2,3),true,(399469/1000000)⟩⟩, .regular ⟨.polynomial 32,[117, 2, 99],⟨areaIndex (1,3,9),true,(24491/62500)⟩⟩,
   .regular ⟨.polynomial 19,[106, 4, 95],⟨areaIndex (2,5,9),true,(171919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[77, 96, 5, 107, 2, 83, 1],⟨areaIndex (1,3,8),false,(558063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[77, 99, 102, 71, 114, 111, 1],⟨areaIndex (2,5,7),true,(35639/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[78, 100, 103, 72, 9, 111, 7],⟨areaIndex (2,7,8),true,(138259/1000000)⟩⟩,
   .support 33 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [3, 81] ⟨areaIndex (2,4,9),true,(215729/1000000)⟩, .regular ⟨.polynomial 0,[55, 116, 2],⟨areaIndex (3,5,7),false,(45761/100000)⟩⟩,
   .regular ⟨.polynomial 10,[124, 3, 121, 117, 0],⟨areaIndex (1,2,7),true,(21347/100000)⟩⟩, .regular ⟨.polynomial 30,[122, 117, 41, 8, 121, 118, 57],⟨areaIndex (1,7,9),true,(205857/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[133, 7, 32, 137, 41, 114, 58],⟨areaIndex (0,8,9),true,(187759/1000000)⟩⟩, .regular ⟨.polynomial 35,[53, 0, 104],⟨areaIndex (0,5,9),true,(205697/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(205697/500000)⟩, ⟨areaIndex (0,8,9),true,(187759/1000000)⟩, ⟨areaIndex (1,7,9),true,(205857/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(21347/100000)⟩, ⟨areaIndex (3,5,7),false,(45761/100000)⟩, ⟨areaIndex (2,4,9),true,(215729/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(138259/1000000)⟩, ⟨areaIndex (2,5,7),true,(35639/100000)⟩, ⟨areaIndex (1,3,8),false,(558063/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(171919/500000)⟩, ⟨areaIndex (1,3,9),true,(24491/62500)⟩, ⟨areaIndex (1,2,3),true,(399469/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[3, 128, 121],⟨areaIndex (1,2,3),true,(39947/100000)⟩⟩, .regular ⟨.polynomial 32,[129, 3, 111],⟨areaIndex (1,3,9),true,(391857/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1],⟨areaIndex (1,2,5),true,(39947/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[55, 39, 9, 119, 0, 128],⟨areaIndex (1,5,8),true,(87687/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(87687/500000)⟩, ⟨areaIndex (1,2,5),true,(39947/100000)⟩, ⟨areaIndex (1,3,9),true,(391857/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(39947/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),false,(110580227153/250000000000)⟩, ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),true,(26127/200000)⟩,
   ⟨areaIndex (0,5,9),true,(205697/500000)⟩, ⟨areaIndex (0,8,9),true,(187759/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,3,4),false,(432093039847/500000000000)⟩, ⟨areaIndex (1,3,5),true,(157427108373/200000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),false,(558063/1000000)⟩, ⟨areaIndex (1,3,9),true,(391857/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(438687/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),false,(889403682067/1000000000000)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,5,8),true,(87687/500000)⟩,
   ⟨areaIndex (1,7,9),true,(205857/1000000)⟩, ⟨areaIndex (2,3,4),true,(119618166313/250000000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(215729/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(78919/500000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(185397/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(294767/1000000)⟩, ⟨areaIndex (4,5,7),true,(62059/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),false,(4550776449/10000000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(155917/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10557/100000)⟩, ⟨areaIndex (5,7,9),true,(144263/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(108767/1000000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage2
