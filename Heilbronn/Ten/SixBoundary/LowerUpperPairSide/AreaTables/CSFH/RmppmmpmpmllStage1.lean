module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7482/15625)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((171661/500000),(1165687/2000000)), ((128203/200000),(1)), ((21133/200000),(64733/100000)), ((119863/1000000),(280931/500000)), ((514219/1000000),(53651/62500)), ((190563/1000000),(607857/1000000)), ((131993/1000000),(185757/500000)), ((7841/12500),(420219/500000)), ((186593/250000),(1)), ((119863/1000000),(551473/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(20710470491/31250000000)⟩, ⟨areaIndex (4,5,6),false,(268065907881/500000000000)⟩, ⟨areaIndex (3,5,9),false,(202681101/250000000)⟩,
   ⟨areaIndex (2,4,9),false,(283781879293/500000000000)⟩, ⟨areaIndex (2,4,5),false,(276033738199/400000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(319100287/500000000)⟩, ⟨areaIndex (1,8,9),false,(11694621069/15625000000)⟩, ⟨areaIndex (1,5,9),false,(190518587747/200000000000)⟩,
   ⟨areaIndex (1,5,8),false,(35464909441/100000000000)⟩, ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(1025964259119/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,8),false,(653332061/1953125000)⟩, ⟨areaIndex (0,1,3),false,(40696611509/62500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(171661/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(598947447487/2000000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(148350297541/1000000000000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(1599409037/5000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(156737185353/250000000000)⟩, ⟨areaIndex (1,3,4),true,(867871399/2000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(21019879633/125000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(67901597447/250000000000)⟩, ⟨areaIndex (0,2,4),true,(436392111/976562500)⟩,
   ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(134177685101/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (20710470491/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (268065907881/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (202681101/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (283781879293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (276033738199/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (319100287/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (11694621069/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190518587747/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (35464909441/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (1165687/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1025964259119/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (653332061/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (40696611509/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (171661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (598947447487/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (148350297541/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (1599409037/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (156737185353/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (867871399/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (21019879633/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (67901597447/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (436392111/976562500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (134177685101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 3 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 5 2 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 1 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 0 1 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 8 0 1 3 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[(0,1,8)]), ((-1),[(1,8,9)]), ((-93/125),[])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (3,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 4 3 5 7 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 3 4 5 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 5 9 0 1 3 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 55, 23],⟨areaIndex (0,4,9),true,(354159/1000000)⟩⟩, .regular ⟨.polynomial 1,[48, 47, 21],⟨areaIndex (1,5,9),true,(6687/20000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 53, 67, 56, 19],⟨areaIndex (1,2,5),true,(8087/62500)⟩⟩, .regular ⟨.polynomial 3,[66, 42, 65, 45, 9],⟨areaIndex (0,2,7),true,(24197/200000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 43, 46, 44, 10],⟨areaIndex (2,5,7),true,(3779/25000)⟩⟩, .regular ⟨.polynomial 5,[57, 47, 55, 50, 17],⟨areaIndex (3,4,7),true,(98281/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 33, 66, 45, 10],⟨areaIndex (0,4,7),true,(109133/500000)⟩⟩, .regular ⟨.polynomial 7,[69, 33, 65, 47, 20],⟨areaIndex (2,4,8),true,(28651/200000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 33, 7, 34, 21],⟨areaIndex (4,8,9),true,(114787/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 28, 7, 41, 11],⟨areaIndex (1,5,8),true,(1723/15625)⟩⟩,
   .regular ⟨.polynomial 10,[54, 29, 48, 42, 12],⟨areaIndex (2,5,8),true,(55807/500000)⟩⟩, .regular ⟨.polynomial 11,[44, 69, 32, 72, 43, 4, 24],⟨areaIndex (3,7,8),true,(139391/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(139391/1000000)⟩, ⟨areaIndex (2,5,8),true,(55807/500000)⟩, ⟨areaIndex (1,5,8),true,(1723/15625)⟩,
   ⟨areaIndex (4,8,9),true,(114787/1000000)⟩, ⟨areaIndex (2,4,8),true,(28651/200000)⟩, ⟨areaIndex (0,4,7),true,(109133/500000)⟩,
   ⟨areaIndex (3,4,7),true,(98281/1000000)⟩, ⟨areaIndex (2,5,7),true,(3779/25000)⟩, ⟨areaIndex (0,2,7),true,(24197/200000)⟩,
   ⟨areaIndex (1,2,5),true,(8087/62500)⟩, ⟨areaIndex (1,5,9),true,(6687/20000)⟩, ⟨areaIndex (0,4,9),true,(354159/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 11, 31, 73, 43, 70, 25],⟨areaIndex (3,8,9),true,(164027/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 10, 52, 64, 55, 61, 19],⟨areaIndex (1,5,7),true,(75971/500000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 76, 69, 54, 70, 53, 17],⟨areaIndex (0,5,7),true,(35039/200000)⟩⟩, .regular ⟨.polynomial 15,[69, 42, 66, 54, 12, 9, 20],⟨areaIndex (1,4,7),true,(78383/500000)⟩⟩,
   .regular ⟨.polynomial 16,[83, 42, 67, 74, 81, 51, 31],⟨areaIndex (1,4,8),true,(94169/1000000)⟩⟩, .regular ⟨.polynomial 17,[84, 38, 67, 74, 81, 49, 26],⟨areaIndex (0,3,7),true,(46841/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 73, 47],⟨areaIndex (0,3,9),true,(139841/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 74, 42],⟨areaIndex (0,4,9),true,(202133/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 75, 40],⟨areaIndex (0,5,9),true,(72239/200000)⟩⟩, .regular ⟨.polynomial 21,[4, 11, 47],⟨areaIndex (1,4,5),true,(297441/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 11, 48],⟨areaIndex (2,4,5),true,(347869/1000000)⟩⟩, .regular ⟨.polynomial 23,[55, 11, 44],⟨areaIndex (3,5,7),true,(325391/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(325391/1000000)⟩, ⟨areaIndex (2,4,5),true,(347869/1000000)⟩, ⟨areaIndex (1,4,5),true,(297441/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(72239/200000)⟩, ⟨areaIndex (0,4,9),true,(202133/500000)⟩, ⟨areaIndex (0,3,9),true,(139841/500000)⟩,
   ⟨areaIndex (0,3,7),true,(46841/500000)⟩, ⟨areaIndex (1,4,8),true,(94169/1000000)⟩, ⟨areaIndex (1,4,7),true,(78383/500000)⟩,
   ⟨areaIndex (0,5,7),true,(35039/200000)⟩, ⟨areaIndex (1,5,7),true,(75971/500000)⟩, ⟨areaIndex (3,8,9),true,(164027/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 11, 43],⟨areaIndex (3,5,9),true,(350027/1000000)⟩⟩, .regular ⟨.polynomial 25,[51, 16, 44],⟨areaIndex (4,5,9),true,(300787/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[42],⟨areaIndex (1,8,9),true,(409493/1000000)⟩⟩, .regular ⟨.polynomial 27,[81],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 28,[88],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 29,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[74],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 60, 86, 13, 99, 85, 84],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[45, 58, 89, 90, 96, 16, 18],⟨areaIndex (1,7,8),true,(57623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[46, 59, 90, 91, 95, 10],⟨areaIndex (2,4,8),true,(144079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[47, 60, 91, 92, 30, 73, 29],⟨areaIndex (2,7,8),true,(108617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[48, 61, 92, 93, 16, 69, 10],⟨areaIndex (3,8,9),true,(173441/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(173441/1000000)⟩, ⟨areaIndex (2,7,8),true,(108617/1000000)⟩, ⟨areaIndex (2,4,8),true,(144079/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(57623/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(409493/1000000)⟩, ⟨areaIndex (4,5,9),true,(300787/1000000)⟩, ⟨areaIndex (3,5,9),true,(350027/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[49, 62, 93, 94, 16, 10],⟨areaIndex (4,8,9),true,(127821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[49, 79, 87, 5, 20, 3, 72],⟨areaIndex (4,7,8),true,(100001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[45, 56, 84, 5, 90, 73, 72],⟨areaIndex (3,4,7),true,(135363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[45, 0, 78, 81, 107, 106, 105],⟨areaIndex (0,1,7),true,(110403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[46, 1, 79, 82, 12, 91, 18],⟨areaIndex (1,5,7),true,(332391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[47, 2, 80, 83, 85, 18],⟨areaIndex (2,5,7),true,(151823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[48, 3, 81, 84, 12, 78],⟨areaIndex (3,5,7),false,(157277/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[49, 4, 82, 85, 47, 12],⟨areaIndex (4,5,7),false,(106711/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[47, 67, 81, 83, 15, 104, 23],⟨areaIndex (0,5,7),true,(73117/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 66, 33, 77, 96, 4],⟨areaIndex (1,5,8),true,(141817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 67, 34, 78, 90, 4],⟨areaIndex (2,5,8),true,(31259/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[48, 69, 71, 73, 8, 23, 77],⟨areaIndex (3,7,8),true,(7033/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(7033/50000)⟩, ⟨areaIndex (2,5,8),true,(31259/250000)⟩, ⟨areaIndex (1,5,8),true,(141817/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(73117/250000)⟩, ⟨areaIndex (4,5,7),false,(106711/200000)⟩, ⟨areaIndex (3,5,7),false,(157277/250000)⟩,
   ⟨areaIndex (2,5,7),true,(151823/1000000)⟩, ⟨areaIndex (1,5,7),true,(332391/1000000)⟩, ⟨areaIndex (0,1,7),true,(110403/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(135363/1000000)⟩, ⟨areaIndex (4,7,8),true,(100001/1000000)⟩, ⟨areaIndex (4,8,9),true,(127821/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 69, 10, 74, 108, 3],⟨areaIndex (0,5,8),true,(12451/125000)⟩⟩, .regular ⟨.polynomial 30,[14, 70],⟨areaIndex (2,3,5),true,(708467/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[108, 1, 76],⟨areaIndex (0,4,5),true,(35701/125000)⟩⟩, .regular ⟨.polynomial 32,[6, 106, 71],⟨areaIndex (0,5,9),true,(119617/250000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 102, 94],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 34,[36, 7, 79],⟨areaIndex (1,4,5),true,(164493/500000)⟩⟩,
   .regular ⟨.polynomial 35,[96, 93, 15],⟨areaIndex (2,3,4),true,(321363/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 8, 81],⟨areaIndex (2,4,5),true,(72423/200000)⟩⟩,
   .regular ⟨.polynomial 37,[88, 8, 77],⟨areaIndex (3,5,7),true,(16333/50000)⟩⟩, .regular ⟨.polynomial 38,[89, 21, 76],⟨areaIndex (3,5,9),true,(359441/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[84, 20, 79],⟨areaIndex (4,5,7),true,(286001/1000000)⟩⟩, .regular ⟨.polynomial 40,[85, 22, 78],⟨areaIndex (4,5,9),true,(313821/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(313821/1000000)⟩, ⟨areaIndex (4,5,7),true,(286001/1000000)⟩, ⟨areaIndex (3,5,9),true,(359441/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(16333/50000)⟩, ⟨areaIndex (2,4,5),true,(72423/200000)⟩, ⟨areaIndex (2,3,4),true,(321363/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(164493/500000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(119617/250000)⟩,
   ⟨areaIndex (0,4,5),true,(35701/125000)⟩, ⟨areaIndex (2,3,5),true,(708467/1000000)⟩, ⟨areaIndex (0,5,8),true,(12451/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[112, 19, 110, 6, 71],⟨areaIndex (1,4,7),true,(176567/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 100, 103, 5, 67],⟨areaIndex (2,5,7),true,(156007/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[124, 3, 11, 101, 66],⟨areaIndex (0,4,7),true,(22369/100000)⟩⟩, .regular ⟨.polynomial 7,[125, 89, 121, 7, 76],⟨areaIndex (2,4,8),true,(73331/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 83, 12, 90, 64],⟨areaIndex (0,5,8),true,(5361/50000)⟩⟩, .regular ⟨.polynomial 43,[15, 86, 3, 97, 22],⟨areaIndex (2,5,8),true,(127793/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[115, 85, 39, 98, 75],⟨areaIndex (3,8,9),true,(5977/31250)⟩⟩, .regular ⟨.polynomial 45,[50, 86, 40, 93, 76],⟨areaIndex (4,8,9),true,(5283/40000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 51, 89, 120, 100, 7, 78],⟨areaIndex (3,7,8),true,(150191/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 110, 89, 14, 9, 111, 39],⟨areaIndex (4,7,9),true,(47227/500000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 11, 121, 109, 42, 31, 40],⟨areaIndex (1,4,7),true,(50207/250000)⟩⟩, .regular ⟨.polynomial 48,[138, 91, 121, 19, 31, 13, 79],⟨areaIndex (0,3,7),true,(105089/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(105089/1000000)⟩, ⟨areaIndex (1,4,7),true,(50207/250000)⟩, ⟨areaIndex (4,7,9),true,(47227/500000)⟩,
   ⟨areaIndex (3,7,8),true,(150191/1000000)⟩, ⟨areaIndex (4,8,9),true,(5283/40000)⟩, ⟨areaIndex (3,8,9),true,(5977/31250)⟩,
   ⟨areaIndex (2,5,8),true,(127793/1000000)⟩, ⟨areaIndex (0,5,8),true,(5361/50000)⟩, ⟨areaIndex (2,4,8),true,(73331/500000)⟩,
   ⟨areaIndex (0,4,7),true,(22369/100000)⟩, ⟨areaIndex (2,5,7),true,(156007/1000000)⟩, ⟨areaIndex (1,4,7),true,(176567/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[130, 7, 98],⟨areaIndex (0,4,5),true,(14661/50000)⟩⟩, .regular ⟨.polynomial 19,[10, 128, 3],⟨areaIndex (0,4,9),true,(51393/125000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 8, 100],⟨areaIndex (2,4,5),true,(73491/200000)⟩⟩, .regular ⟨.polynomial 23,[107, 6, 96],⟨areaIndex (3,5,7),true,(336191/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[108, 9, 95],⟨areaIndex (3,5,9),true,(23579/62500)⟩⟩, .regular ⟨.polynomial 25,[103, 9, 96],⟨areaIndex (4,5,9),true,(12723/40000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,2,5),true,(14661/50000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (3,4,5),false,(291533/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[25],⟨areaIndex (2,4,5),false,(678637/1000000)⟩⟩, .regular ⟨.polynomial 50,[6],⟨areaIndex (2,3,4),false,(126509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[96, 111, 137, 10, 150, 29, 135],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[96, 109, 18, 141, 145, 8],⟨areaIndex (2,4,8),true,(14763/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(14763/100000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(126509/200000)⟩,
   ⟨areaIndex (2,4,5),false,(678637/1000000)⟩, ⟨areaIndex (3,4,5),false,(291533/1000000)⟩, ⟨areaIndex (0,2,5),true,(14661/50000)⟩,
   ⟨areaIndex (4,5,9),true,(12723/40000)⟩, ⟨areaIndex (3,5,9),true,(23579/62500)⟩, ⟨areaIndex (3,5,7),true,(336191/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(73491/200000)⟩, ⟨areaIndex (0,4,9),true,(51393/125000)⟩, ⟨areaIndex (0,4,5),true,(14661/50000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[97, 110, 19, 142, 80, 123, 22],⟨areaIndex (2,7,8),true,(13687/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[98, 111, 20, 143, 13, 46, 9],⟨areaIndex (3,7,8),true,(153313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[99, 112, 21, 144, 12, 8],⟨areaIndex (4,8,9),true,(66101/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[99, 129, 137, 4, 70, 3, 122],⟨areaIndex (4,7,8),true,(100477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 49, 127, 130, 156, 155, 154],⟨areaIndex (0,1,7),true,(110559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 50, 128, 131, 152, 151],⟨areaIndex (0,2,7),true,(122067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 51, 129, 132, 40, 15],⟨areaIndex (2,5,7),true,(158187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 52, 130, 133, 61, 127],⟨areaIndex (3,5,7),false,(9791/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 53, 131, 134, 11, 12],⟨areaIndex (4,5,7),false,(521947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[96, 23, 130, 132, 14, 20, 41],⟨areaIndex (0,5,7),true,(161787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 115, 8, 126, 44, 3],⟨areaIndex (2,5,8),true,(128623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 116, 7, 121, 22, 1],⟨areaIndex (0,5,8),true,(109899/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(109899/1000000)⟩, ⟨areaIndex (2,5,8),true,(128623/1000000)⟩, ⟨areaIndex (0,5,7),true,(161787/500000)⟩,
   ⟨areaIndex (4,5,7),false,(521947/1000000)⟩, ⟨areaIndex (3,5,7),false,(9791/15625)⟩, ⟨areaIndex (2,5,7),true,(158187/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(122067/1000000)⟩, ⟨areaIndex (0,1,7),true,(110559/1000000)⟩, ⟨areaIndex (4,7,8),true,(100477/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(66101/500000)⟩, ⟨areaIndex (3,7,8),true,(153313/1000000)⟩, ⟨areaIndex (2,7,8),true,(13687/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 30,[11, 117],⟨areaIndex (2,3,5),true,(354673/500000)⟩⟩, .regular ⟨.polynomial 31,[155, 1, 123],⟨areaIndex (0,4,5),true,(295899/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 153, 118],⟨areaIndex (0,5,9),true,(254787/500000)⟩⟩, .regular ⟨.polynomial 33,[16, 149, 141],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 5, 126],⟨areaIndex (2,4,5),true,(369253/1000000)⟩⟩, .regular ⟨.polynomial 37,[133, 15, 122],⟨areaIndex (3,5,7),true,(339313/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[128, 14, 123],⟨areaIndex (4,5,7),true,(286477/1000000)⟩⟩, .regular ⟨.polynomial 40,[129, 16, 122],⟨areaIndex (4,5,9),true,(159101/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 143, 146, 3, 22],⟨areaIndex (2,5,7),true,(158581/1000000)⟩⟩, .regular ⟨.polynomial 6,[167, 2, 7, 144, 24],⟨areaIndex (0,4,7),true,(229187/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[168, 132, 164, 5, 119],⟨areaIndex (2,4,8),true,(36989/250000)⟩⟩, .regular ⟨.polynomial 8,[165, 3, 33, 133, 120],⟨areaIndex (4,8,9),true,(5289/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(5289/40000)⟩, ⟨areaIndex (2,4,8),true,(36989/250000)⟩, ⟨areaIndex (0,4,7),true,(229187/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(158581/1000000)⟩, ⟨areaIndex (4,5,9),true,(159101/500000)⟩, ⟨areaIndex (4,5,7),true,(286477/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(339313/1000000)⟩, ⟨areaIndex (2,4,5),true,(369253/1000000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩,
   ⟨areaIndex (0,5,9),true,(254787/500000)⟩, ⟨areaIndex (0,4,5),true,(295899/1000000)⟩, ⟨areaIndex (2,3,5),true,(354673/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[10, 127, 9, 134, 108],⟨areaIndex (0,5,8),true,(11303/100000)⟩⟩, .regular ⟨.polynomial 43,[12, 130, 4, 141, 17],⟨areaIndex (2,5,8),true,(32203/250000)⟩⟩,
   .regular ⟨.polynomial 12,[142, 36, 129, 171, 33, 168, 123],⟨areaIndex (3,8,9),true,(192173/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 94, 132, 163, 143, 40, 121],⟨areaIndex (3,7,8),true,(78053/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 153, 132, 57, 8, 154, 82],⟨areaIndex (4,7,9),true,(11869/125000)⟩⟩, .regular ⟨.polynomial 48,[180, 133, 163, 14, 24, 36, 121],⟨areaIndex (0,3,7),true,(110253/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[172, 5, 140],⟨areaIndex (0,4,5),true,(29903/100000)⟩⟩, .regular ⟨.polynomial 19,[9, 170, 2],⟨areaIndex (0,4,9),true,(417139/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 6, 142],⟨areaIndex (2,4,5),true,(46221/125000)⟩⟩, .regular ⟨.polynomial 23,[149, 5, 138],⟨areaIndex (3,5,7),true,(171053/500000)⟩⟩,
   .regular ⟨.polynomial 24,[150, 7, 137],⟨areaIndex (3,5,9),true,(378173/1000000)⟩⟩, .regular ⟨.polynomial 25,[145, 11, 138],⟨areaIndex (4,5,9),true,(12729/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(12729/40000)⟩, ⟨areaIndex (3,5,9),true,(378173/1000000)⟩, ⟨areaIndex (3,5,7),true,(171053/500000)⟩,
   ⟨areaIndex (2,4,5),true,(46221/125000)⟩, ⟨areaIndex (0,4,9),true,(417139/1000000)⟩, ⟨areaIndex (0,4,5),true,(29903/100000)⟩,
   ⟨areaIndex (0,3,7),true,(110253/1000000)⟩, ⟨areaIndex (4,7,9),true,(11869/125000)⟩, ⟨areaIndex (3,7,8),true,(78053/500000)⟩,
   ⟨areaIndex (3,8,9),true,(192173/1000000)⟩, ⟨areaIndex (2,5,8),true,(32203/250000)⟩, ⟨areaIndex (0,5,8),true,(11303/100000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[5],⟨areaIndex (0,2,5),true,(29903/100000)⟩⟩, .regular ⟨.polynomial 50,[4],⟨areaIndex (2,3,4),false,(78779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[136, 151, 177, 8, 190, 22, 175],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[136, 149, 14, 181, 185, 6],⟨areaIndex (2,4,8),true,(148049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[137, 150, 15, 182, 34, 163, 19],⟨areaIndex (2,7,8),true,(110159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 151, 16, 183, 11, 86, 7],⟨areaIndex (3,7,8),true,(157819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[139, 152, 17, 184, 10, 6],⟨areaIndex (4,8,9),true,(33329/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[139, 169, 177, 4, 110, 3, 162],⟨areaIndex (4,7,8),true,(100533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 89, 167, 170, 196, 195, 194],⟨areaIndex (0,1,7),true,(110623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 90, 168, 171, 192, 191],⟨areaIndex (0,2,7),true,(24503/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 91, 169, 172, 33, 13],⟨areaIndex (2,5,7),true,(159239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 92, 170, 173, 101, 167],⟨areaIndex (3,5,7),false,(125119/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(125119/200000)⟩, ⟨areaIndex (2,5,7),true,(159239/1000000)⟩, ⟨areaIndex (0,2,7),true,(24503/200000)⟩,
   ⟨areaIndex (0,1,7),true,(110623/1000000)⟩, ⟨areaIndex (4,7,8),true,(100533/1000000)⟩, ⟨areaIndex (4,8,9),true,(33329/250000)⟩,
   ⟨areaIndex (3,7,8),true,(157819/1000000)⟩, ⟨areaIndex (2,7,8),true,(110159/1000000)⟩, ⟨areaIndex (2,4,8),true,(148049/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,3,4),false,(78779/125000)⟩, ⟨areaIndex (0,2,5),true,(29903/100000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[135, 19, 169, 171, 11, 17, 33],⟨areaIndex (0,5,7),true,(333529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 154, 7, 165, 36, 2],⟨areaIndex (2,5,8),true,(64561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[134, 153, 7, 160, 19, 35],⟨areaIndex (0,5,8),true,(113469/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 156],⟨areaIndex (2,3,5),true,(710009/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[194, 1, 162],⟨areaIndex (0,4,5),true,(299469/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 192, 157],⟨areaIndex (0,5,9),true,(519529/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 188, 180],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 5, 165],⟨areaIndex (2,4,5),true,(370171/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[172, 14, 161],⟨areaIndex (3,5,7),true,(343819/1000000)⟩⟩, .regular ⟨.polynomial 39,[167, 13, 162],⟨areaIndex (4,5,7),true,(286533/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[168, 15, 161],⟨areaIndex (4,5,9),true,(79829/250000)⟩⟩, .regular ⟨.polynomial 4,[7, 182, 185, 3, 21],⟨areaIndex (2,5,7),true,(39849/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(39849/250000)⟩, ⟨areaIndex (4,5,9),true,(79829/250000)⟩, ⟨areaIndex (4,5,7),true,(286533/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(343819/1000000)⟩, ⟨areaIndex (2,4,5),true,(370171/1000000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(519529/1000000)⟩, ⟨areaIndex (0,4,5),true,(299469/1000000)⟩, ⟨areaIndex (2,3,5),true,(710009/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(113469/1000000)⟩, ⟨areaIndex (2,5,8),true,(64561/500000)⟩, ⟨areaIndex (0,5,7),true,(333529/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[206, 2, 7, 183, 63],⟨areaIndex (0,4,7),true,(229713/1000000)⟩⟩, .regular ⟨.polynomial 7,[207, 171, 203, 5, 158],⟨areaIndex (2,4,8),true,(74061/500000)⟩⟩,
   .regular ⟨.polynomial 8,[204, 3, 30, 172, 159],⟨areaIndex (4,8,9),true,(66757/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 166, 9, 173, 147],⟨areaIndex (0,5,8),true,(114927/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 169, 4, 180, 16],⟨areaIndex (2,5,8),true,(32311/250000)⟩⟩, .regular ⟨.polynomial 12,[181, 33, 168, 210, 30, 207, 162],⟨areaIndex (3,8,9),true,(12089/62500)⟩⟩,
   .regular ⟨.polynomial 47,[8, 191, 170, 95, 7, 192, 120],⟨areaIndex (4,7,9),true,(2971/31250)⟩⟩, .regular ⟨.polynomial 48,[218, 171, 201, 13, 22, 32, 159],⟨areaIndex (0,3,7),true,(27839/250000)⟩⟩,
   .regular ⟨.polynomial 49,[210, 4, 178],⟨areaIndex (0,4,5),true,(300927/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 208, 2],⟨areaIndex (0,4,9),true,(83557/200000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 5, 180],⟨areaIndex (2,4,5),true,(185183/500000)⟩⟩, .regular ⟨.polynomial 24,[187, 5, 174],⟨areaIndex (3,5,9),true,(11857/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(11857/31250)⟩, ⟨areaIndex (2,4,5),true,(185183/500000)⟩, ⟨areaIndex (0,4,9),true,(83557/200000)⟩,
   ⟨areaIndex (0,4,5),true,(300927/1000000)⟩, ⟨areaIndex (0,3,7),true,(27839/250000)⟩, ⟨areaIndex (4,7,9),true,(2971/31250)⟩,
   ⟨areaIndex (3,8,9),true,(12089/62500)⟩, ⟨areaIndex (2,5,8),true,(32311/250000)⟩, ⟨areaIndex (0,5,8),true,(114927/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(66757/500000)⟩, ⟨areaIndex (2,4,8),true,(74061/500000)⟩, ⟨areaIndex (0,4,7),true,(229713/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[182, 9, 175],⟨areaIndex (4,5,9),true,(159757/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(300927/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3],⟨areaIndex (2,3,4),false,(314817/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[173, 188, 214, 7, 227, 20, 212],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[173, 186, 12, 218, 222, 5],⟨areaIndex (2,4,8),true,(74079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[174, 187, 13, 219, 31, 200, 17],⟨areaIndex (2,7,8),true,(110387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[175, 188, 14, 220, 10, 123, 21],⟨areaIndex (3,7,8),true,(79439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[176, 189, 15, 221, 9, 6],⟨areaIndex (4,8,9),true,(133667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[176, 206, 214, 4, 147, 3, 199],⟨areaIndex (4,7,8),true,(25137/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 126, 204, 207, 233, 232, 231],⟨areaIndex (0,1,7),true,(1383/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 127, 205, 208, 229, 228],⟨areaIndex (0,2,7),true,(122631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 128, 206, 209, 31, 12],⟨areaIndex (2,5,7),true,(19947/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(19947/125000)⟩, ⟨areaIndex (0,2,7),true,(122631/1000000)⟩, ⟨areaIndex (0,1,7),true,(1383/12500)⟩,
   ⟨areaIndex (4,7,8),true,(25137/250000)⟩, ⟨areaIndex (4,8,9),true,(133667/1000000)⟩, ⟨areaIndex (3,7,8),true,(79439/500000)⟩,
   ⟨areaIndex (2,7,8),true,(110387/1000000)⟩, ⟨areaIndex (2,4,8),true,(74079/500000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩,
   ⟨areaIndex (2,3,4),false,(314817/500000)⟩, ⟨areaIndex (0,2,5),true,(300927/1000000)⟩, ⟨areaIndex (4,5,9),true,(159757/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 129, 207, 210, 138, 204],⟨areaIndex (3,5,7),false,(625327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[172, 18, 206, 208, 11, 16, 31],⟨areaIndex (0,5,7),true,(168373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 191, 7, 202, 34, 2],⟨areaIndex (2,5,8),true,(64663/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[171, 190, 7, 197, 18, 33],⟨areaIndex (0,5,8),true,(28783/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 193],⟨areaIndex (2,3,5),true,(710237/1000000)⟩⟩, .regular ⟨.polynomial 31,[231, 1, 199],⟨areaIndex (0,4,5),true,(75283/250000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 229, 194],⟨areaIndex (0,5,9),true,(261373/500000)⟩⟩, .regular ⟨.polynomial 33,[15, 225, 217],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 5, 202],⟨areaIndex (2,4,5),true,(92621/250000)⟩⟩, .regular ⟨.polynomial 37,[209, 14, 198],⟨areaIndex (3,5,7),true,(172439/500000)⟩⟩,
   .regular ⟨.polynomial 39,[204, 13, 199],⟨areaIndex (4,5,7),true,(71637/250000)⟩⟩, .regular ⟨.polynomial 40,[205, 15, 198],⟨areaIndex (4,5,9),true,(319667/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(319667/1000000)⟩, ⟨areaIndex (4,5,7),true,(71637/250000)⟩, ⟨areaIndex (3,5,7),true,(172439/500000)⟩,
   ⟨areaIndex (2,4,5),true,(92621/250000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,5,9),true,(261373/500000)⟩,
   ⟨areaIndex (0,4,5),true,(75283/250000)⟩, ⟨areaIndex (2,3,5),true,(710237/1000000)⟩, ⟨areaIndex (0,5,8),true,(28783/250000)⟩,
   ⟨areaIndex (2,5,8),true,(64663/500000)⟩, ⟨areaIndex (0,5,7),true,(168373/500000)⟩, ⟨areaIndex (3,5,7),false,(625327/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 4,[7, 219, 222, 3, 21],⟨areaIndex (2,5,7),true,(159627/1000000)⟩⟩, .regular ⟨.polynomial 6,[243, 2, 7, 220, 100],⟨areaIndex (0,4,7),true,(229951/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[244, 208, 240, 5, 195],⟨areaIndex (2,4,8),true,(148179/1000000)⟩⟩, .regular ⟨.polynomial 8,[241, 3, 29, 209, 196],⟨areaIndex (4,8,9),true,(66847/500000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 203, 9, 210, 184],⟨areaIndex (0,5,8),true,(28903/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 206, 4, 217, 16],⟨areaIndex (2,5,8),true,(16171/125000)⟩⟩,
   .regular ⟨.polynomial 12,[218, 32, 205, 247, 30, 244, 199],⟨areaIndex (3,8,9),true,(24221/125000)⟩⟩, .regular ⟨.polynomial 47,[8, 228, 207, 132, 7, 229, 157],⟨areaIndex (4,7,9),true,(95109/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[255, 208, 238, 13, 22, 32, 196],⟨areaIndex (0,3,7),true,(55911/500000)⟩⟩, .regular ⟨.polynomial 49,[247, 4, 215],⟨areaIndex (0,4,5),true,(75403/250000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 245, 2],⟨areaIndex (0,4,9),true,(20903/50000)⟩⟩, .regular ⟨.polynomial 22,[8, 5, 217],⟨areaIndex (2,4,5),true,(370547/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(370547/1000000)⟩, ⟨areaIndex (0,4,9),true,(20903/50000)⟩, ⟨areaIndex (0,4,5),true,(75403/250000)⟩,
   ⟨areaIndex (0,3,7),true,(55911/500000)⟩, ⟨areaIndex (4,7,9),true,(95109/1000000)⟩, ⟨areaIndex (3,8,9),true,(24221/125000)⟩,
   ⟨areaIndex (2,5,8),true,(16171/125000)⟩, ⟨areaIndex (0,5,8),true,(28903/250000)⟩, ⟨areaIndex (4,8,9),true,(66847/500000)⟩,
   ⟨areaIndex (2,4,8),true,(148179/1000000)⟩, ⟨areaIndex (0,4,7),true,(229951/1000000)⟩, ⟨areaIndex (2,5,7),true,(159627/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[224, 5, 211],⟨areaIndex (3,5,9),true,(47471/125000)⟩⟩, .regular ⟨.polynomial 25,[219, 9, 212],⟨areaIndex (4,5,9),true,(159847/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(75403/250000)⟩⟩, .regular ⟨.polynomial 50,[3],⟨areaIndex (2,3,4),false,(629453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[210, 225, 251, 7, 264, 20, 249],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[210, 223, 12, 255, 259, 5],⟨areaIndex (2,4,8),true,(148191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[211, 224, 13, 256, 31, 237, 17],⟨areaIndex (2,7,8),true,(2209/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[212, 225, 14, 257, 10, 160, 21],⟨areaIndex (3,7,8),true,(79689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[213, 226, 15, 258, 9, 6],⟨areaIndex (4,8,9),true,(133749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[213, 243, 251, 4, 184, 3, 236],⟨areaIndex (4,7,8),true,(12569/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 163, 241, 244, 270, 269, 268],⟨areaIndex (0,1,7),true,(22129/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 164, 242, 245, 266, 265],⟨areaIndex (0,2,7),true,(122667/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(122667/1000000)⟩, ⟨areaIndex (0,1,7),true,(22129/200000)⟩, ⟨areaIndex (4,7,8),true,(12569/125000)⟩,
   ⟨areaIndex (4,8,9),true,(133749/1000000)⟩, ⟨areaIndex (3,7,8),true,(79689/500000)⟩, ⟨areaIndex (2,7,8),true,(2209/20000)⟩,
   ⟨areaIndex (2,4,8),true,(148191/1000000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(629453/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(75403/250000)⟩, ⟨areaIndex (4,5,9),true,(159847/500000)⟩, ⟨areaIndex (3,5,9),true,(47471/125000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 165, 243, 246, 31, 12],⟨areaIndex (2,5,7),true,(79841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 166, 244, 247, 175, 241],⟨areaIndex (3,5,7),false,(312623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[209, 18, 243, 245, 11, 16, 31],⟨areaIndex (0,5,7),true,(168923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 228, 7, 239, 34, 2],⟨areaIndex (2,5,8),true,(129393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[208, 227, 7, 234, 18, 33],⟨areaIndex (0,5,8),true,(723/6250)⟩⟩, .regular ⟨.polynomial 30,[10, 230],⟨areaIndex (2,3,5),true,(7103/10000)⟩⟩,
   .regular ⟨.polynomial 31,[268, 1, 236],⟨areaIndex (0,4,5),true,(3771/12500)⟩⟩, .regular ⟨.polynomial 32,[4, 266, 231],⟨areaIndex (0,5,9),true,(261923/500000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 262, 254],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 5, 239],⟨areaIndex (2,4,5),true,(46323/125000)⟩⟩,
   .regular ⟨.polynomial 37,[246, 14, 235],⟨areaIndex (3,5,7),true,(172689/500000)⟩⟩, .regular ⟨.polynomial 39,[241, 13, 236],⟨areaIndex (4,5,7),true,(35819/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(35819/125000)⟩, ⟨areaIndex (3,5,7),true,(172689/500000)⟩, ⟨areaIndex (2,4,5),true,(46323/125000)⟩,
   ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,5,9),true,(261923/500000)⟩, ⟨areaIndex (0,4,5),true,(3771/12500)⟩,
   ⟨areaIndex (2,3,5),true,(7103/10000)⟩, ⟨areaIndex (0,5,8),true,(723/6250)⟩, ⟨areaIndex (2,5,8),true,(129393/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(168923/500000)⟩, ⟨areaIndex (3,5,7),false,(312623/500000)⟩, ⟨areaIndex (2,5,7),true,(79841/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[242, 15, 235],⟨areaIndex (4,5,9),true,(319749/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 256, 259, 3, 21],⟨areaIndex (2,5,7),true,(159697/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[280, 2, 7, 257, 137],⟨areaIndex (0,4,7),true,(230029/1000000)⟩⟩, .regular ⟨.polynomial 7,[281, 245, 277, 5, 232],⟨areaIndex (2,4,8),true,(148197/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[278, 3, 29, 246, 233],⟨areaIndex (4,8,9),true,(133759/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 240, 9, 247, 221],⟨areaIndex (0,5,8),true,(28961/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 243, 4, 254, 16],⟨areaIndex (2,5,8),true,(32351/250000)⟩⟩, .regular ⟨.polynomial 12,[255, 32, 242, 284, 30, 281, 236],⟨areaIndex (3,8,9),true,(4847/25000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 265, 244, 169, 7, 266, 194],⟨areaIndex (4,7,9),true,(47559/500000)⟩⟩, .regular ⟨.polynomial 48,[292, 245, 275, 13, 22, 32, 233],⟨areaIndex (0,3,7),true,(111971/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[284, 4, 252],⟨areaIndex (0,4,5),true,(75461/250000)⟩⟩, .regular ⟨.polynomial 19,[8, 282, 2],⟨areaIndex (0,4,9),true,(418147/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(418147/1000000)⟩, ⟨areaIndex (0,4,5),true,(75461/250000)⟩, ⟨areaIndex (0,3,7),true,(111971/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(47559/500000)⟩, ⟨areaIndex (3,8,9),true,(4847/25000)⟩, ⟨areaIndex (2,5,8),true,(32351/250000)⟩,
   ⟨areaIndex (0,5,8),true,(28961/250000)⟩, ⟨areaIndex (4,8,9),true,(133759/1000000)⟩, ⟨areaIndex (2,4,8),true,(148197/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(230029/1000000)⟩, ⟨areaIndex (2,5,7),true,(159697/1000000)⟩, ⟨areaIndex (4,5,9),true,(319749/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[8, 5, 254],⟨areaIndex (2,4,5),true,(370601/1000000)⟩⟩, .regular ⟨.polynomial 24,[261, 5, 248],⟨areaIndex (3,5,9),true,(9497/25000)⟩⟩,
   .regular ⟨.polynomial 25,[256, 9, 249],⟨areaIndex (4,5,9),true,(319759/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(75461/250000)⟩⟩,
   .regular ⟨.polynomial 50,[3],⟨areaIndex (2,3,4),false,(629399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[247, 262, 288, 7, 301, 20, 286],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[247, 260, 12, 292, 296, 5],⟨areaIndex (2,4,8),true,(741/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[248, 261, 13, 293, 31, 274, 17],⟨areaIndex (2,7,8),true,(11047/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[249, 262, 14, 294, 10, 197, 21],⟨areaIndex (3,7,8),true,(9973/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[250, 263, 15, 295, 9, 6],⟨areaIndex (4,8,9),true,(133777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[250, 280, 288, 4, 221, 3, 273],⟨areaIndex (4,7,8),true,(100553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 200, 278, 281, 307, 306, 305],⟨areaIndex (0,1,7),true,(55323/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(55323/500000)⟩, ⟨areaIndex (4,7,8),true,(100553/1000000)⟩, ⟨areaIndex (4,8,9),true,(133777/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(9973/62500)⟩, ⟨areaIndex (2,7,8),true,(11047/100000)⟩, ⟨areaIndex (2,4,8),true,(741/5000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(629399/1000000)⟩, ⟨areaIndex (0,2,5),true,(75461/250000)⟩,
   ⟨areaIndex (4,5,9),true,(319759/1000000)⟩, ⟨areaIndex (3,5,9),true,(9497/25000)⟩, ⟨areaIndex (2,4,5),true,(370601/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 201, 279, 282, 30, 11],⟨areaIndex (2,5,7),true,(159713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 202, 280, 283, 211, 277],⟨areaIndex (3,5,7),false,(312611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[245, 17, 279, 281, 10, 15, 30],⟨areaIndex (0,5,7),true,(16911/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 264, 6, 275, 33, 2],⟨areaIndex (2,5,8),true,(129411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[244, 263, 6, 270, 17, 32],⟨areaIndex (0,5,8),true,(115867/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 266],⟨areaIndex (2,3,5),true,(8879/12500)⟩⟩,
   .regular ⟨.polynomial 31,[304, 1, 272],⟨areaIndex (0,4,5),true,(301867/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 302, 267],⟨areaIndex (0,5,9),true,(26211/50000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 4, 274],⟨areaIndex (2,4,5),true,(370611/1000000)⟩⟩, .regular ⟨.polynomial 37,[281, 12, 270],⟨areaIndex (3,5,7),true,(10799/31250)⟩⟩,
   .regular ⟨.polynomial 39,[276, 11, 271],⟨areaIndex (4,5,7),true,(286553/1000000)⟩⟩, .regular ⟨.polynomial 40,[277, 13, 270],⟨areaIndex (4,5,9),true,(319777/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(319777/1000000)⟩, ⟨areaIndex (4,5,7),true,(286553/1000000)⟩, ⟨areaIndex (3,5,7),true,(10799/31250)⟩,
   ⟨areaIndex (2,4,5),true,(370611/1000000)⟩, ⟨areaIndex (0,5,9),true,(26211/50000)⟩, ⟨areaIndex (0,4,5),true,(301867/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(8879/12500)⟩, ⟨areaIndex (0,5,8),true,(115867/1000000)⟩, ⟨areaIndex (2,5,8),true,(129411/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(16911/50000)⟩, ⟨areaIndex (3,5,7),false,(312611/500000)⟩, ⟨areaIndex (2,5,7),true,(159713/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 4,[6, 291, 294, 3, 19],⟨areaIndex (2,5,7),true,(79859/500000)⟩⟩, .regular ⟨.polynomial 6,[315, 2, 6, 292, 172],⟨areaIndex (0,4,7),true,(46011/200000)⟩⟩,
   .regular ⟨.polynomial 7,[316, 280, 312, 5, 267],⟨areaIndex (2,4,8),true,(74101/500000)⟩⟩, .regular ⟨.polynomial 8,[313, 3, 27, 281, 268],⟨areaIndex (4,8,9),true,(6689/50000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 275, 8, 282, 256],⟨areaIndex (0,5,8),true,(57961/500000)⟩⟩, .regular ⟨.polynomial 43,[11, 278, 4, 289, 15],⟨areaIndex (2,5,8),true,(25883/200000)⟩⟩,
   .regular ⟨.polynomial 12,[290, 30, 277, 319, 28, 316, 271],⟨areaIndex (3,8,9),true,(48479/250000)⟩⟩, .regular ⟨.polynomial 47,[8, 300, 279, 204, 7, 301, 229],⟨areaIndex (4,7,9),true,(95121/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[327, 280, 310, 12, 20, 30, 268],⟨areaIndex (0,3,7),true,(112021/1000000)⟩⟩, .regular ⟨.polynomial 49,[319, 4, 287],⟨areaIndex (0,4,5),true,(150961/500000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 317, 2],⟨areaIndex (0,4,9),true,(6534/15625)⟩⟩, .regular ⟨.polynomial 22,[8, 5, 289],⟨areaIndex (2,4,5),true,(370617/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(370617/1000000)⟩, ⟨areaIndex (0,4,9),true,(6534/15625)⟩, ⟨areaIndex (0,4,5),true,(150961/500000)⟩,
   ⟨areaIndex (0,3,7),true,(112021/1000000)⟩, ⟨areaIndex (4,7,9),true,(95121/1000000)⟩, ⟨areaIndex (3,8,9),true,(48479/250000)⟩,
   ⟨areaIndex (2,5,8),true,(25883/200000)⟩, ⟨areaIndex (0,5,8),true,(57961/500000)⟩, ⟨areaIndex (4,8,9),true,(6689/50000)⟩,
   ⟨areaIndex (2,4,8),true,(74101/500000)⟩, ⟨areaIndex (0,4,7),true,(46011/200000)⟩, ⟨areaIndex (2,5,7),true,(79859/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[296, 5, 283],⟨areaIndex (3,5,9),true,(94979/250000)⟩⟩, .regular ⟨.polynomial 25,[291, 9, 284],⟨areaIndex (4,5,9),true,(15989/50000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(150961/500000)⟩⟩, .regular ⟨.polynomial 50,[3],⟨areaIndex (2,3,4),false,(629383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[281, 294, 11, 326, 330, 4],⟨areaIndex (2,4,8),true,(148203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[282, 295, 12, 327, 8, 230, 19],⟨areaIndex (3,7,8),true,(39909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[283, 296, 13, 328, 7, 4],⟨areaIndex (4,8,9),true,(66893/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[283, 313, 321, 37, 254, 2, 306],⟨areaIndex (4,7,8),true,(50277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 233, 311, 314, 340, 339, 338],⟨areaIndex (0,1,7),true,(110647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[276, 13, 310, 312, 6, 11, 25],⟨areaIndex (0,5,7),true,(338347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[274, 293, 3, 300, 12, 26],⟨areaIndex (0,5,8),true,(11593/100000)⟩⟩, .regular ⟨.polynomial 31,[333, 0, 301],⟨areaIndex (0,4,5),true,(30193/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(30193/100000)⟩, ⟨areaIndex (0,5,8),true,(11593/100000)⟩, ⟨areaIndex (0,5,7),true,(338347/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(110647/1000000)⟩, ⟨areaIndex (4,7,8),true,(50277/500000)⟩, ⟨areaIndex (4,8,9),true,(66893/500000)⟩,
   ⟨areaIndex (3,7,8),true,(39909/250000)⟩, ⟨areaIndex (2,4,8),true,(148203/1000000)⟩, ⟨areaIndex (2,3,4),false,(629383/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(150961/500000)⟩, ⟨areaIndex (4,5,9),true,(15989/50000)⟩, ⟨areaIndex (3,5,9),true,(94979/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[2, 331, 296],⟨areaIndex (0,5,9),true,(524347/1000000)⟩⟩, .regular ⟨.polynomial 37,[309, 7, 298],⟨areaIndex (3,5,7),true,(86409/250000)⟩⟩,
   .regular ⟨.polynomial 39,[304, 6, 299],⟨areaIndex (4,5,7),true,(143277/500000)⟩⟩, .regular ⟨.polynomial 40,[305, 8, 298],⟨areaIndex (4,5,9),true,(159893/500000)⟩⟩,
   .regular ⟨.polynomial 6,[342, 1, 4, 319, 199],⟨areaIndex (0,4,7),true,(14379/62500)⟩⟩, .regular ⟨.polynomial 8,[339, 1, 18, 307, 294],⟨areaIndex (4,8,9),true,(133787/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 301, 5, 308, 282],⟨areaIndex (0,5,8),true,(115949/1000000)⟩⟩, .regular ⟨.polynomial 12,[315, 20, 302, 344, 18, 341, 296],⟨areaIndex (3,8,9),true,(24241/125000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 325, 304, 229, 4, 326, 254],⟨areaIndex (4,7,9),true,(47561/500000)⟩⟩, .regular ⟨.polynomial 48,[352, 305, 335, 8, 12, 20, 293],⟨areaIndex (0,3,7),true,(56019/500000)⟩⟩,
   .regular ⟨.polynomial 49,[344, 3, 312],⟨areaIndex (0,4,5),true,(301949/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 342, 2],⟨areaIndex (0,4,9),true,(209093/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(209093/500000)⟩, ⟨areaIndex (0,4,5),true,(301949/1000000)⟩, ⟨areaIndex (0,3,7),true,(56019/500000)⟩,
   ⟨areaIndex (4,7,9),true,(47561/500000)⟩, ⟨areaIndex (3,8,9),true,(24241/125000)⟩, ⟨areaIndex (0,5,8),true,(115949/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(133787/1000000)⟩, ⟨areaIndex (0,4,7),true,(14379/62500)⟩, ⟨areaIndex (4,5,9),true,(159893/500000)⟩,
   ⟨areaIndex (4,5,7),true,(143277/500000)⟩, ⟨areaIndex (3,5,7),true,(86409/250000)⟩, ⟨areaIndex (0,5,9),true,(524347/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[320, 4, 307],⟨areaIndex (3,5,9),true,(47491/125000)⟩⟩, .regular ⟨.polynomial 25,[315, 7, 308],⟨areaIndex (4,5,9),true,(319787/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(301949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[304, 317, 8, 349, 5, 252, 13],⟨areaIndex (3,7,8),true,(159659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[305, 318, 9, 350, 4, 2],⟨areaIndex (4,8,9),true,(133789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[296, 8, 330, 332, 2, 6, 16],⟨areaIndex (0,5,7),true,(33839/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[294, 313, 1, 320, 7, 17],⟨areaIndex (0,5,8),true,(7247/62500)⟩⟩, .regular ⟨.polynomial 31,[353, 0, 321],⟨areaIndex (0,4,5),true,(4718/15625)⟩⟩,
   .regular ⟨.polynomial 32,[2, 351, 316],⟨areaIndex (0,5,9),true,(52439/100000)⟩⟩, .regular ⟨.polynomial 37,[329, 5, 318],⟨areaIndex (3,5,7),true,(345659/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[324, 5, 317],⟨areaIndex (4,5,9),true,(319789/1000000)⟩⟩, .regular ⟨.polynomial 6,[361, 20, 3, 338, 218],⟨areaIndex (0,4,7),true,(230067/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(230067/1000000)⟩, ⟨areaIndex (4,5,9),true,(319789/1000000)⟩, ⟨areaIndex (3,5,7),true,(345659/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(52439/100000)⟩, ⟨areaIndex (0,4,5),true,(4718/15625)⟩, ⟨areaIndex (0,5,8),true,(7247/62500)⟩,
   ⟨areaIndex (0,5,7),true,(33839/100000)⟩, ⟨areaIndex (4,8,9),true,(133789/1000000)⟩, ⟨areaIndex (3,7,8),true,(159659/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(301949/1000000)⟩, ⟨areaIndex (4,5,9),true,(319787/1000000)⟩, ⟨areaIndex (3,5,9),true,(47491/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 42,[4, 319, 3, 326, 300],⟨areaIndex (0,5,8),true,(57979/500000)⟩⟩, .regular ⟨.polynomial 12,[333, 13, 320, 362, 12, 359, 314],⟨areaIndex (3,8,9),true,(48483/250000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 343, 322, 247, 3, 344, 272],⟨areaIndex (4,7,9),true,(95123/1000000)⟩⟩, .regular ⟨.polynomial 48,[370, 323, 353, 6, 30, 14, 311],⟨areaIndex (0,3,7),true,(28011/250000)⟩⟩,
   .regular ⟨.polynomial 49,[362, 3, 330],⟨areaIndex (0,4,5),true,(150979/500000)⟩⟩, .regular ⟨.polynomial 19,[5, 360, 2],⟨areaIndex (0,4,9),true,(41819/100000)⟩⟩,
   .regular ⟨.polynomial 24,[338, 4, 325],⟨areaIndex (3,5,9),true,(94983/250000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (0,2,5),true,(150979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[321, 334, 7, 366, 4, 269, 10],⟨areaIndex (3,7,8),true,(159667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[312, 6, 346, 348, 1, 4, 12],⟨areaIndex (0,5,7),true,(67681/200000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 365, 330],⟨areaIndex (0,5,9),true,(104881/200000)⟩⟩, .regular ⟨.polynomial 37,[343, 2, 332],⟨areaIndex (3,5,7),true,(345667/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(345667/1000000)⟩, ⟨areaIndex (0,5,9),true,(104881/200000)⟩, ⟨areaIndex (0,5,7),true,(67681/200000)⟩,
   ⟨areaIndex (3,7,8),true,(159667/1000000)⟩, ⟨areaIndex (0,2,5),true,(150979/500000)⟩, ⟨areaIndex (3,5,9),true,(94983/250000)⟩,
   ⟨areaIndex (0,4,9),true,(41819/100000)⟩, ⟨areaIndex (0,4,5),true,(150979/500000)⟩, ⟨areaIndex (0,3,7),true,(28011/250000)⟩,
   ⟨areaIndex (4,7,9),true,(95123/1000000)⟩, ⟨areaIndex (3,8,9),true,(48483/250000)⟩, ⟨areaIndex (0,5,8),true,(57979/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 12,[344, 6, 331, 373, 5, 370, 325],⟨areaIndex (3,8,9),true,(96967/500000)⟩⟩, .regular ⟨.polynomial 24,[345, 0, 332],⟨areaIndex (3,5,9),true,(189967/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(189967/500000)⟩, ⟨areaIndex (3,8,9),true,(96967/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(104881/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(345667/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(189967/500000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllStage1
