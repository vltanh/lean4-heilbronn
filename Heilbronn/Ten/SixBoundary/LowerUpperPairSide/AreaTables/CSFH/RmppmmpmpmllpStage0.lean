module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(95119/200000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((171661/500000),(1165687/2000000)), ((161067/250000),(1)), ((21133/200000),(323581/500000)), ((119863/1000000),(8759/15625)), ((514501/1000000),(858231/1000000)), ((47813/250000),(121297/200000)), ((131993/1000000),(185757/500000)), ((627501/1000000),(420219/500000)), ((186659/250000),(1)), ((119863/1000000),(550629/1000000))]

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(264551218247/400000000000)⟩, ⟨areaIndex (4,5,6),false,(1071724556403/2000000000000)⟩, ⟨areaIndex (3,5,9),false,(202674963/250000000)⟩,
   ⟨areaIndex (2,4,9),false,(283698035489/500000000000)⟩, ⟨areaIndex (2,4,5),false,(344556282711/500000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(319100287/500000000)⟩, ⟨areaIndex (1,8,9),false,(11694621069/15625000000)⟩, ⟨areaIndex (1,5,9),false,(190500746431/200000000000)⟩,
   ⟨areaIndex (1,5,8),false,(35464909441/100000000000)⟩, ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(1025964259119/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(171182345137/200000000000)⟩, ⟨areaIndex (0,1,8),false,(653332061/1953125000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(171661/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(598947447487/2000000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(37293231379/250000000000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(64015889761/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(314446331323/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(867871399/2000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(8460344849/50000000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(109185359953/400000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(44751183421/100000000000)⟩,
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
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (264551218247/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,6) true false
      [((-1),[4, 7]), ((-1),[5, 6]), ((1),[4, 5]), ((1),[6])] (1071724556403/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (202674963/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (283698035489/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (344556282711/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190500746431/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (171182345137/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (37293231379/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (64015889761/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (314446331323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (8460344849/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (109185359953/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (44751183421/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 3 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 5 2 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 2 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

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

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,8) 6

def clause30 : Clause := [(relation30.index facts true).getD []]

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

def terms50 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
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
   clause50_holds S hs,
   clause51_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 57, 23],⟨areaIndex (0,4,9),true,(177603/500000)⟩⟩, .regular ⟨.polynomial 1,[50, 49, 21],⟨areaIndex (1,5,9),true,(83793/250000)⟩⟩,
   .regular ⟨.polynomial 2,[76, 48, 69, 58, 18],⟨areaIndex (1,2,5),true,(10397/62500)⟩⟩, .regular ⟨.polynomial 3,[72, 44, 71, 47, 9],⟨areaIndex (0,2,7),true,(3027/25000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 45, 48, 46, 10],⟨areaIndex (2,5,7),true,(3779/25000)⟩⟩, .regular ⟨.polynomial 5,[59, 49, 57, 52, 17],⟨areaIndex (3,4,7),true,(98281/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 33, 69, 47, 10],⟨areaIndex (0,4,7),true,(54709/250000)⟩⟩, .regular ⟨.polynomial 7,[68, 32, 6, 33, 20],⟨areaIndex (4,8,9),true,(114977/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 27, 6, 40, 10],⟨areaIndex (1,5,8),true,(110593/1000000)⟩⟩, .regular ⟨.polynomial 9,[55, 28, 48, 41, 11],⟨areaIndex (2,5,8),true,(55809/500000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 71, 31, 74, 42, 3, 23],⟨areaIndex (3,7,8),true,(6987/50000)⟩⟩, .regular ⟨.polynomial 11,[43, 10, 30, 75, 42, 72, 24],⟨areaIndex (3,8,9),true,(164463/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(164463/1000000)⟩, ⟨areaIndex (3,7,8),true,(6987/50000)⟩, ⟨areaIndex (2,5,8),true,(55809/500000)⟩,
   ⟨areaIndex (1,5,8),true,(110593/1000000)⟩, ⟨areaIndex (4,8,9),true,(114977/1000000)⟩, ⟨areaIndex (0,4,7),true,(54709/250000)⟩,
   ⟨areaIndex (3,4,7),true,(98281/1000000)⟩, ⟨areaIndex (2,5,7),true,(3779/25000)⟩, ⟨areaIndex (0,2,7),true,(3027/25000)⟩,
   ⟨areaIndex (1,2,5),true,(10397/62500)⟩, ⟨areaIndex (1,5,9),true,(83793/250000)⟩, ⟨areaIndex (0,4,9),true,(177603/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 9, 53, 65, 56, 62, 18],⟨areaIndex (1,5,7),true,(157917/1000000)⟩⟩, .regular ⟨.polynomial 13,[33, 81, 70, 55, 72, 54, 16],⟨areaIndex (0,5,7),true,(21919/125000)⟩⟩,
   .regular ⟨.polynomial 14,[82, 46, 75, 60, 79, 50, 29],⟨areaIndex (2,4,8),true,(75049/500000)⟩⟩, .regular ⟨.polynomial 15,[71, 42, 68, 56, 12, 9, 20],⟨areaIndex (1,4,7),true,(160781/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[89, 42, 69, 77, 87, 51, 31],⟨areaIndex (1,4,8),true,(47187/500000)⟩⟩, .regular ⟨.polynomial 17,[90, 38, 69, 77, 87, 49, 26],⟨areaIndex (0,3,7),true,(46841/500000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 75, 47],⟨areaIndex (0,3,9),true,(139841/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 76, 42],⟨areaIndex (0,4,9),true,(101209/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 77, 40],⟨areaIndex (0,5,9),true,(45169/125000)⟩⟩, .regular ⟨.polynomial 21,[4, 12, 47],⟨areaIndex (1,4,5),true,(297967/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 12, 48],⟨areaIndex (2,4,5),true,(88679/250000)⟩⟩, .regular ⟨.polynomial 23,[55, 12, 44],⟨areaIndex (3,5,7),true,(16287/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16287/50000)⟩, ⟨areaIndex (2,4,5),true,(88679/250000)⟩, ⟨areaIndex (1,4,5),true,(297967/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(45169/125000)⟩, ⟨areaIndex (0,4,9),true,(101209/250000)⟩, ⟨areaIndex (0,3,9),true,(139841/500000)⟩,
   ⟨areaIndex (0,3,7),true,(46841/500000)⟩, ⟨areaIndex (1,4,8),true,(47187/500000)⟩, ⟨areaIndex (1,4,7),true,(160781/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75049/500000)⟩, ⟨areaIndex (0,5,7),true,(21919/125000)⟩, ⟨areaIndex (1,5,7),true,(157917/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 12, 43],⟨areaIndex (3,5,9),true,(350463/1000000)⟩⟩, .regular ⟨.polynomial 25,[51, 17, 44],⟨areaIndex (4,5,9),true,(300977/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[43],⟨areaIndex (1,8,9),true,(409493/1000000)⟩⟩, .regular ⟨.polynomial 27,[83],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 28,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[75],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[44, 59, 87, 12, 104, 86, 85],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[44, 57, 91, 92, 101, 15, 18],⟨areaIndex (1,7,8),true,(117057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[45, 58, 92, 93, 28, 73, 27],⟨areaIndex (2,7,8),true,(54317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[46, 59, 93, 94, 14, 67, 8],⟨areaIndex (3,8,9),true,(2169/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[47, 60, 94, 95, 14, 8],⟨areaIndex (4,8,9),true,(63979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[47, 79, 87, 4, 18, 20, 70],⟨areaIndex (4,7,8),true,(20167/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(20167/200000)⟩, ⟨areaIndex (4,8,9),true,(63979/500000)⟩, ⟨areaIndex (3,8,9),true,(2169/12500)⟩,
   ⟨areaIndex (2,7,8),true,(54317/500000)⟩, ⟨areaIndex (1,7,8),true,(117057/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(409493/1000000)⟩, ⟨areaIndex (4,5,9),true,(300977/1000000)⟩, ⟨areaIndex (3,5,9),true,(350463/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 54, 84, 4, 90, 71, 70],⟨areaIndex (3,4,7),true,(135363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[43, 0, 78, 81, 111, 110, 109],⟨areaIndex (0,1,7),true,(110403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[44, 1, 79, 82, 10, 91, 16],⟨areaIndex (1,5,7),true,(332751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[45, 2, 80, 83, 85, 16],⟨areaIndex (2,5,7),true,(152821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[46, 3, 81, 84, 11, 76],⟨areaIndex (3,5,7),false,(157277/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[47, 4, 82, 85, 45, 11],⟨areaIndex (4,5,7),false,(266433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[45, 65, 79, 83, 109, 105, 21],⟨areaIndex (0,5,7),true,(146249/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 64, 32, 75, 96, 4],⟨areaIndex (1,5,8),true,(71079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 65, 33, 76, 90, 4],⟨areaIndex (2,5,8),true,(1956/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[4, 66, 34, 77, 90, 85, 83],⟨areaIndex (2,6,8),true,(7531/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[47, 68, 70, 72, 9, 22, 76],⟨areaIndex (3,7,8),true,(17593/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[5, 68, 11, 73, 110, 4],⟨areaIndex (0,5,8),true,(49871/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(49871/500000)⟩, ⟨areaIndex (3,7,8),true,(17593/125000)⟩, ⟨areaIndex (2,6,8),true,(7531/62500)⟩,
   ⟨areaIndex (2,5,8),true,(1956/15625)⟩, ⟨areaIndex (1,5,8),true,(71079/500000)⟩, ⟨areaIndex (0,5,7),true,(146249/500000)⟩,
   ⟨areaIndex (4,5,7),false,(266433/500000)⟩, ⟨areaIndex (3,5,7),false,(157277/250000)⟩, ⟨areaIndex (2,5,7),true,(152821/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(332751/1000000)⟩, ⟨areaIndex (0,1,7),true,(110403/1000000)⟩, ⟨areaIndex (3,4,7),true,(135363/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[15, 69],⟨areaIndex (2,3,5),true,(177121/250000)⟩⟩, .regular ⟨.polynomial 30,[115, 107, 3],⟨areaIndex (0,2,8),true,(4789/15625)⟩⟩,
   .regular ⟨.polynomial 31,[111, 2, 76],⟨areaIndex (0,4,5),true,(142871/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 108, 71],⟨areaIndex (0,5,9),true,(239249/500000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 104, 96],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 34,[36, 9, 79],⟨areaIndex (1,4,5),true,(82383/250000)⟩⟩,
   .regular ⟨.polynomial 35,[98, 95, 17],⟨areaIndex (2,3,4),true,(321363/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 10, 81],⟨areaIndex (2,4,5),true,(184141/500000)⟩⟩,
   .regular ⟨.polynomial 37,[88, 9, 77],⟨areaIndex (3,5,7),true,(40843/125000)⟩⟩, .regular ⟨.polynomial 38,[89, 23, 76],⟨areaIndex (3,5,9),true,(2247/6250)⟩⟩,
   .regular ⟨.polynomial 39,[84, 22, 79],⟨areaIndex (4,5,7),true,(57367/200000)⟩⟩, .regular ⟨.polynomial 40,[85, 24, 78],⟨areaIndex (4,5,9),true,(156979/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(156979/500000)⟩, ⟨areaIndex (4,5,7),true,(57367/200000)⟩, ⟨areaIndex (3,5,9),true,(2247/6250)⟩,
   ⟨areaIndex (3,5,7),true,(40843/125000)⟩, ⟨areaIndex (2,4,5),true,(184141/500000)⟩, ⟨areaIndex (2,3,4),true,(321363/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(82383/250000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(239249/500000)⟩,
   ⟨areaIndex (0,4,5),true,(142871/500000)⟩, ⟨areaIndex (0,2,8),true,(4789/15625)⟩, ⟨areaIndex (2,3,5),true,(177121/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[114, 21, 112, 6, 71],⟨areaIndex (1,4,7),true,(22097/125000)⟩⟩, .regular ⟨.polynomial 4,[12, 102, 105, 5, 67],⟨areaIndex (2,5,7),true,(39227/250000)⟩⟩,
   .regular ⟨.polynomial 6,[130, 3, 11, 103, 66],⟨areaIndex (0,4,7),true,(112417/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 82, 11, 89, 63],⟨areaIndex (0,5,8),true,(107463/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 85, 2, 96, 23],⟨areaIndex (2,5,8),true,(127929/1000000)⟩⟩, .regular ⟨.polynomial 44,[116, 84, 38, 97, 74],⟨areaIndex (3,8,9),true,(47829/250000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 85, 39, 92, 75],⟨areaIndex (4,8,9),true,(132129/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 50, 88, 121, 99, 6, 77],⟨areaIndex (3,7,8),true,(150353/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 111, 88, 13, 8, 112, 39],⟨areaIndex (4,7,9),true,(47277/500000)⟩⟩, .regular ⟨.polynomial 14,[137, 101, 130, 20, 19, 105, 84],⟨areaIndex (2,4,8),true,(77267/500000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 11, 123, 111, 42, 33, 41],⟨areaIndex (1,4,7),true,(25163/125000)⟩⟩, .regular ⟨.polynomial 48,[144, 91, 123, 19, 33, 13, 79],⟨areaIndex (0,3,7),true,(105111/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(105111/1000000)⟩, ⟨areaIndex (1,4,7),true,(25163/125000)⟩, ⟨areaIndex (2,4,8),true,(77267/500000)⟩,
   ⟨areaIndex (4,7,9),true,(47277/500000)⟩, ⟨areaIndex (3,7,8),true,(150353/1000000)⟩, ⟨areaIndex (4,8,9),true,(132129/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47829/250000)⟩, ⟨areaIndex (2,5,8),true,(127929/1000000)⟩, ⟨areaIndex (0,5,8),true,(107463/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(112417/500000)⟩, ⟨areaIndex (2,5,7),true,(39227/250000)⟩, ⟨areaIndex (1,4,7),true,(22097/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[133, 8, 98],⟨areaIndex (0,4,5),true,(293463/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 130, 4],⟨areaIndex (0,4,9),true,(103097/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 9, 100],⟨areaIndex (2,4,5),true,(375463/1000000)⟩⟩, .regular ⟨.polynomial 23,[107, 7, 96],⟨areaIndex (3,5,7),true,(336353/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[108, 10, 95],⟨areaIndex (3,5,9),true,(94329/250000)⟩⟩, .regular ⟨.polynomial 25,[103, 10, 96],⟨areaIndex (4,5,9),true,(318129/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5],⟨areaIndex (0,2,5),true,(293463/1000000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (3,4,5),false,(72879/250000)⟩⟩,
   .regular ⟨.polynomial 51,[25],⟨areaIndex (2,4,5),false,(678637/1000000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,3,4),false,(624537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[96, 111, 139, 10, 156, 29, 137],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[96, 109, 19, 144, 79, 124, 21],⟨areaIndex (2,7,8),true,(27419/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(27419/250000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(624537/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(678637/1000000)⟩, ⟨areaIndex (3,4,5),false,(72879/250000)⟩, ⟨areaIndex (0,2,5),true,(293463/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(318129/1000000)⟩, ⟨areaIndex (3,5,9),true,(94329/250000)⟩, ⟨areaIndex (3,5,7),true,(336353/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(375463/1000000)⟩, ⟨areaIndex (0,4,9),true,(103097/250000)⟩, ⟨areaIndex (0,4,5),true,(293463/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[97, 110, 20, 145, 12, 47, 8],⟨areaIndex (3,7,8),true,(15337/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[98, 111, 21, 146, 11, 7],⟨areaIndex (4,8,9),true,(132437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[98, 130, 138, 3, 69, 16, 121],⟨areaIndex (4,7,8),true,(10143/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 50, 128, 131, 161, 160, 159],⟨areaIndex (0,1,7),true,(1731/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 51, 129, 132, 157, 156],⟨areaIndex (0,2,7),true,(7733/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 52, 130, 133, 40, 14],⟨areaIndex (2,5,7),true,(16141/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 53, 131, 134, 61, 126],⟨areaIndex (3,5,7),false,(623029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 54, 132, 135, 10, 11],⟨areaIndex (4,5,7),false,(103987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[95, 23, 129, 133, 13, 19, 40],⟨areaIndex (0,5,7),true,(323791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 114, 8, 125, 44, 3],⟨areaIndex (2,5,8),true,(129849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[3, 115, 9, 126, 139, 134, 132],⟨areaIndex (2,6,8),true,(30191/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 116, 8, 121, 22, 2],⟨areaIndex (0,5,8),true,(110407/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(110407/1000000)⟩, ⟨areaIndex (2,6,8),true,(30191/250000)⟩, ⟨areaIndex (2,5,8),true,(129849/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(323791/1000000)⟩, ⟨areaIndex (4,5,7),false,(103987/200000)⟩, ⟨areaIndex (3,5,7),false,(623029/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(16141/100000)⟩, ⟨areaIndex (0,2,7),true,(7733/62500)⟩, ⟨areaIndex (0,1,7),true,(1731/15625)⟩,
   ⟨areaIndex (4,7,8),true,(10143/100000)⟩, ⟨areaIndex (4,8,9),true,(132437/1000000)⟩, ⟨areaIndex (3,7,8),true,(15337/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[12, 117],⟨areaIndex (2,3,5),true,(354763/500000)⟩⟩, .regular ⟨.polynomial 30,[163, 155, 2],⟨areaIndex (0,2,8),true,(76691/250000)⟩⟩,
   .regular ⟨.polynomial 31,[159, 2, 124],⟨areaIndex (0,4,5),true,(296407/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 156, 119],⟨areaIndex (0,5,9),true,(509791/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 152, 144],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 36,[31, 7, 127],⟨areaIndex (2,4,5),true,(377383/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[134, 17, 123],⟨areaIndex (3,5,7),true,(33937/100000)⟩⟩, .regular ⟨.polynomial 39,[129, 16, 124],⟨areaIndex (4,5,7),true,(28743/100000)⟩⟩,
   .regular ⟨.polynomial 40,[130, 18, 123],⟨areaIndex (4,5,9),true,(318437/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 146, 149, 3, 23],⟨areaIndex (2,5,7),true,(161851/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[174, 2, 7, 147, 25],⟨areaIndex (0,4,7),true,(115079/500000)⟩⟩, .regular ⟨.polynomial 7,[168, 2, 33, 133, 120],⟨areaIndex (4,8,9),true,(132493/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(132493/1000000)⟩, ⟨areaIndex (0,4,7),true,(115079/500000)⟩, ⟨areaIndex (2,5,7),true,(161851/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(318437/1000000)⟩, ⟨areaIndex (4,5,7),true,(28743/100000)⟩, ⟨areaIndex (3,5,7),true,(33937/100000)⟩,
   ⟨areaIndex (2,4,5),true,(377383/1000000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩, ⟨areaIndex (0,5,9),true,(509791/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(296407/1000000)⟩, ⟨areaIndex (0,2,8),true,(76691/250000)⟩, ⟨areaIndex (2,3,5),true,(354763/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[9, 127, 8, 134, 108],⟨areaIndex (0,5,8),true,(113363/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 130, 3, 141, 18],⟨areaIndex (2,5,8),true,(130071/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[142, 36, 129, 174, 33, 171, 123],⟨areaIndex (3,8,9),true,(96327/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 94, 132, 165, 143, 40, 121],⟨areaIndex (3,7,8),true,(156311/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 155, 132, 57, 7, 156, 83],⟨areaIndex (4,7,9),true,(47537/500000)⟩⟩, .regular ⟨.polynomial 14,[181, 145, 174, 16, 15, 149, 128],⟨areaIndex (2,4,8),true,(154673/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[187, 134, 166, 14, 26, 37, 122],⟨areaIndex (0,3,7),true,(5519/50000)⟩⟩, .regular ⟨.polynomial 49,[176, 6, 141],⟨areaIndex (0,4,5),true,(299363/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 173, 3],⟨areaIndex (0,4,9),true,(52279/125000)⟩⟩, .regular ⟨.polynomial 22,[3, 7, 143],⟨areaIndex (2,4,5),true,(23609/62500)⟩⟩,
   .regular ⟨.polynomial 23,[150, 6, 139],⟨areaIndex (3,5,7),true,(342311/1000000)⟩⟩, .regular ⟨.polynomial 24,[151, 8, 138],⟨areaIndex (3,5,9),true,(189327/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(189327/500000)⟩, ⟨areaIndex (3,5,7),true,(342311/1000000)⟩, ⟨areaIndex (2,4,5),true,(23609/62500)⟩,
   ⟨areaIndex (0,4,9),true,(52279/125000)⟩, ⟨areaIndex (0,4,5),true,(299363/1000000)⟩, ⟨areaIndex (0,3,7),true,(5519/50000)⟩,
   ⟨areaIndex (2,4,8),true,(154673/1000000)⟩, ⟨areaIndex (4,7,9),true,(47537/500000)⟩, ⟨areaIndex (3,7,8),true,(156311/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(96327/500000)⟩, ⟨areaIndex (2,5,8),true,(130071/1000000)⟩, ⟨areaIndex (0,5,8),true,(113363/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[146, 12, 139],⟨areaIndex (4,5,9),true,(318493/1000000)⟩⟩, .regular ⟨.polynomial 50,[5],⟨areaIndex (0,2,5),true,(299363/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4],⟨areaIndex (2,3,4),false,(38891/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[137, 152, 180, 8, 197, 22, 178],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[137, 150, 15, 185, 35, 165, 18],⟨areaIndex (2,7,8),true,(27763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[138, 151, 16, 186, 10, 88, 6],⟨areaIndex (3,7,8),true,(39487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[139, 152, 17, 187, 9, 5],⟨areaIndex (4,8,9),true,(66781/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[139, 171, 179, 3, 110, 13, 162],⟨areaIndex (4,7,8),true,(12681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 91, 169, 172, 202, 201, 200],⟨areaIndex (0,1,7),true,(110849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 92, 170, 173, 198, 197],⟨areaIndex (0,2,7),true,(62091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 93, 171, 174, 33, 12],⟨areaIndex (2,5,7),true,(162499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 94, 172, 175, 102, 167],⟨areaIndex (3,5,7),false,(155497/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(155497/250000)⟩, ⟨areaIndex (2,5,7),true,(162499/1000000)⟩, ⟨areaIndex (0,2,7),true,(62091/500000)⟩,
   ⟨areaIndex (0,1,7),true,(110849/1000000)⟩, ⟨areaIndex (4,7,8),true,(12681/125000)⟩, ⟨areaIndex (4,8,9),true,(66781/500000)⟩,
   ⟨areaIndex (3,7,8),true,(39487/250000)⟩, ⟨areaIndex (2,7,8),true,(27763/250000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(38891/62500)⟩, ⟨areaIndex (0,2,5),true,(299363/1000000)⟩, ⟨areaIndex (4,5,9),true,(318493/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[135, 19, 169, 173, 10, 16, 32],⟨areaIndex (0,5,7),true,(333853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 154, 7, 165, 36, 2],⟨areaIndex (2,5,8),true,(26077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[2, 155, 8, 166, 179, 174, 172],⟨areaIndex (2,6,8),true,(12081/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[135, 154, 8, 161, 19, 35],⟨areaIndex (0,5,8),true,(113779/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 157],⟨areaIndex (2,3,5),true,(355451/500000)⟩⟩, .regular ⟨.polynomial 30,[203, 195, 2],⟨areaIndex (0,2,8),true,(30681/100000)⟩⟩,
   .regular ⟨.polynomial 31,[199, 2, 164],⟨areaIndex (0,4,5),true,(299779/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 196, 159],⟨areaIndex (0,5,9),true,(519853/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 192, 184],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 7, 167],⟨areaIndex (2,4,5),true,(189029/500000)⟩⟩,
   .regular ⟨.polynomial 37,[174, 16, 163],⟨areaIndex (3,5,7),true,(85987/250000)⟩⟩, .regular ⟨.polynomial 39,[169, 15, 164],⟨areaIndex (4,5,7),true,(35931/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(35931/125000)⟩, ⟨areaIndex (3,5,7),true,(85987/250000)⟩, ⟨areaIndex (2,4,5),true,(189029/500000)⟩,
   ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,5,9),true,(519853/1000000)⟩, ⟨areaIndex (0,4,5),true,(299779/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(30681/100000)⟩, ⟨areaIndex (2,3,5),true,(355451/500000)⟩, ⟨areaIndex (0,5,8),true,(113779/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(12081/100000)⟩, ⟨areaIndex (2,5,8),true,(26077/200000)⟩, ⟨areaIndex (0,5,7),true,(333853/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[170, 17, 163],⟨areaIndex (4,5,9),true,(159781/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 186, 189, 3, 22],⟨areaIndex (2,5,7),true,(162751/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[214, 2, 7, 187, 65],⟨areaIndex (0,4,7),true,(28829/125000)⟩⟩, .regular ⟨.polynomial 7,[208, 2, 30, 173, 160],⟨areaIndex (4,8,9),true,(33439/250000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 167, 8, 174, 148],⟨areaIndex (0,5,8),true,(28813/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 170, 3, 181, 17],⟨areaIndex (2,5,8),true,(130629/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[182, 33, 169, 214, 30, 211, 163],⟨areaIndex (3,8,9),true,(48489/250000)⟩⟩, .regular ⟨.polynomial 47,[7, 194, 171, 96, 6, 195, 122],⟨areaIndex (4,7,9),true,(95191/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[220, 184, 213, 15, 14, 188, 167],⟨areaIndex (2,4,8),true,(154823/1000000)⟩⟩, .regular ⟨.polynomial 48,[226, 173, 205, 13, 24, 33, 161],⟨areaIndex (0,3,7),true,(13943/125000)⟩⟩,
   .regular ⟨.polynomial 49,[215, 5, 180],⟨areaIndex (0,4,5),true,(75313/250000)⟩⟩, .regular ⟨.polynomial 19,[8, 212, 3],⟨areaIndex (0,4,9),true,(418823/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(418823/1000000)⟩, ⟨areaIndex (0,4,5),true,(75313/250000)⟩, ⟨areaIndex (0,3,7),true,(13943/125000)⟩,
   ⟨areaIndex (2,4,8),true,(154823/1000000)⟩, ⟨areaIndex (4,7,9),true,(95191/1000000)⟩, ⟨areaIndex (3,8,9),true,(48489/250000)⟩,
   ⟨areaIndex (2,5,8),true,(130629/1000000)⟩, ⟨areaIndex (0,5,8),true,(28813/250000)⟩, ⟨areaIndex (4,8,9),true,(33439/250000)⟩,
   ⟨areaIndex (0,4,7),true,(28829/125000)⟩, ⟨areaIndex (2,5,7),true,(162751/1000000)⟩, ⟨areaIndex (4,5,9),true,(159781/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[3, 6, 182],⟨areaIndex (2,4,5),true,(94613/250000)⟩⟩, .regular ⟨.polynomial 24,[189, 6, 176],⟨areaIndex (3,5,9),true,(94989/250000)⟩⟩,
   .regular ⟨.polynomial 25,[184, 10, 177],⟨areaIndex (4,5,9),true,(79939/250000)⟩⟩, .regular ⟨.polynomial 50,[4],⟨areaIndex (0,2,5),true,(75313/250000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,3,4),false,(155387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[175, 190, 218, 7, 235, 20, 216],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[175, 188, 13, 223, 32, 203, 16],⟨areaIndex (2,7,8),true,(55649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[176, 189, 14, 224, 9, 126, 20],⟨areaIndex (3,7,8),true,(39757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[177, 190, 15, 225, 8, 5],⟨areaIndex (4,8,9),true,(133899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[177, 209, 217, 3, 148, 12, 200],⟨areaIndex (4,7,8),true,(25367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 129, 207, 210, 240, 239, 238],⟨areaIndex (0,1,7),true,(110869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 130, 208, 211, 236, 235],⟨areaIndex (0,2,7),true,(31081/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(31081/250000)⟩, ⟨areaIndex (0,1,7),true,(110869/1000000)⟩, ⟨areaIndex (4,7,8),true,(25367/250000)⟩,
   ⟨areaIndex (4,8,9),true,(133899/1000000)⟩, ⟨areaIndex (3,7,8),true,(39757/250000)⟩, ⟨areaIndex (2,7,8),true,(55649/500000)⟩,
   ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(155387/250000)⟩, ⟨areaIndex (0,2,5),true,(75313/250000)⟩,
   ⟨areaIndex (4,5,9),true,(79939/250000)⟩, ⟨areaIndex (3,5,9),true,(94989/250000)⟩, ⟨areaIndex (2,4,5),true,(94613/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 131, 209, 212, 31, 11],⟨areaIndex (2,5,7),true,(40749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 132, 210, 213, 140, 205],⟨areaIndex (3,5,7),false,(621663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[173, 18, 207, 211, 10, 15, 30],⟨areaIndex (0,5,7),true,(168541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 192, 7, 203, 34, 2],⟨areaIndex (2,5,8),true,(65367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[2, 193, 8, 204, 217, 212, 210],⟨areaIndex (2,6,8),true,(4833/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[173, 192, 8, 199, 18, 33],⟨areaIndex (0,5,8),true,(5773/50000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 195],⟨areaIndex (2,3,5),true,(177787/250000)⟩⟩, .regular ⟨.polynomial 30,[241, 233, 2],⟨areaIndex (0,2,8),true,(12273/40000)⟩⟩,
   .regular ⟨.polynomial 31,[237, 2, 202],⟨areaIndex (0,4,5),true,(15073/50000)⟩⟩, .regular ⟨.polynomial 32,[6, 234, 197],⟨areaIndex (0,5,9),true,(261541/500000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 230, 222],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 36,[26, 7, 205],⟨areaIndex (2,4,5),true,(378557/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(378557/1000000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,5,9),true,(261541/500000)⟩,
   ⟨areaIndex (0,4,5),true,(15073/50000)⟩, ⟨areaIndex (0,2,8),true,(12273/40000)⟩, ⟨areaIndex (2,3,5),true,(177787/250000)⟩,
   ⟨areaIndex (0,5,8),true,(5773/50000)⟩, ⟨areaIndex (2,6,8),true,(4833/40000)⟩, ⟨areaIndex (2,5,8),true,(65367/500000)⟩,
   ⟨areaIndex (0,5,7),true,(168541/500000)⟩, ⟨areaIndex (3,5,7),false,(621663/1000000)⟩, ⟨areaIndex (2,5,7),true,(40749/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[212, 16, 201],⟨areaIndex (3,5,7),true,(86257/250000)⟩⟩, .regular ⟨.polynomial 39,[207, 15, 202],⟨areaIndex (4,5,7),true,(71867/250000)⟩⟩,
   .regular ⟨.polynomial 40,[208, 17, 201],⟨areaIndex (4,5,9),true,(319899/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 224, 227, 3, 22],⟨areaIndex (2,5,7),true,(20381/125000)⟩⟩,
   .regular ⟨.polynomial 6,[252, 2, 7, 225, 103],⟨areaIndex (0,4,7),true,(57719/250000)⟩⟩, .regular ⟨.polynomial 7,[246, 2, 29, 211, 198],⟨areaIndex (4,8,9),true,(5357/40000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 205, 8, 212, 186],⟨areaIndex (0,5,8),true,(115943/1000000)⟩⟩, .regular ⟨.polynomial 43,[12, 208, 3, 219, 17],⟨areaIndex (2,5,8),true,(65389/500000)⟩⟩,
   .regular ⟨.polynomial 11,[220, 32, 207, 252, 30, 249, 201],⟨areaIndex (3,8,9),true,(194299/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 232, 209, 134, 6, 233, 160],⟨areaIndex (4,7,9),true,(23807/250000)⟩⟩,
   .regular ⟨.polynomial 14,[258, 222, 251, 15, 14, 226, 205],⟨areaIndex (2,4,8),true,(3097/20000)⟩⟩, .regular ⟨.polynomial 48,[264, 211, 243, 13, 24, 33, 199],⟨areaIndex (0,3,7),true,(56009/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(56009/500000)⟩, ⟨areaIndex (2,4,8),true,(3097/20000)⟩, ⟨areaIndex (4,7,9),true,(23807/250000)⟩,
   ⟨areaIndex (3,8,9),true,(194299/1000000)⟩, ⟨areaIndex (2,5,8),true,(65389/500000)⟩, ⟨areaIndex (0,5,8),true,(115943/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(5357/40000)⟩, ⟨areaIndex (0,4,7),true,(57719/250000)⟩, ⟨areaIndex (2,5,7),true,(20381/125000)⟩,
   ⟨areaIndex (4,5,9),true,(319899/1000000)⟩, ⟨areaIndex (4,5,7),true,(71867/250000)⟩, ⟨areaIndex (3,5,7),true,(86257/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[253, 5, 218],⟨areaIndex (0,4,5),true,(301943/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 250, 3],⟨areaIndex (0,4,9),true,(13097/31250)⟩⟩,
   .regular ⟨.polynomial 22,[3, 6, 220],⟨areaIndex (2,4,5),true,(94657/250000)⟩⟩, .regular ⟨.polynomial 24,[227, 6, 214],⟨areaIndex (3,5,9),true,(380299/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[222, 10, 215],⟨areaIndex (4,5,9),true,(12797/40000)⟩⟩, .regular ⟨.polynomial 50,[4],⟨areaIndex (0,2,5),true,(301943/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,3,4),false,(155343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[213, 228, 256, 7, 273, 20, 254],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[213, 226, 13, 261, 32, 241, 16],⟨areaIndex (2,7,8),true,(55689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[214, 227, 14, 262, 9, 164, 20],⟨areaIndex (3,7,8),true,(159537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[215, 228, 15, 263, 8, 5],⟨areaIndex (4,8,9),true,(6699/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[215, 247, 255, 3, 186, 12, 238],⟨areaIndex (4,7,8),true,(3171/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3171/31250)⟩, ⟨areaIndex (4,8,9),true,(6699/50000)⟩, ⟨areaIndex (3,7,8),true,(159537/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(55689/500000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(155343/250000)⟩,
   ⟨areaIndex (0,2,5),true,(301943/1000000)⟩, ⟨areaIndex (4,5,9),true,(12797/40000)⟩, ⟨areaIndex (3,5,9),true,(380299/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(94657/250000)⟩, ⟨areaIndex (0,4,9),true,(13097/31250)⟩, ⟨areaIndex (0,4,5),true,(301943/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 167, 245, 248, 278, 277, 276],⟨areaIndex (0,1,7),true,(55437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 168, 246, 249, 30, 10],⟨areaIndex (2,5,7),true,(32621/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 169, 247, 250, 177, 242],⟨areaIndex (3,5,7),false,(310791/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[210, 17, 244, 248, 9, 14, 29],⟨areaIndex (0,5,7),true,(338189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 229, 6, 240, 33, 2],⟨areaIndex (2,5,8),true,(32701/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[2, 230, 7, 241, 254, 249, 247],⟨areaIndex (2,6,8),true,(30207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[210, 229, 7, 236, 17, 32],⟨areaIndex (0,5,8),true,(116011/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 232],⟨areaIndex (2,3,5),true,(177807/250000)⟩⟩,
   .regular ⟨.polynomial 30,[278, 270, 2],⟨areaIndex (0,2,8),true,(76707/250000)⟩⟩, .regular ⟨.polynomial 31,[274, 2, 239],⟨areaIndex (0,4,5),true,(302011/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 271, 234],⟨areaIndex (0,5,9),true,(524189/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 267, 259],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,5,9),true,(524189/1000000)⟩, ⟨areaIndex (0,4,5),true,(302011/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(76707/250000)⟩, ⟨areaIndex (2,3,5),true,(177807/250000)⟩, ⟨areaIndex (0,5,8),true,(116011/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(30207/250000)⟩, ⟨areaIndex (2,5,8),true,(32701/250000)⟩, ⟨areaIndex (0,5,7),true,(338189/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(310791/500000)⟩, ⟨areaIndex (2,5,7),true,(32621/200000)⟩, ⟨areaIndex (0,1,7),true,(55437/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[25, 7, 242],⟨areaIndex (2,4,5),true,(189327/500000)⟩⟩, .regular ⟨.polynomial 37,[249, 15, 238],⟨areaIndex (3,5,7),true,(345537/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[244, 14, 239],⟨areaIndex (4,5,7),true,(17967/62500)⟩⟩, .regular ⟨.polynomial 40,[245, 16, 238],⟨areaIndex (4,5,9),true,(15999/50000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 261, 264, 3, 21],⟨areaIndex (2,5,7),true,(163121/1000000)⟩⟩, .regular ⟨.polynomial 6,[289, 2, 7, 262, 140],⟨areaIndex (0,4,7),true,(115477/500000)⟩⟩,
   .regular ⟨.polynomial 7,[283, 2, 28, 248, 235],⟨areaIndex (4,8,9),true,(13399/100000)⟩⟩, .regular ⟨.polynomial 42,[9, 242, 8, 249, 223],⟨areaIndex (0,5,8),true,(7261/62500)⟩⟩,
   .regular ⟨.polynomial 43,[12, 245, 3, 256, 17],⟨areaIndex (2,5,8),true,(65409/500000)⟩⟩, .regular ⟨.polynomial 11,[257, 31, 244, 289, 29, 286, 238],⟨areaIndex (3,8,9),true,(48603/250000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 269, 246, 171, 6, 270, 197],⟨areaIndex (4,7,9),true,(23809/250000)⟩⟩, .regular ⟨.polynomial 14,[295, 259, 288, 15, 14, 263, 242],⟨areaIndex (2,4,8),true,(154859/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(154859/1000000)⟩, ⟨areaIndex (4,7,9),true,(23809/250000)⟩, ⟨areaIndex (3,8,9),true,(48603/250000)⟩,
   ⟨areaIndex (2,5,8),true,(65409/500000)⟩, ⟨areaIndex (0,5,8),true,(7261/62500)⟩, ⟨areaIndex (4,8,9),true,(13399/100000)⟩,
   ⟨areaIndex (0,4,7),true,(115477/500000)⟩, ⟨areaIndex (2,5,7),true,(163121/1000000)⟩, ⟨areaIndex (4,5,9),true,(15999/50000)⟩,
   ⟨areaIndex (4,5,7),true,(17967/62500)⟩, ⟨areaIndex (3,5,7),true,(345537/1000000)⟩, ⟨areaIndex (2,4,5),true,(189327/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 48,[301, 248, 280, 13, 23, 32, 236],⟨areaIndex (0,3,7),true,(14021/125000)⟩⟩, .regular ⟨.polynomial 49,[290, 5, 255],⟨areaIndex (0,4,5),true,(9443/31250)⟩⟩,
   .regular ⟨.polynomial 19,[8, 287, 3],⟨areaIndex (0,4,9),true,(41919/100000)⟩⟩, .regular ⟨.polynomial 22,[3, 6, 257],⟨areaIndex (2,4,5),true,(378677/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[264, 6, 251],⟨areaIndex (3,5,9),true,(95103/250000)⟩⟩, .regular ⟨.polynomial 25,[259, 10, 252],⟨areaIndex (4,5,9),true,(31999/100000)⟩⟩,
   .regular ⟨.polynomial 50,[4],⟨areaIndex (0,2,5),true,(9443/31250)⟩⟩, .regular ⟨.polynomial 51,[3],⟨areaIndex (2,3,4),false,(621323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[250, 265, 293, 7, 310, 20, 291],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[250, 263, 13, 298, 8, 200, 19],⟨areaIndex (3,7,8),true,(159729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[251, 264, 14, 299, 7, 4],⟨areaIndex (4,8,9),true,(16751/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[251, 283, 291, 2, 222, 11, 274],⟨areaIndex (4,7,8),true,(101473/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101473/1000000)⟩, ⟨areaIndex (4,8,9),true,(16751/125000)⟩, ⟨areaIndex (3,7,8),true,(159729/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(621323/1000000)⟩, ⟨areaIndex (0,2,5),true,(9443/31250)⟩,
   ⟨areaIndex (4,5,9),true,(31999/100000)⟩, ⟨areaIndex (3,5,9),true,(95103/250000)⟩, ⟨areaIndex (2,4,5),true,(378677/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(41919/100000)⟩, ⟨areaIndex (0,4,5),true,(9443/31250)⟩, ⟨areaIndex (0,3,7),true,(14021/125000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 203, 281, 284, 314, 313, 312],⟨areaIndex (0,1,7),true,(27719/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[244, 14, 278, 282, 6, 11, 26],⟨areaIndex (0,5,7),true,(67713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[242, 261, 3, 268, 12, 27],⟨areaIndex (0,5,8),true,(116199/1000000)⟩⟩, .regular ⟨.polynomial 31,[304, 0, 269],⟨areaIndex (0,4,5),true,(302199/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 301, 264],⟨areaIndex (0,5,9),true,(104913/200000)⟩⟩, .regular ⟨.polynomial 37,[277, 7, 266],⟨areaIndex (3,5,7),true,(345729/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[272, 6, 267],⟨areaIndex (4,5,7),true,(287473/1000000)⟩⟩, .regular ⟨.polynomial 40,[273, 8, 266],⟨areaIndex (4,5,9),true,(40001/125000)⟩⟩,
   .regular ⟨.polynomial 6,[316, 1, 4, 289, 167],⟨areaIndex (0,4,7),true,(11549/50000)⟩⟩, .regular ⟨.polynomial 7,[310, 1, 18, 275, 262],⟨areaIndex (4,8,9),true,(134011/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 269, 5, 276, 250],⟨areaIndex (0,5,8),true,(23251/200000)⟩⟩, .regular ⟨.polynomial 11,[283, 20, 270, 315, 18, 312, 264],⟨areaIndex (3,8,9),true,(12153/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12153/62500)⟩, ⟨areaIndex (0,5,8),true,(23251/200000)⟩, ⟨areaIndex (4,8,9),true,(134011/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(11549/50000)⟩, ⟨areaIndex (4,5,9),true,(40001/125000)⟩, ⟨areaIndex (4,5,7),true,(287473/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(345729/1000000)⟩, ⟨areaIndex (0,5,9),true,(104913/200000)⟩, ⟨areaIndex (0,4,5),true,(302199/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(116199/1000000)⟩, ⟨areaIndex (0,5,7),true,(67713/200000)⟩, ⟨areaIndex (0,1,7),true,(27719/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[5, 295, 272, 197, 4, 296, 223],⟨areaIndex (4,7,9),true,(95239/1000000)⟩⟩, .regular ⟨.polynomial 48,[326, 273, 305, 8, 12, 20, 261],⟨areaIndex (0,3,7),true,(112219/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[315, 3, 280],⟨areaIndex (0,4,5),true,(60451/200000)⟩⟩, .regular ⟨.polynomial 19,[6, 312, 2],⟨areaIndex (0,4,9),true,(419219/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[288, 4, 275],⟨areaIndex (3,5,9),true,(11889/31250)⟩⟩, .regular ⟨.polynomial 25,[283, 7, 276],⟨areaIndex (4,5,9),true,(320011/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3],⟨areaIndex (0,2,5),true,(60451/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[272, 285, 8, 320, 5, 222, 13],⟨areaIndex (3,7,8),true,(159797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[273, 286, 9, 321, 4, 2],⟨areaIndex (4,8,9),true,(134017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[264, 8, 298, 302, 2, 6, 16],⟨areaIndex (0,5,7),true,(338693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[262, 281, 1, 288, 7, 17],⟨areaIndex (0,5,8),true,(116263/1000000)⟩⟩, .regular ⟨.polynomial 31,[324, 0, 289],⟨areaIndex (0,4,5),true,(302263/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302263/1000000)⟩, ⟨areaIndex (0,5,8),true,(116263/1000000)⟩, ⟨areaIndex (0,5,7),true,(338693/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(134017/1000000)⟩, ⟨areaIndex (3,7,8),true,(159797/1000000)⟩, ⟨areaIndex (0,2,5),true,(60451/200000)⟩,
   ⟨areaIndex (4,5,9),true,(320011/1000000)⟩, ⟨areaIndex (3,5,9),true,(11889/31250)⟩, ⟨areaIndex (0,4,9),true,(419219/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(60451/200000)⟩, ⟨areaIndex (0,3,7),true,(112219/1000000)⟩, ⟨areaIndex (4,7,9),true,(95239/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 32,[2, 321, 284],⟨areaIndex (0,5,9),true,(524693/1000000)⟩⟩, .regular ⟨.polynomial 37,[297, 5, 286],⟨areaIndex (3,5,7),true,(345797/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[292, 5, 285],⟨areaIndex (4,5,9),true,(320017/1000000)⟩⟩, .regular ⟨.polynomial 6,[335, 20, 3, 308, 186],⟨areaIndex (0,4,7),true,(230989/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[329, 1, 12, 294, 281],⟨areaIndex (4,8,9),true,(67009/500000)⟩⟩, .regular ⟨.polynomial 42,[5, 288, 4, 295, 269],⟨areaIndex (0,5,8),true,(58141/500000)⟩⟩,
   .regular ⟨.polynomial 11,[302, 14, 289, 334, 13, 331, 283],⟨areaIndex (3,8,9),true,(9723/50000)⟩⟩, .regular ⟨.polynomial 47,[24, 314, 291, 216, 4, 315, 242],⟨areaIndex (4,7,9),true,(2381/25000)⟩⟩,
   .regular ⟨.polynomial 48,[345, 292, 324, 7, 31, 15, 280],⟨areaIndex (0,3,7),true,(28059/250000)⟩⟩, .regular ⟨.polynomial 49,[334, 3, 299],⟨areaIndex (0,4,5),true,(151141/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 331, 2],⟨areaIndex (0,4,9),true,(419229/1000000)⟩⟩, .regular ⟨.polynomial 24,[307, 4, 294],⟨areaIndex (3,5,9),true,(19023/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(19023/50000)⟩, ⟨areaIndex (0,4,9),true,(419229/1000000)⟩, ⟨areaIndex (0,4,5),true,(151141/500000)⟩,
   ⟨areaIndex (0,3,7),true,(28059/250000)⟩, ⟨areaIndex (4,7,9),true,(2381/25000)⟩, ⟨areaIndex (3,8,9),true,(9723/50000)⟩,
   ⟨areaIndex (0,5,8),true,(58141/500000)⟩, ⟨areaIndex (4,8,9),true,(67009/500000)⟩, ⟨areaIndex (0,4,7),true,(230989/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(320017/1000000)⟩, ⟨areaIndex (3,5,7),true,(345797/1000000)⟩, ⟨areaIndex (0,5,9),true,(524693/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 25,[302, 7, 295],⟨areaIndex (4,5,9),true,(160009/500000)⟩⟩, .regular ⟨.polynomial 50,[3],⟨areaIndex (0,2,5),true,(151141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[291, 304, 8, 339, 5, 241, 12],⟨areaIndex (3,7,8),true,(159821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[292, 305, 9, 340, 4, 2],⟨areaIndex (4,8,9),true,(6701/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[283, 8, 317, 321, 2, 6, 15],⟨areaIndex (0,5,7),true,(21171/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[281, 300, 1, 307, 7, 16],⟨areaIndex (0,5,8),true,(23257/200000)⟩⟩,
   .regular ⟨.polynomial 31,[343, 0, 308],⟨areaIndex (0,4,5),true,(60457/200000)⟩⟩, .regular ⟨.polynomial 32,[2, 340, 303],⟨areaIndex (0,5,9),true,(8199/15625)⟩⟩,
   .regular ⟨.polynomial 37,[316, 5, 305],⟨areaIndex (3,5,7),true,(345821/1000000)⟩⟩, .regular ⟨.polynomial 40,[311, 5, 304],⟨areaIndex (4,5,9),true,(16001/50000)⟩⟩,
   .regular ⟨.polynomial 6,[354, 39, 3, 327, 205],⟨areaIndex (0,4,7),true,(14437/62500)⟩⟩, .regular ⟨.polynomial 42,[4, 306, 3, 313, 287],⟨areaIndex (0,5,8),true,(116291/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(116291/1000000)⟩, ⟨areaIndex (0,4,7),true,(14437/62500)⟩, ⟨areaIndex (4,5,9),true,(16001/50000)⟩,
   ⟨areaIndex (3,5,7),true,(345821/1000000)⟩, ⟨areaIndex (0,5,9),true,(8199/15625)⟩, ⟨areaIndex (0,4,5),true,(60457/200000)⟩,
   ⟨areaIndex (0,5,8),true,(23257/200000)⟩, ⟨areaIndex (0,5,7),true,(21171/62500)⟩, ⟨areaIndex (4,8,9),true,(6701/50000)⟩,
   ⟨areaIndex (3,7,8),true,(159821/1000000)⟩, ⟨areaIndex (0,2,5),true,(151141/500000)⟩, ⟨areaIndex (4,5,9),true,(160009/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[320, 13, 307, 352, 12, 349, 301],⟨areaIndex (3,8,9),true,(6077/31250)⟩⟩, .regular ⟨.polynomial 47,[42, 332, 309, 234, 3, 333, 260],⟨areaIndex (4,7,9),true,(95241/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[363, 310, 342, 6, 49, 14, 298],⟨areaIndex (0,3,7),true,(112241/1000000)⟩⟩, .regular ⟨.polynomial 49,[352, 3, 317],⟨areaIndex (0,4,5),true,(302291/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5, 349, 2],⟨areaIndex (0,4,9),true,(419233/1000000)⟩⟩, .regular ⟨.polynomial 24,[325, 4, 312],⟨areaIndex (3,5,9),true,(23779/62500)⟩⟩,
   .regular ⟨.polynomial 50,[2],⟨areaIndex (0,2,5),true,(302291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[308, 321, 7, 356, 4, 258, 10],⟨areaIndex (3,7,8),true,(159829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[309, 322, 8, 357, 3, 10],⟨areaIndex (4,8,9),true,(134021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[300, 7, 334, 338, 2, 5, 13],⟨areaIndex (0,5,7),true,(338751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[298, 317, 1, 324, 6, 14],⟨areaIndex (0,5,8),true,(29073/250000)⟩⟩, .regular ⟨.polynomial 31,[360, 0, 325],⟨areaIndex (0,4,5),true,(75573/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(75573/250000)⟩, ⟨areaIndex (0,5,8),true,(29073/250000)⟩, ⟨areaIndex (0,5,7),true,(338751/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(134021/1000000)⟩, ⟨areaIndex (3,7,8),true,(159829/1000000)⟩, ⟨areaIndex (0,2,5),true,(302291/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(23779/62500)⟩, ⟨areaIndex (0,4,9),true,(419233/1000000)⟩, ⟨areaIndex (0,4,5),true,(302291/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(112241/1000000)⟩, ⟨areaIndex (4,7,9),true,(95241/1000000)⟩, ⟨areaIndex (3,8,9),true,(6077/31250)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 32,[2, 357, 320],⟨areaIndex (0,5,9),true,(524751/1000000)⟩⟩, .regular ⟨.polynomial 37,[333, 5, 322],⟨areaIndex (3,5,7),true,(345829/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[2, 321, 1, 328, 302],⟨areaIndex (0,5,8),true,(23259/200000)⟩⟩, .regular ⟨.polynomial 11,[335, 10, 322, 367, 9, 364, 316],⟨areaIndex (3,8,9),true,(38893/200000)⟩⟩,
   .regular ⟨.polynomial 49,[365, 1, 330],⟨areaIndex (0,4,5),true,(60459/200000)⟩⟩, .regular ⟨.polynomial 24,[337, 1, 324],⟨areaIndex (3,5,9),true,(76093/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(76093/200000)⟩, ⟨areaIndex (0,4,5),true,(60459/200000)⟩, ⟨areaIndex (3,8,9),true,(38893/200000)⟩,
   ⟨areaIndex (0,5,8),true,(23259/200000)⟩, ⟨areaIndex (3,5,7),true,(345829/1000000)⟩, ⟨areaIndex (0,5,9),true,(524751/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(60459/200000)⟩, ⟨areaIndex (0,5,8),true,(23259/200000)⟩, ⟨areaIndex (0,5,9),true,(524751/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(345829/1000000)⟩, ⟨areaIndex (3,5,9),true,(76093/200000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllpStage0
