module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllmStage0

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
   Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,6,9) true, Bracket.fact (5,6,9) true,
   Bracket.fact (0,6,8) true, Bracket.fact (0,6,7) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(264551218247/400000000000)⟩, ⟨areaIndex (3,5,9),false,(202674963/250000000)⟩, ⟨areaIndex (3,5,7),false,(760899407/1000000000)⟩,
   ⟨areaIndex (2,5,8),false,(206146770921/500000000000)⟩, ⟨areaIndex (2,4,9),false,(283698035489/500000000000)⟩, ⟨areaIndex (2,4,5),false,(344556282711/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(319100287/500000000)⟩, ⟨areaIndex (1,8,9),false,(11694621069/15625000000)⟩,
   ⟨areaIndex (1,5,9),false,(190500746431/200000000000)⟩, ⟨areaIndex (1,5,8),false,(35464909441/100000000000)⟩, ⟨areaIndex (1,4,9),false,(865822314899/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(1165687/2000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,8),false,(163020179079/250000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(28823/40000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(1025964259119/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(171182345137/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(126447583087/250000000000)⟩, ⟨areaIndex (0,1,8),false,(653332061/1953125000)⟩, ⟨areaIndex (0,1,7),false,(18433735521/40000000000)⟩,
   ⟨areaIndex (0,1,4),false,(195291825317/400000000000)⟩, ⟨areaIndex (0,1,3),false,(64920186291/100000000000)⟩, ⟨areaIndex (0,1,2),false,(36900559979/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(171661/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(191719921383/500000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(598947447487/2000000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(314446331323/500000000000)⟩, ⟨areaIndex (1,3,4),true,(867871399/2000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(8460344849/50000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(44751183421/100000000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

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
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (202674963/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (760899407/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (206146770921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (865822314899/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (163020179079/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (28823/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (126447583087/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (18433735521/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (195291825317/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (64920186291/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (36900559979/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (171661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (191719921383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (8460344849/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (44751183421/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,2) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,8,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,1,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,0,2,3,6⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨1,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨6,0,1,2,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨6,0,1,2,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 1 2 3 5 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 6 1 2 3 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 7 1 2 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 8 1 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 4 3 5 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 7 0 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 4 0 7 8 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 6 0 1 3 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 8 0 1 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 8 0 1 3 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 8 2 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 6 7 0 1 2 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,1,3,6)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,6,7)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,1,6,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,2,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,5,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,6,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (4,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((1),[(0,1,8)]), ((-1),[(1,8,9)]), ((-93/125),[])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[(0,1,2),(0,1,7)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(1,2,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms51 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-1),[(0,1,7),(1,4,7)]), ((-1156/625),[(0,1,7)]), ((1156/625),[(0,1,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 7) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,1,7) 6

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,1,9) 6

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,2,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,5,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (1,2,3) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,3,4) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,4,5) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (2,8,9) 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (4,5,7) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (4,5,9) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (6,8,9) 7

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨0,1,2,6,7⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨0,1,2,6,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨0,1,5,6,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨8,4,5,6,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 6 1 2 8 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 7 1 2 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 0 8 1 4 5 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 2 3 4 5 7 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 4 7 1 2 3 5

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 4 8 0 2 3 5

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 9 0 1 2 3

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,1,2,6)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (0,4,5,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (1,3,5,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (3,5,8,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def terms90 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation91 : Relation := .fan (0,8,9) 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .fan (1,4,5) 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (1,5,9) 7

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (2,5,9) 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .fan (3,5,7) 8

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨0,1,2,3,6⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 0 6 1 2 5 9

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 1 3 0 5 7 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 2 6 0 1 5 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 2 7 1 4 5 9

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 4 8 1 2 3 5

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 5 9 0 1 3 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .affine (0,3,5,8)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .affine (2,3,4,7)

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (2,5,7,9)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .fan (5,6,9) 7

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨1,0,6,7,9⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 5 9 1 3 6 7

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .affine (3,6,7,9)

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .fan (3,6,9) 7

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨9,3,5,6,7⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .affine (4,5,7,8)

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .affine (0,3,7,9)

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .affine (2,4,7,9)

def clause121 : Clause := [(relation121.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   clause90_holds S hs,
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[32, 84, 81],⟨areaIndex (1,2,6),false,(91503/500000)⟩⟩, .regular ⟨.polynomial 1,[32, 85, 69],⟨areaIndex (0,3,6),false,(231601/500000)⟩⟩,
   .regular ⟨.polynomial 2,[24, 80, 42],⟨areaIndex (0,5,8),false,(326983/1000000)⟩⟩, .regular ⟨.polynomial 3,[82, 78, 41],⟨areaIndex (0,4,9),true,(177603/500000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 67, 37],⟨areaIndex (1,7,8),false,(70307/125000)⟩⟩, .regular ⟨.polynomial 5,[91, 85, 90, 87, 30],⟨areaIndex (0,1,4),true,(3849/25000)⟩⟩,
   .regular ⟨.polynomial 5,[92, 86, 91, 88, 36],⟨areaIndex (0,2,5),true,(244679/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 88, 91, 89, 39],⟨areaIndex (0,4,6),true,(37897/250000)⟩⟩,
   .regular ⟨.polynomial 7,[93, 87, 91, 88, 38],⟨areaIndex (0,5,7),true,(95833/500000)⟩⟩, .regular ⟨.polynomial 8,[95, 79, 3, 82, 40],⟨areaIndex (1,2,4),true,(252653/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[96, 78, 94, 83, 9],⟨areaIndex (0,1,3),true,(70891/250000)⟩⟩, .regular ⟨.polynomial 10,[97, 74, 94, 82, 38],⟨areaIndex (1,2,7),true,(102599/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(102599/1000000)⟩, ⟨areaIndex (0,1,3),true,(70891/250000)⟩, ⟨areaIndex (1,2,4),true,(252653/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95833/500000)⟩, ⟨areaIndex (0,4,6),true,(37897/250000)⟩, ⟨areaIndex (0,2,5),true,(244679/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(3849/25000)⟩, ⟨areaIndex (1,7,8),false,(70307/125000)⟩, ⟨areaIndex (0,4,9),true,(177603/500000)⟩,
   ⟨areaIndex (0,5,8),false,(326983/1000000)⟩, ⟨areaIndex (0,3,6),false,(231601/500000)⟩, ⟨areaIndex (1,2,6),false,(91503/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 79, 95, 82, 43],⟨areaIndex (1,4,7),true,(104271/500000)⟩⟩, .regular ⟨.polynomial 12,[98, 80, 96, 82, 44],⟨areaIndex (1,5,7),true,(141797/500000)⟩⟩,
   .regular ⟨.polynomial 13,[100, 68, 96, 85, 31],⟨areaIndex (0,2,9),true,(76983/500000)⟩⟩, .regular ⟨.polynomial 14,[76, 70, 74, 71, 22],⟨areaIndex (2,5,7),true,(3779/25000)⟩⟩,
   .regular ⟨.polynomial 15,[98, 57, 96, 71, 21],⟨areaIndex (0,4,7),true,(54709/250000)⟩⟩, .regular ⟨.polynomial 16,[99, 57, 95, 73, 39],⟨areaIndex (2,4,8),true,(35843/250000)⟩⟩,
   .regular ⟨.polynomial 17,[96, 57, 14, 58, 40],⟨areaIndex (4,8,9),true,(114977/1000000)⟩⟩, .regular ⟨.polynomial 18,[104, 67, 99, 88, 31],⟨areaIndex (0,3,5),true,(157941/500000)⟩⟩,
   .regular ⟨.polynomial 19,[89, 57, 6, 64, 22],⟨areaIndex (1,5,8),true,(111527/1000000)⟩⟩, .regular ⟨.polynomial 20,[82, 56, 74, 65, 22],⟨areaIndex (2,5,8),true,(55809/500000)⟩⟩,
   .regular ⟨.polynomial 21,[106, 74, 103, 87, 21],⟨areaIndex (0,6,7),true,(94521/1000000)⟩⟩, .regular ⟨.polynomial 22,[107, 74, 104, 87, 22],⟨areaIndex (0,6,9),true,(94521/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(94521/1000000)⟩, ⟨areaIndex (0,6,7),true,(94521/1000000)⟩, ⟨areaIndex (2,5,8),true,(55809/500000)⟩,
   ⟨areaIndex (1,5,8),true,(111527/1000000)⟩, ⟨areaIndex (0,3,5),true,(157941/500000)⟩, ⟨areaIndex (4,8,9),true,(114977/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35843/250000)⟩, ⟨areaIndex (0,4,7),true,(54709/250000)⟩, ⟨areaIndex (2,5,7),true,(3779/25000)⟩,
   ⟨areaIndex (0,2,9),true,(76983/500000)⟩, ⟨areaIndex (1,5,7),true,(141797/500000)⟩, ⟨areaIndex (1,4,7),true,(104271/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[68, 110, 2, 13, 82, 109, 30],⟨areaIndex (0,1,8),true,(3069/31250)⟩⟩, .regular ⟨.polynomial 24,[98, 102, 86, 109, 94, 106, 23],⟨areaIndex (1,2,5),true,(160811/500000)⟩⟩,
   .regular ⟨.polynomial 24,[99, 103, 87, 110, 95, 107, 42],⟨areaIndex (0,3,6),true,(24001/125000)⟩⟩, .regular ⟨.polynomial 25,[17, 102, 81, 110, 98, 10, 38],⟨areaIndex (0,2,7),true,(140547/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[98, 104, 76, 3, 97, 106, 40],⟨areaIndex (0,3,8),true,(185257/1000000)⟩⟩, .regular ⟨.polynomial 27,[74, 95, 66, 99, 73, 16, 41],⟨areaIndex (3,7,8),true,(147033/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[91, 113, 10, 18, 23, 97, 56],⟨areaIndex (1,5,7),true,(18167/62500)⟩⟩, .regular ⟨.polynomial 29,[64, 113, 105, 86, 106, 13, 35],⟨areaIndex (0,7,8),true,(142579/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[101, 113, 12, 104, 117, 92, 63],⟨areaIndex (2,5,6),true,(175309/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 73, 102, 111, 118, 80, 57],⟨areaIndex (1,4,8),true,(106241/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 71, 101, 110, 117, 78, 44],⟨areaIndex (0,3,7),true,(171909/1000000)⟩⟩, .regular ⟨.polynomial 33,[97, 72, 90, 79, 94, 75, 38],⟨areaIndex (3,4,7),true,(109507/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(109507/1000000)⟩, ⟨areaIndex (0,3,7),true,(171909/1000000)⟩, ⟨areaIndex (1,4,8),true,(106241/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(175309/1000000)⟩, ⟨areaIndex (0,7,8),true,(142579/1000000)⟩, ⟨areaIndex (1,5,7),true,(18167/62500)⟩,
   ⟨areaIndex (3,7,8),true,(147033/1000000)⟩, ⟨areaIndex (0,3,8),true,(185257/1000000)⟩, ⟨areaIndex (0,2,7),true,(140547/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(24001/125000)⟩, ⟨areaIndex (1,2,5),true,(160811/500000)⟩, ⟨areaIndex (0,1,8),true,(3069/31250)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[122, 70, 107, 13, 21, 101, 63],⟨areaIndex (2,6,7),true,(96989/1000000)⟩⟩, .regular ⟨.polynomial 35,[121, 10, 105],⟨areaIndex (0,1,3),true,(47251/125000)⟩⟩,
   .regular ⟨.polynomial 36,[122, 15, 103],⟨areaIndex (0,1,7),true,(280521/1000000)⟩⟩, .regular ⟨.polynomial 37,[123, 15, 103],⟨areaIndex (0,1,9),true,(280521/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 5, 99],⟨areaIndex (0,2,3),true,(25341/62500)⟩⟩, .regular ⟨.polynomial 39,[24, 116, 79],⟨areaIndex (0,4,9),true,(101209/250000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 117, 78],⟨areaIndex (0,5,9),true,(188833/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 118, 76],⟨areaIndex (0,8,9),true,(328579/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[32, 111, 103],⟨areaIndex (1,2,3),true,(288599/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 24, 85],⟨areaIndex (1,4,5),true,(19423/62500)⟩⟩,
   .regular ⟨.polynomial 44,[105, 9, 89],⟨areaIndex (2,3,6),true,(282989/1000000)⟩⟩, .regular ⟨.polynomial 45,[29, 25, 87],⟨areaIndex (2,4,5),true,(34799/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(34799/100000)⟩, ⟨areaIndex (2,3,6),true,(282989/1000000)⟩, ⟨areaIndex (1,4,5),true,(19423/62500)⟩,
   ⟨areaIndex (1,2,3),true,(288599/1000000)⟩, ⟨areaIndex (0,8,9),true,(328579/1000000)⟩, ⟨areaIndex (0,5,9),true,(188833/500000)⟩,
   ⟨areaIndex (0,4,9),true,(101209/250000)⟩, ⟨areaIndex (0,2,3),true,(25341/62500)⟩, ⟨areaIndex (0,1,9),true,(280521/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(280521/1000000)⟩, ⟨areaIndex (0,1,3),true,(47251/125000)⟩, ⟨areaIndex (2,6,7),true,(96989/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[92, 18, 85],⟨areaIndex (3,5,7),true,(333033/1000000)⟩⟩, .regular ⟨.polynomial 47,[89, 30, 84],⟨areaIndex (4,5,9),true,(300977/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[78],⟨areaIndex (1,8,9),true,(409493/1000000)⟩⟩, .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [137, 80] ⟨areaIndex (1,2,7),true,(30663/200000)⟩,
   .support 50 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [13, 84] ⟨areaIndex (0,2,7),true,(89667/500000)⟩, .support 51 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [14, 48] ⟨areaIndex (0,1,8),true,(126287/1000000)⟩,
   .regular ⟨.polynomial 52,[134],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 53,[103],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 53,[117],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[89, 129, 138, 141, 19, 16],⟨areaIndex (0,3,6),true,(39491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,5, true⟩,[90, 130, 139, 142, 143, 3],⟨areaIndex (0,5,6),true,(46877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[91, 131, 140, 143, 20, 6],⟨areaIndex (0,6,7),true,(14487/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(14487/125000)⟩, ⟨areaIndex (0,5,6),true,(46877/500000)⟩, ⟨areaIndex (0,3,6),true,(39491/200000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(126287/1000000)⟩, ⟨areaIndex (0,2,7),true,(89667/500000)⟩, ⟨areaIndex (1,2,7),true,(30663/200000)⟩,
   ⟨areaIndex (1,8,9),true,(409493/1000000)⟩, ⟨areaIndex (4,5,9),true,(300977/1000000)⟩, ⟨areaIndex (3,5,7),true,(333033/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,0,9, true⟩,[92, 132, 141, 144, 20, 45],⟨areaIndex (0,6,9),true,(109503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,2,3, true⟩,[93, 133, 142, 145, 87, 79],⟨areaIndex (2,3,6),false,(18731/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,8, false⟩,[94, 134, 143, 146, 140, 28, 44],⟨areaIndex (4,6,8),true,(13629/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,8,9, true⟩,[95, 135, 144, 147, 19, 12, 112],⟨areaIndex (6,8,9),true,(324383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 6,5,8, false⟩,[95, 132, 6, 148, 61, 74, 108],⟨areaIndex (5,6,8),false,(286559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[94, 130, 5, 149, 50, 136, 115],⟨areaIndex (2,6,9),true,(105303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[90, 110, 142, 37, 152, 21, 40],⟨areaIndex (1,2,8),true,(57797/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,6, true⟩,[91, 111, 143, 38, 148, 20, 34],⟨areaIndex (2,6,8),true,(163/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,2,6, true⟩,[91, 110, 143, 33, 149, 21, 2],⟨areaIndex (2,6,7),true,(59067/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[91, 109, 145, 147, 31, 139, 138],⟨areaIndex (1,3,8),true,(43363/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[92, 110, 146, 148, 31, 57, 39],⟨areaIndex (1,7,8),true,(739/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[93, 111, 147, 149, 153, 23],⟨areaIndex (2,4,8),true,(72109/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(72109/500000)⟩, ⟨areaIndex (1,7,8),true,(739/3125)⟩, ⟨areaIndex (1,3,8),true,(43363/100000)⟩,
   ⟨areaIndex (2,6,7),true,(59067/500000)⟩, ⟨areaIndex (2,6,8),true,(163/1250)⟩, ⟨areaIndex (1,2,8),true,(57797/200000)⟩,
   ⟨areaIndex (2,6,9),true,(105303/1000000)⟩, ⟨areaIndex (5,6,8),false,(286559/1000000)⟩, ⟨areaIndex (6,8,9),true,(324383/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(13629/125000)⟩, ⟨areaIndex (2,3,6),false,(18731/31250)⟩, ⟨areaIndex (0,6,9),true,(109503/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[94, 112, 148, 150, 19, 127, 56],⟨areaIndex (2,7,8),true,(23839/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[95, 113, 149, 151, 38, 37, 24],⟨areaIndex (3,7,8),true,(161343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[96, 114, 150, 152, 32, 24],⟨areaIndex (4,8,9),true,(63979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[94, 108, 150, 43, 103, 102],⟨areaIndex (0,1,7),false,(83681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[95, 109, 151, 44, 70, 42, 87],⟨areaIndex (1,4,7),false,(152187/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[90, 119, 140, 144, 23, 48, 33],⟨areaIndex (0,7,8),true,(160803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[90, 118, 57, 44, 38, 99, 98],⟨areaIndex (0,8,9),false,(34747/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[87, 112, 142, 8, 149, 126, 125],⟨areaIndex (3,4,7),true,(135363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,6, false⟩,[87, 0, 135, 139, 161, 22, 72],⟨areaIndex (0,6,7),true,(58379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[88, 1, 136, 140, 55, 150, 35],⟨areaIndex (1,5,7),true,(359427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[89, 2, 137, 141, 143, 34],⟨areaIndex (2,5,7),true,(151841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[90, 3, 138, 142, 27, 131],⟨areaIndex (3,5,7),false,(157277/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(157277/250000)⟩, ⟨areaIndex (2,5,7),true,(151841/1000000)⟩, ⟨areaIndex (1,5,7),true,(359427/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(58379/500000)⟩, ⟨areaIndex (3,4,7),true,(135363/1000000)⟩, ⟨areaIndex (0,8,9),false,(34747/50000)⟩,
   ⟨areaIndex (0,7,8),true,(160803/1000000)⟩, ⟨areaIndex (1,4,7),false,(152187/250000)⟩, ⟨areaIndex (0,1,7),false,(83681/200000)⟩,
   ⟨areaIndex (4,8,9),true,(63979/500000)⟩, ⟨areaIndex (3,7,8),true,(161343/1000000)⟩, ⟨areaIndex (2,7,8),true,(23839/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[91, 4, 139, 143, 89, 27],⟨areaIndex (4,5,7),false,(266433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[23, 128, 16, 144, 13, 132, 22],⟨areaIndex (4,7,8),true,(51717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[90, 124, 136, 141, 31, 166, 43],⟨areaIndex (0,5,7),true,(73793/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,6,8, true⟩,[91, 125, 137, 142, 19, 24, 23],⟨areaIndex (6,7,8),true,(147831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 125, 14, 132, 50, 173, 49],⟨areaIndex (0,1,8),true,(162853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[5, 126, 15, 133, 31, 30, 8],⟨areaIndex (0,6,8),true,(28121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 127, 16, 134, 159, 8],⟨areaIndex (1,5,8),true,(146101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 128, 17, 135, 152, 8],⟨areaIndex (2,5,8),true,(125039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 129, 6, 132, 174, 37, 39],⟨areaIndex (0,2,8),true,(61371/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 130, 7, 133, 173, 6],⟨areaIndex (0,5,8),true,(100209/1000000)⟩⟩,
   .support 54 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (1156/625)⟩ [55, 17] ⟨areaIndex (0,1,4),true,(94097/500000)⟩, .regular ⟨.polynomial 55,[22, 132],⟨areaIndex (2,3,5),true,(143809/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(143809/200000)⟩, ⟨areaIndex (0,1,4),true,(94097/500000)⟩, ⟨areaIndex (0,5,8),true,(100209/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(61371/250000)⟩, ⟨areaIndex (2,5,8),true,(125039/1000000)⟩, ⟨areaIndex (1,5,8),true,(146101/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(28121/250000)⟩, ⟨areaIndex (0,1,8),true,(162853/1000000)⟩, ⟨areaIndex (6,7,8),true,(147831/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(73793/250000)⟩, ⟨areaIndex (4,7,8),true,(51717/500000)⟩, ⟨areaIndex (4,5,7),false,(266433/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 1,[180, 38, 164],⟨areaIndex (0,1,3),true,(76691/200000)⟩⟩, .regular ⟨.polynomial 56,[181, 16, 162],⟨areaIndex (0,1,7),true,(151379/500000)⟩⟩,
   .regular ⟨.polynomial 57,[182, 37, 162],⟨areaIndex (0,1,9),true,(295503/1000000)⟩⟩, .regular ⟨.polynomial 58,[46, 64, 158],⟨areaIndex (0,2,3),true,(444243/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[178, 6, 140],⟨areaIndex (0,4,5),true,(286209/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 176, 137],⟨areaIndex (0,5,9),true,(120293/250000)⟩⟩,
   .regular ⟨.polynomial 60,[50, 169, 161],⟨areaIndex (1,2,3),true,(67863/200000)⟩⟩, .regular ⟨.polynomial 61,[33, 12, 147],⟨areaIndex (1,3,5),true,(672731/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 167, 137],⟨areaIndex (1,8,9),true,(5281/12500)⟩⟩, .regular ⟨.polynomial 62,[164, 160, 25],⟨areaIndex (2,3,4),true,(321363/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[34, 14, 146],⟨areaIndex (2,4,5),true,(362257/1000000)⟩⟩, .regular ⟨.polynomial 64,[34, 157, 140],⟨areaIndex (2,8,9),true,(61039/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(61039/200000)⟩, ⟨areaIndex (2,4,5),true,(362257/1000000)⟩, ⟨areaIndex (2,3,4),true,(321363/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(5281/12500)⟩, ⟨areaIndex (1,3,5),true,(672731/1000000)⟩, ⟨areaIndex (1,2,3),true,(67863/200000)⟩,
   ⟨areaIndex (0,5,9),true,(120293/250000)⟩, ⟨areaIndex (0,4,5),true,(286209/1000000)⟩, ⟨areaIndex (0,2,3),true,(444243/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(295503/1000000)⟩, ⟨areaIndex (0,1,7),true,(151379/500000)⟩, ⟨areaIndex (0,1,3),true,(76691/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[148, 22, 145],⟨areaIndex (4,5,7),true,(144717/500000)⟩⟩, .regular ⟨.polynomial 66,[149, 34, 144],⟨areaIndex (4,5,9),true,(156979/500000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 144, 143],⟨areaIndex (6,8,9),true,(333831/1000000)⟩⟩, .regular ⟨.polynomial 68,[197, 9, 196, 96, 138],⟨areaIndex (0,2,5),true,(29373/100000)⟩⟩,
   .regular ⟨.polynomial 69,[196, 59, 14, 193, 144],⟨areaIndex (0,6,7),true,(121501/1000000)⟩⟩, .regular ⟨.polynomial 70,[197, 98, 14, 194, 145],⟨areaIndex (0,6,9),true,(113279/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[199, 0, 198, 12, 141],⟨areaIndex (0,5,6),true,(54651/500000)⟩⟩, .regular ⟨.polynomial 72,[201, 180, 199, 63, 39],⟨areaIndex (1,2,6),true,(96091/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 183, 18, 186, 147],⟨areaIndex (1,4,7),true,(229327/1000000)⟩⟩, .regular ⟨.polynomial 73,[203, 9, 24, 188, 132],⟨areaIndex (0,2,9),true,(20699/125000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 173, 177, 11, 125],⟨areaIndex (2,5,7),true,(157569/1000000)⟩⟩, .regular ⟨.polynomial 74,[18, 154, 17, 159, 119],⟨areaIndex (0,5,8),true,(21581/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(21581/200000)⟩, ⟨areaIndex (2,5,7),true,(157569/1000000)⟩, ⟨areaIndex (0,2,9),true,(20699/125000)⟩,
   ⟨areaIndex (1,4,7),true,(229327/1000000)⟩, ⟨areaIndex (1,2,6),true,(96091/1000000)⟩, ⟨areaIndex (0,5,6),true,(54651/500000)⟩,
   ⟨areaIndex (0,6,9),true,(113279/1000000)⟩, ⟨areaIndex (0,6,7),true,(121501/1000000)⟩, ⟨areaIndex (0,2,5),true,(29373/100000)⟩,
   ⟨areaIndex (6,8,9),true,(333831/1000000)⟩, ⟨areaIndex (4,5,9),true,(156979/500000)⟩, ⟨areaIndex (4,5,7),true,(144717/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[16, 157, 38, 164, 36],⟨areaIndex (1,5,8),true,(76291/500000)⟩⟩, .regular ⟨.polynomial 75,[25, 158, 2, 165, 37],⟨areaIndex (2,5,8),true,(32397/250000)⟩⟩,
   .regular ⟨.polynomial 76,[52, 159, 51, 166, 132],⟨areaIndex (3,7,8),true,(175723/1000000)⟩⟩, .regular ⟨.polynomial 77,[53, 158, 18, 167, 133],⟨areaIndex (3,8,9),true,(112249/500000)⟩⟩,
   .regular ⟨.polynomial 78,[164, 13, 61, 159, 59],⟨areaIndex (4,8,9),true,(71863/500000)⟩⟩, .regular ⟨.polynomial 24,[22, 10, 29, 209, 21, 206, 123],⟨areaIndex (1,2,5),true,(22469/62500)⟩⟩,
   .regular ⟨.polynomial 24,[23, 11, 30, 210, 22, 207, 142],⟨areaIndex (0,3,6),true,(6707/31250)⟩⟩, .regular ⟨.polynomial 79,[19, 211, 22, 208, 198, 37, 142],⟨areaIndex (0,6,9),true,(119823/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[61, 203, 20, 30, 199, 50, 136],⟨areaIndex (0,2,7),true,(179343/1000000)⟩⟩, .regular ⟨.polynomial 26,[199, 9, 177, 40, 25, 207, 141],⟨areaIndex (0,3,8),true,(6677/31250)⟩⟩,
   .regular ⟨.polynomial 81,[21, 41, 48, 208, 13, 10, 142],⟨areaIndex (0,7,8),true,(90339/500000)⟩⟩, .regular ⟨.polynomial 82,[22, 188, 167, 25, 21, 190, 75],⟨areaIndex (4,7,9),true,(4741/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(4741/50000)⟩, ⟨areaIndex (0,7,8),true,(90339/500000)⟩, ⟨areaIndex (0,3,8),true,(6677/31250)⟩,
   ⟨areaIndex (0,2,7),true,(179343/1000000)⟩, ⟨areaIndex (0,6,9),true,(119823/1000000)⟩, ⟨areaIndex (0,3,6),true,(6707/31250)⟩,
   ⟨areaIndex (1,2,5),true,(22469/62500)⟩, ⟨areaIndex (4,8,9),true,(71863/500000)⟩, ⟨areaIndex (3,8,9),true,(112249/500000)⟩,
   ⟨areaIndex (3,7,8),true,(175723/1000000)⟩, ⟨areaIndex (2,5,8),true,(32397/250000)⟩, ⟨areaIndex (1,5,8),true,(76291/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 83,[29, 23, 28, 187, 6, 52, 76],⟨areaIndex (1,4,7),true,(230911/1000000)⟩⟩, .regular ⟨.polynomial 31,[36, 173, 29, 211, 218, 180, 157],⟨areaIndex (1,4,8),true,(121429/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[34, 174, 38, 212, 22, 181, 158],⟨areaIndex (2,4,8),true,(38489/250000)⟩⟩, .regular ⟨.polynomial 32,[38, 172, 202, 15, 37, 179, 145],⟨areaIndex (0,3,7),true,(104121/500000)⟩⟩,
   .regular ⟨.polynomial 85,[222, 178, 33, 211, 39, 186, 162],⟨areaIndex (1,7,9),true,(6803/62500)⟩⟩, .regular ⟨.polynomial 86,[221, 218, 21],⟨areaIndex (0,1,2),true,(282091/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[222, 11, 206],⟨areaIndex (0,1,3),true,(25039/62500)⟩⟩, .regular ⟨.polynomial 36,[223, 26, 204],⟨areaIndex (0,1,7),true,(307501/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[224, 12, 204],⟨areaIndex (0,1,9),true,(305823/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 5, 200],⟨areaIndex (0,2,3),true,(96117/200000)⟩⟩,
   .regular ⟨.polynomial 87,[220, 22, 182],⟨areaIndex (0,4,5),true,(58781/200000)⟩⟩, .regular ⟨.polynomial 41,[12, 218, 176],⟨areaIndex (0,8,9),true,(183339/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(183339/500000)⟩, ⟨areaIndex (0,4,5),true,(58781/200000)⟩, ⟨areaIndex (0,2,3),true,(96117/200000)⟩,
   ⟨areaIndex (0,1,9),true,(305823/1000000)⟩, ⟨areaIndex (0,1,7),true,(307501/1000000)⟩, ⟨areaIndex (0,1,3),true,(25039/62500)⟩,
   ⟨areaIndex (0,1,2),true,(282091/1000000)⟩, ⟨areaIndex (1,7,9),true,(6803/62500)⟩, ⟨areaIndex (0,3,7),true,(104121/500000)⟩,
   ⟨areaIndex (2,4,8),true,(38489/250000)⟩, ⟨areaIndex (1,4,8),true,(121429/1000000)⟩, ⟨areaIndex (1,4,7),true,(230911/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 88,[74, 23, 188],⟨areaIndex (1,3,5),true,(169803/250000)⟩⟩, .regular ⟨.polynomial 43,[11, 24, 185],⟨areaIndex (1,4,5),true,(367011/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 24, 186],⟨areaIndex (2,4,5),true,(11767/31250)⟩⟩, .regular ⟨.polynomial 46,[191, 24, 184],⟨areaIndex (3,5,7),true,(361723/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[192, 24, 183],⟨areaIndex (3,5,9),true,(205249/500000)⟩⟩, .regular ⟨.polynomial 47,[189, 24, 184],⟨areaIndex (4,5,9),true,(164863/500000)⟩⟩,
   .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [12, 74] ⟨areaIndex (1,2,7),true,(41679/250000)⟩, .support 50 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [11, 183] ⟨areaIndex (0,2,7),true,(98291/500000)⟩,
   .regular ⟨.polynomial 52,[9],⟨areaIndex (0,2,5),true,(58781/200000)⟩⟩, .regular ⟨.polynomial 53,[57],⟨areaIndex (3,4,5),false,(56191/200000)⟩⟩,
   .regular ⟨.polynomial 90,[48],⟨areaIndex (2,4,5),false,(678637/1000000)⟩⟩, .regular ⟨.polynomial 90,[8],⟨areaIndex (2,3,4),false,(19483/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(19483/31250)⟩, ⟨areaIndex (2,4,5),false,(678637/1000000)⟩, ⟨areaIndex (3,4,5),false,(56191/200000)⟩,
   ⟨areaIndex (0,2,5),true,(58781/200000)⟩, ⟨areaIndex (0,2,7),true,(98291/500000)⟩, ⟨areaIndex (1,2,7),true,(41679/250000)⟩,
   ⟨areaIndex (4,5,9),true,(164863/500000)⟩, ⟨areaIndex (3,5,9),true,(205249/500000)⟩, ⟨areaIndex (3,5,7),true,(361723/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(11767/31250)⟩, ⟨areaIndex (1,4,5),true,(367011/1000000)⟩, ⟨areaIndex (1,3,5),true,(169803/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[188, 40, 237, 240, 17, 14],⟨areaIndex (0,3,6),true,(222089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[189, 41, 238, 241, 17, 5],⟨areaIndex (0,6,7),true,(127043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,9, false⟩,[82, 223, 0, 242, 185, 233],⟨areaIndex (0,6,9),false,(260273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[83, 224, 1, 243, 21, 8],⟨areaIndex (1,2,6),true,(99757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[84, 225, 2, 244, 42, 231, 210],⟨areaIndex (2,6,9),true,(21827/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[188, 225, 33, 245, 246, 59],⟨areaIndex (0,5,6),true,(22101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[188, 221, 26, 10, 240, 27, 209],⟨areaIndex (4,7,8),true,(10783/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[185, 203, 43, 241, 24, 233, 18],⟨areaIndex (1,3,8),true,(458137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[186, 204, 44, 242, 24, 31, 82],⟨areaIndex (1,7,8),true,(53619/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[187, 205, 45, 243, 13, 220, 46],⟨areaIndex (2,7,8),true,(30871/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[188, 206, 46, 244, 30, 86, 18],⟨areaIndex (3,7,8),true,(47403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[88, 200, 242, 36, 195, 194],⟨areaIndex (0,1,7),false,(207591/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(207591/500000)⟩, ⟨areaIndex (3,7,8),true,(47403/250000)⟩, ⟨areaIndex (2,7,8),true,(30871/250000)⟩,
   ⟨areaIndex (1,7,8),true,(53619/200000)⟩, ⟨areaIndex (1,3,8),true,(458137/1000000)⟩, ⟨areaIndex (4,7,8),true,(10783/100000)⟩,
   ⟨areaIndex (0,5,6),true,(22101/200000)⟩, ⟨areaIndex (2,6,9),true,(21827/200000)⟩, ⟨areaIndex (1,2,6),true,(99757/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(260273/1000000)⟩, ⟨areaIndex (0,6,7),true,(127043/1000000)⟩, ⟨areaIndex (0,3,6),true,(222089/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[181, 210, 31, 235, 79, 38, 24],⟨areaIndex (0,7,8),true,(197637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[181, 209, 48, 35, 28, 190, 189],⟨areaIndex (0,8,9),false,(690903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 90, 225, 229, 44, 25, 24],⟨areaIndex (1,5,7),true,(204157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[15, 91, 226, 230, 75, 24],⟨areaIndex (2,5,7),true,(163427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[16, 92, 227, 231, 116, 220],⟨areaIndex (3,5,7),false,(77817/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[17, 93, 228, 232, 18, 19],⟨areaIndex (4,5,7),false,(103617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[118, 26, 2, 233, 68, 222],⟨areaIndex (3,4,7),true,(137699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[179, 43, 225, 230, 22, 32, 73],⟨areaIndex (0,5,7),true,(324599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 213, 9, 220, 37, 261, 36],⟨areaIndex (0,1,8),true,(170999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[4, 214, 10, 221, 20, 15, 19],⟨areaIndex (0,6,8),true,(25929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 215, 11, 222, 33, 7],⟨areaIndex (1,5,8),true,(5077/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 216, 12, 223, 83, 7],⟨areaIndex (2,5,8),true,(131831/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(131831/1000000)⟩, ⟨areaIndex (1,5,8),true,(5077/31250)⟩, ⟨areaIndex (0,6,8),true,(25929/200000)⟩,
   ⟨areaIndex (0,1,8),true,(170999/1000000)⟩, ⟨areaIndex (0,5,7),true,(324599/1000000)⟩, ⟨areaIndex (3,4,7),true,(137699/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(103617/200000)⟩, ⟨areaIndex (3,5,7),false,(77817/125000)⟩, ⟨areaIndex (2,5,7),true,(163427/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(204157/500000)⟩, ⟨areaIndex (0,8,9),false,(690903/1000000)⟩, ⟨areaIndex (0,7,8),true,(197637/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 217, 17, 220, 37, 4],⟨areaIndex (0,5,8),true,(4441/40000)⟩⟩, .regular ⟨.polynomial 55,[15, 218],⟨areaIndex (2,3,5),true,(361667/500000)⟩⟩,
   .regular ⟨.polynomial 0,[266, 263, 22],⟨areaIndex (0,1,2),true,(285757/1000000)⟩⟩, .regular ⟨.polynomial 1,[267, 26, 251],⟨areaIndex (0,1,3),true,(408089/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[268, 26, 249],⟨areaIndex (0,1,7),true,(313043/1000000)⟩⟩, .regular ⟨.polynomial 58,[33, 49, 244],⟨areaIndex (0,2,3),true,(15557/31250)⟩⟩,
   .regular ⟨.polynomial 2,[264, 5, 226],⟨areaIndex (0,4,5),true,(11881/40000)⟩⟩, .regular ⟨.polynomial 59,[11, 262, 223],⟨areaIndex (0,5,9),true,(510599/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[19, 263, 221],⟨areaIndex (0,8,9),true,(383637/1000000)⟩⟩, .regular ⟨.polynomial 60,[38, 256, 248],⟨areaIndex (1,2,3),true,(88179/250000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 11, 234],⟨areaIndex (1,3,5),true,(713601/1000000)⟩⟩, .regular ⟨.polynomial 92,[57, 12, 231],⟨areaIndex (1,4,5),true,(376893/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(376893/1000000)⟩, ⟨areaIndex (1,3,5),true,(713601/1000000)⟩, ⟨areaIndex (1,2,3),true,(88179/250000)⟩,
   ⟨areaIndex (0,8,9),true,(383637/1000000)⟩, ⟨areaIndex (0,5,9),true,(510599/1000000)⟩, ⟨areaIndex (0,4,5),true,(11881/40000)⟩,
   ⟨areaIndex (0,2,3),true,(15557/31250)⟩, ⟨areaIndex (0,1,7),true,(313043/1000000)⟩, ⟨areaIndex (0,1,3),true,(408089/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(285757/1000000)⟩, ⟨areaIndex (2,3,5),true,(361667/500000)⟩, ⟨areaIndex (0,5,8),true,(4441/40000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 93,[21, 55, 228],⟨areaIndex (1,5,9),true,(305081/500000)⟩⟩, .regular ⟨.polynomial 4,[28, 56, 226],⟨areaIndex (1,8,9),true,(469943/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[253, 249, 19],⟨areaIndex (2,3,4),true,(323699/1000000)⟩⟩, .regular ⟨.polynomial 63,[60, 15, 235],⟨areaIndex (2,4,5),true,(378787/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[24, 246, 232],⟨areaIndex (2,5,9),true,(349427/1000000)⟩⟩, .regular ⟨.polynomial 64,[31, 247, 230],⟨areaIndex (2,8,9),true,(77371/250000)⟩⟩,
   .regular ⟨.polynomial 95,[242, 31, 235],⟨areaIndex (3,5,7),true,(93903/250000)⟩⟩, .regular ⟨.polynomial 65,[239, 36, 236],⟨areaIndex (4,5,7),true,(29383/100000)⟩⟩,
   .regular ⟨.polynomial 96,[16, 281, 284, 14, 232],⟨areaIndex (0,3,6),true,(57079/250000)⟩⟩, .regular ⟨.polynomial 68,[18, 13, 286, 83, 228],⟨areaIndex (0,2,5),true,(318921/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[286, 50, 17, 283, 234],⟨areaIndex (0,6,7),true,(3211/25000)⟩⟩, .regular ⟨.polynomial 97,[20, 14, 26, 85, 230],⟨areaIndex (0,2,8),true,(272727/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(272727/1000000)⟩, ⟨areaIndex (0,6,7),true,(3211/25000)⟩, ⟨areaIndex (0,2,5),true,(318921/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(57079/250000)⟩, ⟨areaIndex (4,5,7),true,(29383/100000)⟩, ⟨areaIndex (3,5,7),true,(93903/250000)⟩,
   ⟨areaIndex (2,8,9),true,(77371/250000)⟩, ⟨areaIndex (2,5,9),true,(349427/1000000)⟩, ⟨areaIndex (2,4,5),true,(378787/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(323699/1000000)⟩, ⟨areaIndex (1,8,9),true,(469943/1000000)⟩, ⟨areaIndex (1,5,9),true,(305081/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 71,[289, 76, 288, 16, 231],⟨areaIndex (0,5,6),true,(28979/250000)⟩⟩, .regular ⟨.polynomial 72,[22, 270, 289, 54, 37],⟨areaIndex (1,2,6),true,(101353/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[23, 8, 2, 277, 221],⟨areaIndex (0,2,9),true,(174519/1000000)⟩⟩, .regular ⟨.polynomial 14,[25, 262, 266, 11, 51],⟨areaIndex (2,5,7),true,(164401/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[13, 9, 267, 256, 152],⟨areaIndex (3,4,7),true,(143587/1000000)⟩⟩, .regular ⟨.polynomial 74,[22, 244, 21, 249, 209],⟨areaIndex (0,5,8),true,(28391/250000)⟩⟩,
   .regular ⟨.polynomial 19,[19, 247, 39, 254, 37],⟨areaIndex (1,5,8),true,(167601/1000000)⟩⟩, .regular ⟨.polynomial 75,[29, 248, 3, 255, 38],⟨areaIndex (2,5,8),true,(132617/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[48, 249, 47, 256, 222],⟨areaIndex (3,7,8),true,(4761/25000)⟩⟩, .regular ⟨.polynomial 77,[49, 248, 19, 257, 223],⟨areaIndex (3,8,9),true,(243371/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[80, 249, 20, 254, 224],⟨areaIndex (4,8,9),true,(38769/250000)⟩⟩, .regular ⟨.polynomial 100,[18, 299, 22, 296, 286, 10, 56],⟨areaIndex (1,2,5),true,(48037/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(48037/125000)⟩, ⟨areaIndex (4,8,9),true,(38769/250000)⟩, ⟨areaIndex (3,8,9),true,(243371/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4761/25000)⟩, ⟨areaIndex (2,5,8),true,(132617/1000000)⟩, ⟨areaIndex (1,5,8),true,(167601/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(28391/250000)⟩, ⟨areaIndex (3,4,7),true,(143587/1000000)⟩, ⟨areaIndex (2,5,7),true,(164401/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(174519/1000000)⟩, ⟨areaIndex (1,2,6),true,(101353/1000000)⟩, ⟨areaIndex (0,5,6),true,(28979/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 79,[18, 300, 22, 297, 287, 38, 231],⟨areaIndex (0,6,9),true,(32413/250000)⟩⟩, .regular ⟨.polynomial 26,[287, 7, 265, 40, 26, 295, 229],⟨areaIndex (0,3,8),true,(225699/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[42, 54, 255, 34, 8, 285, 232],⟨areaIndex (0,7,8),true,(99591/500000)⟩⟩, .regular ⟨.polynomial 82,[19, 276, 255, 24, 69, 278, 163],⟨areaIndex (4,7,9),true,(97127/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[305, 59, 27, 301, 32, 14, 247],⟨areaIndex (2,5,6),true,(117287/500000)⟩⟩, .regular ⟨.polynomial 103,[29, 271, 71, 70, 28, 276, 232],⟨areaIndex (2,5,7),true,(169511/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[32, 22, 31, 277, 6, 13, 166],⟨areaIndex (1,4,7),true,(15517/62500)⟩⟩, .regular ⟨.polynomial 31,[39, 263, 32, 301, 308, 270, 247],⟨areaIndex (1,4,8),true,(2567/20000)⟩⟩,
   .regular ⟨.polynomial 104,[34, 264, 42, 0, 8, 271, 238],⟨areaIndex (2,4,8),true,(20373/125000)⟩⟩, .regular ⟨.polynomial 105,[41, 261, 292, 37, 40, 76, 234],⟨areaIndex (0,3,7),true,(224609/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[43, 268, 36, 301, 42, 276, 252],⟨areaIndex (1,7,9),true,(22743/200000)⟩⟩, .regular ⟨.polynomial 86,[311, 308, 21],⟨areaIndex (0,1,2),true,(287353/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(287353/1000000)⟩, ⟨areaIndex (1,7,9),true,(22743/200000)⟩, ⟨areaIndex (0,3,7),true,(224609/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(20373/125000)⟩, ⟨areaIndex (1,4,8),true,(2567/20000)⟩, ⟨areaIndex (1,4,7),true,(15517/62500)⟩,
   ⟨areaIndex (2,5,7),true,(169511/1000000)⟩, ⟨areaIndex (2,5,6),true,(117287/500000)⟩, ⟨areaIndex (4,7,9),true,(97127/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(99591/500000)⟩, ⟨areaIndex (0,3,8),true,(225699/1000000)⟩, ⟨areaIndex (0,6,9),true,(32413/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[312, 27, 296],⟨areaIndex (0,1,3),true,(103579/250000)⟩⟩, .regular ⟨.polynomial 36,[313, 26, 294],⟨areaIndex (0,1,7),true,(7861/25000)⟩⟩,
   .regular ⟨.polynomial 37,[314, 13, 294],⟨areaIndex (0,1,9),true,(78913/250000)⟩⟩, .regular ⟨.polynomial 38,[79, 5, 290],⟨areaIndex (0,2,3),true,(514191/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[14, 22, 276],⟨areaIndex (0,3,5),true,(432263/1000000)⟩⟩, .regular ⟨.polynomial 87,[311, 23, 273],⟨areaIndex (0,4,5),true,(74891/250000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 309, 267],⟨areaIndex (0,8,9),true,(192591/500000)⟩⟩, .regular ⟨.polynomial 88,[71, 24, 279],⟨areaIndex (1,3,5),true,(359369/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 25, 276],⟨areaIndex (1,4,5),true,(388951/1000000)⟩⟩, .regular ⟨.polynomial 107,[296, 292, 28],⟨areaIndex (2,3,4),true,(329587/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 26, 278],⟨areaIndex (2,4,5),true,(388601/1000000)⟩⟩, .regular ⟨.polynomial 108,[17, 289, 275],⟨areaIndex (2,5,9),true,(355511/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(355511/1000000)⟩, ⟨areaIndex (2,4,5),true,(388601/1000000)⟩, ⟨areaIndex (2,3,4),true,(329587/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(388951/1000000)⟩, ⟨areaIndex (1,3,5),true,(359369/500000)⟩, ⟨areaIndex (0,8,9),true,(192591/500000)⟩,
   ⟨areaIndex (0,4,5),true,(74891/250000)⟩, ⟨areaIndex (0,3,5),true,(432263/1000000)⟩, ⟨areaIndex (0,2,3),true,(514191/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(78913/250000)⟩, ⟨areaIndex (0,1,7),true,(7861/25000)⟩, ⟨areaIndex (0,1,3),true,(103579/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 46,[284, 27, 277],⟨areaIndex (3,5,7),true,(9411/25000)⟩⟩, .regular ⟨.polynomial 89,[285, 27, 276],⟨areaIndex (3,5,9),true,(429371/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[282, 27, 277],⟨areaIndex (4,5,9),true,(85269/250000)⟩⟩, .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [15, 75] ⟨areaIndex (1,2,7),true,(170731/1000000)⟩,
   .support 50 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [14, 276] ⟨areaIndex (0,2,7),true,(100509/500000)⟩, .regular ⟨.polynomial 53,[63],⟨areaIndex (3,4,5),false,(138333/500000)⟩⟩,
   .regular ⟨.polynomial 90,[8],⟨areaIndex (2,4,5),false,(670413/1000000)⟩⟩, .regular ⟨.polynomial 90,[8],⟨areaIndex (2,3,4),false,(611399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[280, 42, 329, 332, 19, 16],⟨areaIndex (0,3,6),true,(23401/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[281, 43, 330, 333, 19, 4],⟨areaIndex (0,6,7),true,(12991/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[282, 44, 331, 334, 17, 14, 68],⟨areaIndex (3,5,6),true,(577821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[283, 45, 332, 335, 17, 14, 12],⟨areaIndex (4,5,6),true,(344531/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(344531/1000000)⟩, ⟨areaIndex (3,5,6),true,(577821/1000000)⟩, ⟨areaIndex (0,6,7),true,(12991/100000)⟩,
   ⟨areaIndex (0,3,6),true,(23401/100000)⟩, ⟨areaIndex (2,3,4),false,(611399/1000000)⟩, ⟨areaIndex (2,4,5),false,(670413/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(138333/500000)⟩, ⟨areaIndex (0,2,7),true,(100509/500000)⟩, ⟨areaIndex (1,2,7),true,(170731/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(85269/250000)⟩, ⟨areaIndex (3,5,9),true,(429371/1000000)⟩, ⟨areaIndex (3,5,7),true,(9411/25000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[284, 46, 333, 336, 327, 25, 302],⟨areaIndex (6,7,9),true,(4911/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,9, false⟩,[85, 318, 3, 337, 280, 328],⟨areaIndex (0,6,9),false,(258367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[86, 319, 4, 338, 26, 10],⟨areaIndex (1,2,6),true,(102609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[87, 320, 5, 339, 24, 28],⟨areaIndex (1,6,9),true,(96177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[88, 321, 6, 340, 49, 327, 306],⟨areaIndex (2,6,9),true,(5563/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[284, 1, 40, 341, 342, 69],⟨areaIndex (0,5,6),true,(117723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[284, 317, 32, 13, 336, 33, 305],⟨areaIndex (4,7,8),true,(22273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[281, 299, 49, 337, 30, 329, 23],⟨areaIndex (1,3,8),true,(59231/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[282, 300, 50, 338, 30, 37, 89],⟨areaIndex (1,7,8),true,(144641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[283, 301, 51, 339, 16, 316, 39],⟨areaIndex (2,7,8),true,(126453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[284, 302, 52, 340, 36, 53, 21],⟨areaIndex (3,7,8),true,(20049/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[93, 296, 338, 44, 291, 290],⟨areaIndex (0,1,7),false,(103663/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(103663/250000)⟩, ⟨areaIndex (3,7,8),true,(20049/100000)⟩, ⟨areaIndex (2,7,8),true,(126453/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(144641/500000)⟩, ⟨areaIndex (1,3,8),true,(59231/125000)⟩, ⟨areaIndex (4,7,8),true,(22273/200000)⟩,
   ⟨areaIndex (0,5,6),true,(117723/1000000)⟩, ⟨areaIndex (2,6,9),true,(5563/50000)⟩, ⟨areaIndex (1,6,9),true,(96177/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(102609/1000000)⟩, ⟨areaIndex (0,6,9),false,(258367/1000000)⟩, ⟨areaIndex (6,7,9),true,(4911/50000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[277, 306, 37, 331, 87, 46, 29],⟨areaIndex (0,7,8),true,(208131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[277, 305, 54, 41, 34, 286, 285],⟨areaIndex (0,8,9),false,(344667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[18, 57, 321, 325, 50, 30, 29],⟨areaIndex (1,5,7),true,(108969/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[19, 58, 322, 326, 211, 315],⟨areaIndex (3,5,7),false,(308463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[20, 59, 323, 327, 21, 22],⟨areaIndex (4,5,7),false,(7946/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[21, 60, 324, 328, 48, 18, 17],⟨areaIndex (5,6,7),true,(30351/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[214, 29, 48, 329, 32, 318],⟨areaIndex (3,4,7),true,(146327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[275, 51, 321, 326, 69, 37, 83],⟨areaIndex (0,5,7),true,(337467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 309, 9, 316, 43, 357, 42],⟨areaIndex (0,1,8),true,(174819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[5, 310, 10, 317, 24, 15, 23],⟨areaIndex (0,6,8),true,(13709/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 311, 11, 318, 38, 7],⟨areaIndex (1,5,8),true,(34811/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 312, 12, 319, 93, 53],⟨areaIndex (2,5,8),true,(67297/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(67297/500000)⟩, ⟨areaIndex (1,5,8),true,(34811/200000)⟩, ⟨areaIndex (0,6,8),true,(13709/100000)⟩,
   ⟨areaIndex (0,1,8),true,(174819/1000000)⟩, ⟨areaIndex (0,5,7),true,(337467/1000000)⟩, ⟨areaIndex (3,4,7),true,(146327/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(30351/100000)⟩, ⟨areaIndex (4,5,7),false,(7946/15625)⟩, ⟨areaIndex (3,5,7),false,(308463/500000)⟩,
   ⟨areaIndex (1,5,7),true,(108969/250000)⟩, ⟨areaIndex (0,8,9),false,(344667/500000)⟩, ⟨areaIndex (0,7,8),true,(208131/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 313, 17, 316, 42, 4],⟨areaIndex (0,5,8),true,(116497/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 314],⟨areaIndex (2,3,5),true,(726303/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[362, 359, 23],⟨areaIndex (0,1,2),true,(288609/1000000)⟩⟩, .regular ⟨.polynomial 1,[363, 30, 347],⟨areaIndex (0,1,3),true,(42001/100000)⟩⟩,
   .regular ⟨.polynomial 56,[364, 30, 345],⟨areaIndex (0,1,7),true,(31591/100000)⟩⟩, .regular ⟨.polynomial 57,[365, 64, 25],⟨areaIndex (0,1,9),true,(318829/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[37, 56, 341],⟨areaIndex (0,2,3),true,(518627/1000000)⟩⟩, .regular ⟨.polynomial 2,[361, 6, 323],⟨areaIndex (0,4,5),true,(302497/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 359, 320],⟨areaIndex (0,5,9),true,(523467/1000000)⟩⟩, .regular ⟨.polynomial 91,[20, 360, 318],⟨areaIndex (0,8,9),true,(394131/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[42, 353, 345],⟨areaIndex (1,2,3),true,(356731/1000000)⟩⟩, .regular ⟨.polynomial 61,[27, 12, 331],⟨areaIndex (1,3,5),true,(740903/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(740903/1000000)⟩, ⟨areaIndex (1,2,3),true,(356731/1000000)⟩, ⟨areaIndex (0,8,9),true,(394131/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(523467/1000000)⟩, ⟨areaIndex (0,4,5),true,(302497/1000000)⟩, ⟨areaIndex (0,2,3),true,(518627/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(318829/1000000)⟩, ⟨areaIndex (0,1,7),true,(31591/100000)⟩, ⟨areaIndex (0,1,3),true,(42001/100000)⟩,
   ⟨areaIndex (0,1,2),true,(288609/1000000)⟩, ⟨areaIndex (2,3,5),true,(726303/1000000)⟩, ⟨areaIndex (0,5,8),true,(116497/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 92,[64, 13, 328],⟨areaIndex (1,4,5),true,(79081/200000)⟩⟩, .regular ⟨.polynomial 93,[22, 62, 325],⟨areaIndex (1,5,9),true,(642591/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 63, 323],⟨areaIndex (1,8,9),true,(495997/1000000)⟩⟩, .regular ⟨.polynomial 62,[350, 346, 20],⟨areaIndex (2,3,4),true,(332327/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[67, 16, 332],⟨areaIndex (2,4,5),true,(195289/500000)⟩⟩, .regular ⟨.polynomial 64,[31, 343, 326],⟨areaIndex (2,8,9),true,(312453/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[338, 31, 331],⟨areaIndex (3,5,7),true,(38649/100000)⟩⟩, .regular ⟨.polynomial 65,[335, 36, 332],⟨areaIndex (4,5,7),true,(59473/200000)⟩⟩,
   .regular ⟨.polynomial 109,[26, 332, 43],⟨areaIndex (5,6,9),true,(49473/100000)⟩⟩, .regular ⟨.polynomial 96,[17, 378, 381, 14, 329],⟨areaIndex (0,3,6),true,(236563/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[19, 13, 383, 91, 325],⟨areaIndex (0,2,5),true,(10337/31250)⟩⟩, .regular ⟨.polynomial 69,[383, 54, 18, 380, 331],⟨areaIndex (0,6,7),true,(3257/25000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(3257/25000)⟩, ⟨areaIndex (0,2,5),true,(10337/31250)⟩, ⟨areaIndex (0,3,6),true,(236563/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(49473/100000)⟩, ⟨areaIndex (4,5,7),true,(59473/200000)⟩, ⟨areaIndex (3,5,7),true,(38649/100000)⟩,
   ⟨areaIndex (2,8,9),true,(312453/1000000)⟩, ⟨areaIndex (2,4,5),true,(195289/500000)⟩, ⟨areaIndex (2,3,4),true,(332327/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(495997/1000000)⟩, ⟨areaIndex (1,5,9),true,(642591/1000000)⟩, ⟨areaIndex (1,4,5),true,(79081/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 71,[385, 83, 384, 15, 327],⟨areaIndex (0,5,6),true,(120089/1000000)⟩⟩, .regular ⟨.polynomial 72,[22, 366, 385, 57, 37],⟨areaIndex (1,2,6),true,(51511/500000)⟩⟩,
   .regular ⟨.polynomial 110,[386, 75, 20, 367, 38],⟨areaIndex (1,6,9),true,(24253/250000)⟩⟩, .regular ⟨.polynomial 14,[25, 358, 362, 10, 55],⟨areaIndex (2,5,7),true,(5309/31250)⟩⟩,
   .regular ⟨.polynomial 98,[12, 9, 363, 352, 248],⟨areaIndex (3,4,7),true,(75573/500000)⟩⟩, .regular ⟨.polynomial 111,[21, 342, 33, 345, 36],⟨areaIndex (0,5,8),true,(117033/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[18, 343, 39, 350, 38],⟨areaIndex (1,5,8),true,(44349/250000)⟩⟩, .regular ⟨.polynomial 75,[29, 344, 3, 351, 39],⟨areaIndex (2,5,8),true,(67549/500000)⟩⟩,
   .regular ⟨.polynomial 77,[48, 343, 17, 352, 318],⟨areaIndex (3,8,9),true,(254323/1000000)⟩⟩, .regular ⟨.polynomial 99,[85, 344, 18, 349, 319],⟨areaIndex (4,8,9),true,(163723/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[28, 16, 24, 381, 318],⟨areaIndex (0,2,9),true,(22759/125000)⟩⟩, .regular ⟨.polynomial 100,[71, 395, 21, 392, 382, 10, 57],⟨areaIndex (1,2,5),true,(6289/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(6289/15625)⟩, ⟨areaIndex (0,2,9),true,(22759/125000)⟩, ⟨areaIndex (4,8,9),true,(163723/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(254323/1000000)⟩, ⟨areaIndex (2,5,8),true,(67549/500000)⟩, ⟨areaIndex (1,5,8),true,(44349/250000)⟩,
   ⟨areaIndex (0,5,8),true,(117033/1000000)⟩, ⟨areaIndex (3,4,7),true,(75573/500000)⟩, ⟨areaIndex (2,5,7),true,(5309/31250)⟩,
   ⟨areaIndex (1,6,9),true,(24253/250000)⟩, ⟨areaIndex (1,2,6),true,(51511/500000)⟩, ⟨areaIndex (0,5,6),true,(120089/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 79,[18, 396, 21, 393, 383, 38, 327],⟨areaIndex (0,6,9),true,(134853/1000000)⟩⟩, .regular ⟨.polynomial 26,[383, 7, 361, 40, 25, 391, 325],⟨areaIndex (0,3,8),true,(233247/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[42, 54, 351, 34, 8, 381, 328],⟨areaIndex (0,7,8),true,(6623/31250)⟩⟩, .regular ⟨.polynomial 82,[19, 372, 351, 23, 72, 374, 259],⟨areaIndex (4,7,9),true,(49769/500000)⟩⟩,
   .regular ⟨.polynomial 102,[401, 59, 26, 397, 31, 14, 343],⟨areaIndex (2,5,6),true,(245233/1000000)⟩⟩, .regular ⟨.polynomial 103,[28, 367, 74, 73, 27, 372, 328],⟨areaIndex (2,5,7),true,(143/800)⟩⟩,
   .regular ⟨.polynomial 83,[31, 22, 30, 373, 6, 13, 262],⟨areaIndex (1,4,7),true,(129999/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 359, 31, 397, 404, 366, 343],⟨areaIndex (1,4,8),true,(26499/200000)⟩⟩,
   .regular ⟨.polynomial 104,[33, 360, 42, 0, 8, 367, 334],⟨areaIndex (2,4,8),true,(33699/200000)⟩⟩, .regular ⟨.polynomial 105,[41, 357, 388, 36, 40, 79, 330],⟨areaIndex (0,3,7),true,(9381/40000)⟩⟩,
   .regular ⟨.polynomial 113,[390, 358, 387, 80, 389, 25, 331],⟨areaIndex (3,6,7),true,(99307/1000000)⟩⟩, .regular ⟨.polynomial 85,[44, 365, 36, 398, 43, 373, 349],⟨areaIndex (1,7,9),true,(28939/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(28939/250000)⟩, ⟨areaIndex (3,6,7),true,(99307/1000000)⟩, ⟨areaIndex (0,3,7),true,(9381/40000)⟩,
   ⟨areaIndex (2,4,8),true,(33699/200000)⟩, ⟨areaIndex (1,4,8),true,(26499/200000)⟩, ⟨areaIndex (1,4,7),true,(129999/500000)⟩,
   ⟨areaIndex (2,5,7),true,(143/800)⟩, ⟨areaIndex (2,5,6),true,(245233/1000000)⟩, ⟨areaIndex (4,7,9),true,(49769/500000)⟩,
   ⟨areaIndex (0,7,8),true,(6623/31250)⟩, ⟨areaIndex (0,3,8),true,(233247/1000000)⟩, ⟨areaIndex (0,6,9),true,(134853/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 86,[408, 405, 22],⟨areaIndex (0,1,2),true,(144511/500000)⟩⟩, .regular ⟨.polynomial 35,[409, 27, 393],⟨areaIndex (0,1,3),true,(422563/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[410, 26, 391],⟨areaIndex (0,1,7),true,(7907/25000)⟩⟩, .regular ⟨.polynomial 37,[411, 14, 24],⟨areaIndex (0,1,9),true,(64973/200000)⟩⟩,
   .regular ⟨.polynomial 38,[83, 6, 387],⟨areaIndex (0,2,3),true,(528543/1000000)⟩⟩, .regular ⟨.polynomial 106,[15, 23, 373],⟨areaIndex (0,3,5),true,(5541/12500)⟩⟩,
   .regular ⟨.polynomial 87,[408, 24, 370],⟨areaIndex (0,4,5),true,(303033/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 406, 364],⟨areaIndex (0,8,9),true,(24871/62500)⟩⟩,
   .regular ⟨.polynomial 88,[72, 25, 376],⟨areaIndex (1,3,5),true,(186061/250000)⟩⟩, .regular ⟨.polynomial 43,[13, 26, 373],⟨areaIndex (1,4,5),true,(402891/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[393, 389, 29],⟨areaIndex (2,3,4),true,(168573/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 27, 375],⟨areaIndex (2,4,5),true,(396593/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(396593/1000000)⟩, ⟨areaIndex (2,3,4),true,(168573/500000)⟩, ⟨areaIndex (1,4,5),true,(402891/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(186061/250000)⟩, ⟨areaIndex (0,8,9),true,(24871/62500)⟩, ⟨areaIndex (0,4,5),true,(303033/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(5541/12500)⟩, ⟨areaIndex (0,2,3),true,(528543/1000000)⟩, ⟨areaIndex (0,1,9),true,(64973/200000)⟩,
   ⟨areaIndex (0,1,7),true,(7907/25000)⟩, ⟨areaIndex (0,1,3),true,(422563/1000000)⟩, ⟨areaIndex (0,1,2),true,(144511/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 108,[18, 386, 372],⟨areaIndex (2,5,9),true,(1459/4000)⟩⟩, .regular ⟨.polynomial 89,[381, 28, 372],⟨areaIndex (3,5,9),true,(440323/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[15, 380, 85],⟨areaIndex (3,6,9),true,(290527/1000000)⟩⟩, .regular ⟨.polynomial 47,[379, 29, 374],⟨areaIndex (4,5,9),true,(349723/1000000)⟩⟩,
   .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [15, 76] ⟨areaIndex (1,2,7),true,(5371/31250)⟩, .support 50 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [14, 373] ⟨areaIndex (0,2,7),true,(101097/500000)⟩,
   .regular ⟨.polynomial 53,[64],⟨areaIndex (3,4,5),false,(273697/1000000)⟩⟩, .regular ⟨.polynomial 90,[8],⟨areaIndex (2,4,5),false,(331427/500000)⟩⟩,
   .regular ⟨.polynomial 90,[8],⟨areaIndex (2,3,4),false,(603407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[377, 43, 426, 429, 19, 16],⟨areaIndex (0,3,6),true,(119853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[378, 44, 427, 430, 19, 4],⟨areaIndex (0,6,7),true,(13067/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[379, 45, 428, 431, 17, 14, 69],⟨areaIndex (3,5,6),true,(590461/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(590461/1000000)⟩, ⟨areaIndex (0,6,7),true,(13067/100000)⟩, ⟨areaIndex (0,3,6),true,(119853/500000)⟩,
   ⟨areaIndex (2,3,4),false,(603407/1000000)⟩, ⟨areaIndex (2,4,5),false,(331427/500000)⟩, ⟨areaIndex (3,4,5),false,(273697/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101097/500000)⟩, ⟨areaIndex (1,2,7),true,(5371/31250)⟩, ⟨areaIndex (4,5,9),true,(349723/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(290527/1000000)⟩, ⟨areaIndex (3,5,9),true,(440323/1000000)⟩, ⟨areaIndex (2,5,9),true,(1459/4000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[380, 46, 429, 432, 17, 14, 12],⟨areaIndex (4,5,6),true,(351779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[381, 47, 430, 433, 424, 25, 399],⟨areaIndex (6,7,9),true,(19747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 6,5,9, false⟩,[381, 418, 4, 434, 370, 359, 12],⟨areaIndex (5,6,9),false,(742611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,9, false⟩,[87, 416, 4, 435, 378, 426],⟨areaIndex (0,6,9),false,(258051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[88, 417, 5, 436, 27, 11],⟨areaIndex (1,2,6),true,(103371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[89, 418, 6, 437, 25, 29],⟨areaIndex (1,6,9),true,(12353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[90, 419, 7, 438, 43, 425, 404],⟨areaIndex (2,6,9),true,(112977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[382, 1, 42, 439, 440, 70],⟨areaIndex (0,5,6),true,(24209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[379, 398, 431, 34, 434, 403, 46],⟨areaIndex (4,7,8),true,(114071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[379, 397, 51, 435, 31, 427, 24],⟨areaIndex (1,3,8),true,(120869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[380, 398, 52, 436, 31, 39, 91],⟨areaIndex (1,7,8),true,(151043/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[381, 399, 53, 437, 17, 414, 41],⟨areaIndex (2,7,8),true,(128341/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(128341/1000000)⟩, ⟨areaIndex (1,7,8),true,(151043/500000)⟩, ⟨areaIndex (1,3,8),true,(120869/250000)⟩,
   ⟨areaIndex (4,7,8),true,(114071/1000000)⟩, ⟨areaIndex (0,5,6),true,(24209/200000)⟩, ⟨areaIndex (2,6,9),true,(112977/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(12353/125000)⟩, ⟨areaIndex (1,2,6),true,(103371/1000000)⟩, ⟨areaIndex (0,6,9),false,(258051/1000000)⟩,
   ⟨areaIndex (5,6,9),false,(742611/1000000)⟩, ⟨areaIndex (6,7,9),true,(19747/200000)⟩, ⟨areaIndex (4,5,6),true,(351779/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[382, 400, 54, 438, 38, 55, 65],⟨areaIndex (3,7,8),true,(6529/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[95, 394, 436, 46, 389, 388],⟨areaIndex (0,1,7),false,(82889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[375, 404, 38, 429, 89, 48, 30],⟨areaIndex (0,7,8),true,(213903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[375, 403, 56, 43, 35, 384, 383],⟨areaIndex (0,8,9),false,(85983/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[19, 59, 419, 423, 52, 31, 30],⟨areaIndex (1,5,7),true,(113807/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[20, 60, 420, 424, 309, 413],⟨areaIndex (3,5,7),false,(153271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[21, 61, 421, 425, 22, 23],⟨areaIndex (4,5,7),false,(500713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[22, 62, 422, 426, 50, 19, 18],⟨areaIndex (5,6,7),true,(157431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[312, 73, 50, 427, 33, 416],⟨areaIndex (3,4,7),true,(383/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[373, 53, 419, 424, 70, 38, 84],⟨areaIndex (0,5,7),true,(344031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 407, 9, 414, 44, 455, 43],⟨areaIndex (0,1,8),true,(176861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[5, 408, 10, 415, 25, 15, 24],⟨areaIndex (0,6,8),true,(17563/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(17563/125000)⟩, ⟨areaIndex (0,1,8),true,(176861/1000000)⟩, ⟨areaIndex (0,5,7),true,(344031/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(383/2500)⟩, ⟨areaIndex (5,6,7),true,(157431/500000)⟩, ⟨areaIndex (4,5,7),false,(500713/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(153271/250000)⟩, ⟨areaIndex (1,5,7),true,(113807/250000)⟩, ⟨areaIndex (0,8,9),false,(85983/125000)⟩,
   ⟨areaIndex (0,7,8),true,(213903/1000000)⟩, ⟨areaIndex (0,1,7),false,(82889/200000)⟩, ⟨areaIndex (3,7,8),true,(6529/31250)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 409, 11, 416, 39, 7],⟨areaIndex (1,5,8),true,(3639/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 410, 16, 413, 42, 3],⟨areaIndex (0,5,8),true,(60091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[23, 24, 410, 6, 36, 35],⟨areaIndex (3,7,9),true,(94927/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 412],⟨areaIndex (2,3,5),true,(728191/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[460, 457, 23],⟨areaIndex (0,1,2),true,(289371/1000000)⟩⟩, .regular ⟨.polynomial 1,[461, 31, 445],⟨areaIndex (0,1,3),true,(212853/500000)⟩⟩,
   .regular ⟨.polynomial 56,[462, 31, 443],⟨areaIndex (0,1,7),true,(31667/100000)⟩⟩, .regular ⟨.polynomial 57,[463, 66, 25],⟨areaIndex (0,1,9),true,(326677/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[38, 58, 439],⟨areaIndex (0,2,3),true,(529719/1000000)⟩⟩, .regular ⟨.polynomial 2,[459, 7, 421],⟨areaIndex (0,4,5),true,(153091/500000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 457, 418],⟨areaIndex (0,5,9),true,(530031/1000000)⟩⟩, .regular ⟨.polynomial 91,[20, 458, 416],⟨areaIndex (0,8,9),true,(399903/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(399903/1000000)⟩, ⟨areaIndex (0,5,9),true,(530031/1000000)⟩, ⟨areaIndex (0,4,5),true,(153091/500000)⟩,
   ⟨areaIndex (0,2,3),true,(529719/1000000)⟩, ⟨areaIndex (0,1,9),true,(326677/1000000)⟩, ⟨areaIndex (0,1,7),true,(31667/100000)⟩,
   ⟨areaIndex (0,1,3),true,(212853/500000)⟩, ⟨areaIndex (0,1,2),true,(289371/1000000)⟩, ⟨areaIndex (2,3,5),true,(728191/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(94927/1000000)⟩, ⟨areaIndex (0,5,8),true,(60091/500000)⟩, ⟨areaIndex (1,5,8),true,(3639/20000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 60,[43, 451, 443],⟨areaIndex (1,2,3),true,(22367/62500)⟩⟩, .regular ⟨.polynomial 61,[27, 12, 429],⟨areaIndex (1,3,5),true,(379213/500000)⟩⟩,
   .regular ⟨.polynomial 92,[66, 13, 426],⟨areaIndex (1,4,5),true,(81489/200000)⟩⟩, .regular ⟨.polynomial 93,[22, 63, 423],⟨areaIndex (1,5,9),true,(41499/62500)⟩⟩,
   .regular ⟨.polynomial 4,[29, 64, 421],⟨areaIndex (1,8,9),true,(255421/500000)⟩⟩, .regular ⟨.polynomial 62,[448, 444, 20],⟨areaIndex (2,3,4),true,(212/625)⟩⟩,
   .regular ⟨.polynomial 64,[30, 440, 423],⟨areaIndex (2,8,9),true,(314341/1000000)⟩⟩, .regular ⟨.polynomial 95,[435, 30, 428],⟨areaIndex (3,5,7),true,(24683/62500)⟩⟩,
   .regular ⟨.polynomial 115,[69, 17, 42],⟨areaIndex (3,6,9),true,(292969/1000000)⟩⟩, .regular ⟨.polynomial 65,[433, 36, 430],⟨areaIndex (4,5,7),true,(300071/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[26, 430, 44],⟨areaIndex (5,6,9),true,(506597/1000000)⟩⟩, .regular ⟨.polynomial 96,[17, 476, 479, 14, 427],⟨areaIndex (0,3,6),true,(120397/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(120397/500000)⟩, ⟨areaIndex (5,6,9),true,(506597/1000000)⟩, ⟨areaIndex (4,5,7),true,(300071/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(292969/1000000)⟩, ⟨areaIndex (3,5,7),true,(24683/62500)⟩, ⟨areaIndex (2,8,9),true,(314341/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(212/625)⟩, ⟨areaIndex (1,8,9),true,(255421/500000)⟩, ⟨areaIndex (1,5,9),true,(41499/62500)⟩,
   ⟨areaIndex (1,4,5),true,(81489/200000)⟩, ⟨areaIndex (1,3,5),true,(379213/500000)⟩, ⟨areaIndex (1,2,3),true,(22367/62500)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 68,[19, 13, 481, 85, 423],⟨areaIndex (0,2,5),true,(336717/1000000)⟩⟩, .regular ⟨.polynomial 69,[481, 55, 18, 478, 429],⟨areaIndex (0,6,7),true,(8173/62500)⟩⟩,
   .regular ⟨.polynomial 71,[483, 85, 482, 15, 425],⟨areaIndex (0,5,6),true,(30563/250000)⟩⟩, .regular ⟨.polynomial 72,[22, 464, 483, 58, 37],⟨areaIndex (1,2,6),true,(103501/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[484, 76, 20, 465, 38],⟨areaIndex (1,6,9),true,(1241/12500)⟩⟩, .regular ⟨.polynomial 98,[11, 9, 460, 449, 345],⟨areaIndex (3,4,7),true,(157231/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[20, 439, 32, 442, 35],⟨areaIndex (0,5,8),true,(120767/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 440, 38, 447, 37],⟨areaIndex (1,5,8),true,(184101/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[28, 441, 86, 448, 38],⟨areaIndex (2,5,8),true,(5503/40000)⟩⟩, .regular ⟨.polynomial 77,[47, 440, 16, 449, 415],⟨areaIndex (3,8,9),true,(260741/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[86, 441, 17, 446, 416],⟨areaIndex (4,8,9),true,(84351/500000)⟩⟩, .regular ⟨.polynomial 112,[27, 16, 23, 478, 415],⟨areaIndex (0,2,9),true,(18689/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(18689/100000)⟩, ⟨areaIndex (4,8,9),true,(84351/500000)⟩, ⟨areaIndex (3,8,9),true,(260741/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(5503/40000)⟩, ⟨areaIndex (1,5,8),true,(184101/1000000)⟩, ⟨areaIndex (0,5,8),true,(120767/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(157231/1000000)⟩, ⟨areaIndex (1,6,9),true,(1241/12500)⟩, ⟨areaIndex (1,2,6),true,(103501/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(30563/250000)⟩, ⟨areaIndex (0,6,7),true,(8173/62500)⟩, ⟨areaIndex (0,2,5),true,(336717/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 116,[70, 58, 15, 444, 57],⟨areaIndex (3,7,9),true,(95233/1000000)⟩⟩, .regular ⟨.polynomial 100,[72, 493, 21, 490, 480, 10, 57],⟨areaIndex (1,2,5),true,(51851/125000)⟩⟩,
   .regular ⟨.polynomial 100,[73, 494, 22, 491, 481, 11, 426],⟨areaIndex (0,6,9),true,(137961/1000000)⟩⟩, .regular ⟨.polynomial 79,[20, 495, 22, 492, 482, 39, 59],⟨areaIndex (1,2,8),true,(348027/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 487, 21, 33, 483, 49, 420],⟨areaIndex (0,2,7),true,(10141/50000)⟩⟩, .regular ⟨.polynomial 26,[483, 10, 461, 42, 27, 491, 425],⟨areaIndex (0,3,8),true,(239149/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[44, 56, 451, 36, 11, 481, 428],⟨areaIndex (0,7,8),true,(54827/250000)⟩⟩, .regular ⟨.polynomial 82,[21, 472, 451, 25, 75, 474, 359],⟨areaIndex (4,7,9),true,(101407/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[501, 61, 28, 497, 33, 16, 443],⟨areaIndex (2,5,6),true,(251321/1000000)⟩⟩, .regular ⟨.polynomial 103,[30, 467, 77, 76, 29, 472, 428],⟨areaIndex (2,5,7),true,(184507/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[33, 24, 32, 473, 8, 16, 362],⟨areaIndex (1,4,7),true,(268071/1000000)⟩⟩, .regular ⟨.polynomial 31,[41, 459, 33, 497, 504, 466, 443],⟨areaIndex (1,4,8),true,(33737/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(33737/250000)⟩, ⟨areaIndex (1,4,7),true,(268071/1000000)⟩, ⟨areaIndex (2,5,7),true,(184507/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(251321/1000000)⟩, ⟨areaIndex (4,7,9),true,(101407/1000000)⟩, ⟨areaIndex (0,7,8),true,(54827/250000)⟩,
   ⟨areaIndex (0,3,8),true,(239149/1000000)⟩, ⟨areaIndex (0,2,7),true,(10141/50000)⟩, ⟨areaIndex (1,2,8),true,(348027/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(137961/1000000)⟩, ⟨areaIndex (1,2,5),true,(51851/125000)⟩, ⟨areaIndex (3,7,9),true,(95233/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 104,[35, 460, 44, 0, 10, 467, 434],⟨areaIndex (2,4,8),true,(21477/125000)⟩⟩, .regular ⟨.polynomial 105,[43, 457, 488, 38, 42, 83, 430],⟨areaIndex (0,3,7),true,(47941/200000)⟩⟩,
   .regular ⟨.polynomial 113,[490, 458, 487, 84, 489, 27, 431],⟨areaIndex (3,6,7),true,(20307/200000)⟩⟩, .regular ⟨.polynomial 85,[46, 14, 38, 498, 45, 473, 449],⟨areaIndex (1,7,9),true,(117337/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[508, 505, 24],⟨areaIndex (0,1,2),true,(289501/1000000)⟩⟩, .regular ⟨.polynomial 35,[509, 29, 493],⟨areaIndex (0,1,3),true,(213397/500000)⟩⟩,
   .regular ⟨.polynomial 36,[510, 28, 491],⟨areaIndex (0,1,7),true,(9899/31250)⟩⟩, .regular ⟨.polynomial 37,[511, 16, 26],⟨areaIndex (0,1,9),true,(330241/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 6, 487],⟨areaIndex (0,2,3),true,(21421/40000)⟩⟩, .regular ⟨.polynomial 106,[15, 26, 473],⟨areaIndex (0,3,5),true,(113229/250000)⟩⟩,
   .regular ⟨.polynomial 87,[508, 27, 470],⟨areaIndex (0,4,5),true,(306767/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 506, 464],⟨areaIndex (0,8,9),true,(101327/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(101327/250000)⟩, ⟨areaIndex (0,4,5),true,(306767/1000000)⟩, ⟨areaIndex (0,3,5),true,(113229/250000)⟩,
   ⟨areaIndex (0,2,3),true,(21421/40000)⟩, ⟨areaIndex (0,1,9),true,(330241/1000000)⟩, ⟨areaIndex (0,1,7),true,(9899/31250)⟩,
   ⟨areaIndex (0,1,3),true,(213397/500000)⟩, ⟨areaIndex (0,1,2),true,(289501/1000000)⟩, ⟨areaIndex (1,7,9),true,(117337/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(20307/200000)⟩, ⟨areaIndex (0,3,7),true,(47941/200000)⟩, ⟨areaIndex (2,4,8),true,(21477/125000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 88,[74, 28, 476],⟨areaIndex (1,3,5),true,(760577/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 29, 473],⟨areaIndex (1,4,5),true,(412049/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[493, 489, 32],⟨areaIndex (2,3,4),true,(343231/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 30, 475],⟨areaIndex (2,4,5),true,(402391/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[18, 486, 472],⟨areaIndex (2,5,9),true,(370507/1000000)⟩⟩, .regular ⟨.polynomial 89,[481, 31, 472],⟨areaIndex (3,5,9),true,(446741/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[15, 29, 88],⟨areaIndex (3,6,9),true,(295503/1000000)⟩⟩, .regular ⟨.polynomial 47,[479, 32, 474],⟨areaIndex (4,5,9),true,(177351/500000)⟩⟩,
   .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [15, 78] ⟨areaIndex (1,2,7),true,(21527/125000)⟩, .regular ⟨.polynomial 53,[65],⟨areaIndex (3,4,5),false,(271809/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[7],⟨areaIndex (2,4,5),false,(656769/1000000)⟩⟩, .regular ⟨.polynomial 90,[7],⟨areaIndex (2,3,4),false,(597609/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(597609/1000000)⟩, ⟨areaIndex (2,4,5),false,(656769/1000000)⟩, ⟨areaIndex (3,4,5),false,(271809/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(21527/125000)⟩, ⟨areaIndex (4,5,9),true,(177351/500000)⟩, ⟨areaIndex (3,6,9),true,(295503/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(446741/1000000)⟩, ⟨areaIndex (2,5,9),true,(370507/1000000)⟩, ⟨areaIndex (2,4,5),true,(402391/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(343231/1000000)⟩, ⟨areaIndex (1,4,5),true,(412049/1000000)⟩, ⟨areaIndex (1,3,5),true,(760577/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[476, 44, 525, 528, 18, 15],⟨areaIndex (0,3,6),true,(60633/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[477, 45, 526, 529, 18, 32],⟨areaIndex (0,6,7),true,(130951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[478, 46, 527, 530, 16, 13, 70],⟨areaIndex (3,5,6),true,(74979/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[479, 47, 528, 531, 16, 13, 11],⟨areaIndex (4,5,6),true,(357401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[480, 48, 529, 532, 523, 24, 498],⟨areaIndex (6,7,9),true,(99133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 6,5,9, false⟩,[480, 517, 4, 533, 469, 458, 11],⟨areaIndex (5,6,9),false,(185423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,9, false⟩,[88, 515, 4, 534, 477, 525],⟨areaIndex (0,6,9),false,(257927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[89, 516, 5, 535, 26, 10],⟨areaIndex (1,2,6),true,(103607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[90, 517, 6, 536, 24, 28],⟨areaIndex (1,6,9),true,(50217/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[91, 518, 7, 537, 45, 524, 503],⟨areaIndex (2,6,9),true,(28517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[481, 1, 43, 538, 539, 71],⟨areaIndex (0,5,6),true,(15353/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[478, 46, 530, 33, 533, 502, 48],⟨areaIndex (4,7,8),true,(116053/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(116053/1000000)⟩, ⟨areaIndex (0,5,6),true,(15353/125000)⟩, ⟨areaIndex (2,6,9),true,(28517/250000)⟩,
   ⟨areaIndex (1,6,9),true,(50217/500000)⟩, ⟨areaIndex (1,2,6),true,(103607/1000000)⟩, ⟨areaIndex (0,6,9),false,(257927/1000000)⟩,
   ⟨areaIndex (5,6,9),false,(185423/250000)⟩, ⟨areaIndex (6,7,9),true,(99133/1000000)⟩, ⟨areaIndex (4,5,6),true,(357401/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(74979/125000)⟩, ⟨areaIndex (0,6,7),true,(130951/1000000)⟩, ⟨areaIndex (0,3,6),true,(60633/250000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[478, 496, 53, 534, 30, 526, 23],⟨areaIndex (1,3,8),true,(488987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[479, 497, 54, 535, 30, 38, 92],⟨areaIndex (1,7,8),true,(310829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[480, 498, 55, 536, 45, 513, 40],⟨areaIndex (2,7,8),true,(129499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[481, 499, 56, 537, 37, 57, 67],⟨areaIndex (3,7,8),true,(8611/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[96, 493, 535, 45, 488, 487],⟨areaIndex (0,1,7),false,(1657/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[473, 501, 57, 41, 33, 482, 481],⟨areaIndex (0,8,9),false,(343503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[18, 60, 517, 521, 52, 29, 28],⟨areaIndex (1,5,7),true,(116753/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[19, 61, 518, 522, 407, 511],⟨areaIndex (3,5,7),false,(610233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[20, 62, 519, 523, 21, 22],⟨areaIndex (4,5,7),false,(98931/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[21, 63, 520, 524, 48, 18, 17],⟨areaIndex (5,6,7),true,(20129/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[410, 74, 48, 525, 31, 514],⟨areaIndex (3,4,7),true,(79493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[471, 51, 517, 522, 70, 36, 84],⟨areaIndex (0,5,7),true,(174357/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(174357/500000)⟩, ⟨areaIndex (3,4,7),true,(79493/500000)⟩, ⟨areaIndex (5,6,7),true,(20129/62500)⟩,
   ⟨areaIndex (4,5,7),false,(98931/200000)⟩, ⟨areaIndex (3,5,7),false,(610233/1000000)⟩, ⟨areaIndex (1,5,7),true,(116753/250000)⟩,
   ⟨areaIndex (0,8,9),false,(343503/500000)⟩, ⟨areaIndex (0,1,7),false,(1657/4000)⟩, ⟨areaIndex (3,7,8),true,(8611/40000)⟩,
   ⟨areaIndex (2,7,8),true,(129499/1000000)⟩, ⟨areaIndex (1,7,8),true,(310829/1000000)⟩, ⟨areaIndex (1,3,8),true,(488987/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 505, 8, 512, 42, 553, 41],⟨areaIndex (0,1,8),true,(44493/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[5, 506, 9, 513, 24, 14, 23],⟨areaIndex (0,6,8),true,(71153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 507, 10, 514, 37, 7],⟨areaIndex (1,5,8),true,(37417/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 508, 15, 511, 40, 3],⟨areaIndex (0,5,8),true,(30809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[22, 23, 508, 6, 34, 33],⟨areaIndex (3,7,9),true,(96763/1000000)⟩⟩, .regular ⟨.polynomial 55,[14, 510],⟨areaIndex (2,3,5),true,(729349/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[558, 555, 22],⟨areaIndex (0,1,2),true,(289607/1000000)⟩⟩, .regular ⟨.polynomial 1,[559, 30, 543],⟨areaIndex (0,1,3),true,(107133/250000)⟩⟩,
   .regular ⟨.polynomial 56,[560, 30, 541],⟨areaIndex (0,1,7),true,(316951/1000000)⟩⟩, .regular ⟨.polynomial 57,[561, 66, 24],⟨areaIndex (0,1,9),true,(66279/200000)⟩⟩,
   .regular ⟨.polynomial 2,[556, 6, 518],⟨areaIndex (0,4,5),true,(77309/250000)⟩⟩, .regular ⟨.polynomial 59,[11, 554, 515],⟨areaIndex (0,5,9),true,(267357/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(267357/500000)⟩, ⟨areaIndex (0,4,5),true,(77309/250000)⟩, ⟨areaIndex (0,1,9),true,(66279/200000)⟩,
   ⟨areaIndex (0,1,7),true,(316951/1000000)⟩, ⟨areaIndex (0,1,3),true,(107133/250000)⟩, ⟨areaIndex (0,1,2),true,(289607/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(729349/1000000)⟩, ⟨areaIndex (3,7,9),true,(96763/1000000)⟩, ⟨areaIndex (0,5,8),true,(30809/250000)⟩,
   ⟨areaIndex (1,5,8),true,(37417/200000)⟩, ⟨areaIndex (0,6,8),true,(71153/500000)⟩, ⟨areaIndex (0,1,8),true,(44493/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 60,[39, 547, 539],⟨areaIndex (1,2,3),true,(44777/125000)⟩⟩, .regular ⟨.polynomial 61,[24, 10, 525],⟨areaIndex (1,3,5),true,(48067/62500)⟩⟩,
   .regular ⟨.polynomial 92,[62, 11, 522],⟨areaIndex (1,4,5),true,(415033/1000000)⟩⟩, .regular ⟨.polynomial 93,[20, 59, 519],⟨areaIndex (1,5,9),true,(677349/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[26, 60, 517],⟨areaIndex (1,8,9),true,(260583/500000)⟩⟩, .regular ⟨.polynomial 62,[544, 540, 18],⟨areaIndex (2,3,4),true,(172493/500000)⟩⟩,
   .regular ⟨.polynomial 64,[27, 536, 519],⟨areaIndex (2,8,9),true,(315499/1000000)⟩⟩, .regular ⟨.polynomial 95,[531, 27, 524],⟨areaIndex (3,5,7),true,(16051/40000)⟩⟩,
   .regular ⟨.polynomial 115,[65, 15, 39],⟨areaIndex (3,6,9),true,(297431/1000000)⟩⟩, .regular ⟨.polynomial 65,[529, 33, 526],⟨areaIndex (4,5,7),true,(302053/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[24, 526, 41],⟨areaIndex (5,6,9),true,(514197/1000000)⟩⟩, .regular ⟨.polynomial 96,[15, 572, 575, 62, 523],⟨areaIndex (0,3,6),true,(24297/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(24297/100000)⟩, ⟨areaIndex (5,6,9),true,(514197/1000000)⟩, ⟨areaIndex (4,5,7),true,(302053/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(297431/1000000)⟩, ⟨areaIndex (3,5,7),true,(16051/40000)⟩, ⟨areaIndex (2,8,9),true,(315499/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(172493/500000)⟩, ⟨areaIndex (1,8,9),true,(260583/500000)⟩, ⟨areaIndex (1,5,9),true,(677349/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(415033/1000000)⟩, ⟨areaIndex (1,3,5),true,(48067/62500)⟩, ⟨areaIndex (1,2,3),true,(44777/125000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 68,[17, 12, 577, 84, 519],⟨areaIndex (0,2,5),true,(340531/1000000)⟩⟩, .regular ⟨.polynomial 69,[577, 80, 16, 574, 525],⟨areaIndex (0,6,7),true,(130997/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[579, 83, 578, 14, 521],⟨areaIndex (0,5,6),true,(24737/200000)⟩⟩, .regular ⟨.polynomial 72,[20, 560, 579, 54, 34],⟨areaIndex (1,2,6),true,(324/3125)⟩⟩,
   .regular ⟨.polynomial 110,[580, 72, 18, 561, 35],⟨areaIndex (1,6,9),true,(100741/1000000)⟩⟩, .regular ⟨.polynomial 98,[11, 9, 556, 545, 441],⟨areaIndex (3,4,7),true,(40541/250000)⟩⟩,
   .regular ⟨.polynomial 111,[19, 535, 30, 538, 33],⟨areaIndex (0,5,8),true,(123701/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 536, 36, 543, 35],⟨areaIndex (1,5,8),true,(9419/50000)⟩⟩,
   .regular ⟨.polynomial 75,[26, 537, 82, 544, 36],⟨areaIndex (2,5,8),true,(17409/125000)⟩⟩, .regular ⟨.polynomial 77,[44, 536, 16, 545, 511],⟨areaIndex (3,8,9),true,(264893/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[82, 537, 17, 542, 512],⟨areaIndex (4,8,9),true,(172053/1000000)⟩⟩, .regular ⟨.polynomial 112,[25, 16, 71, 574, 511],⟨areaIndex (0,2,9),true,(38011/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(38011/200000)⟩, ⟨areaIndex (4,8,9),true,(172053/1000000)⟩, ⟨areaIndex (3,8,9),true,(264893/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(17409/125000)⟩, ⟨areaIndex (1,5,8),true,(9419/50000)⟩, ⟨areaIndex (0,5,8),true,(123701/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(40541/250000)⟩, ⟨areaIndex (1,6,9),true,(100741/1000000)⟩, ⟨areaIndex (1,2,6),true,(324/3125)⟩,
   ⟨areaIndex (0,5,6),true,(24737/200000)⟩, ⟨areaIndex (0,6,7),true,(130997/1000000)⟩, ⟨areaIndex (0,2,5),true,(340531/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 116,[66, 55, 15, 540, 54],⟨areaIndex (3,7,9),true,(19401/200000)⟩⟩, .regular ⟨.polynomial 100,[68, 589, 21, 586, 576, 10, 54],⟨areaIndex (1,2,5),true,(422419/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[69, 590, 22, 587, 577, 11, 522],⟨areaIndex (0,6,9),true,(5617/40000)⟩⟩, .regular ⟨.polynomial 79,[20, 591, 22, 588, 578, 37, 56],⟨areaIndex (1,2,8),true,(44123/125000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 583, 21, 31, 579, 93, 516],⟨areaIndex (0,2,7),true,(51179/250000)⟩⟩, .regular ⟨.polynomial 26,[579, 10, 557, 40, 27, 587, 521],⟨areaIndex (0,3,8),true,(24321/100000)⟩⟩,
   .regular ⟨.polynomial 101,[42, 53, 547, 34, 11, 577, 524],⟨areaIndex (0,7,8),true,(56019/250000)⟩⟩, .regular ⟨.polynomial 82,[21, 568, 547, 25, 71, 570, 455],⟨areaIndex (4,7,9),true,(51357/500000)⟩⟩,
   .regular ⟨.polynomial 102,[597, 58, 28, 593, 32, 16, 539],⟨areaIndex (2,5,6),true,(255127/1000000)⟩⟩, .regular ⟨.polynomial 103,[30, 563, 73, 72, 29, 568, 524],⟨areaIndex (2,5,7),true,(187887/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[33, 24, 32, 569, 8, 16, 458],⟨areaIndex (1,4,7),true,(273677/1000000)⟩⟩, .regular ⟨.polynomial 31,[39, 555, 33, 593, 600, 562, 539],⟨areaIndex (1,4,8),true,(34093/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(34093/250000)⟩, ⟨areaIndex (1,4,7),true,(273677/1000000)⟩, ⟨areaIndex (2,5,7),true,(187887/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(255127/1000000)⟩, ⟨areaIndex (4,7,9),true,(51357/500000)⟩, ⟨areaIndex (0,7,8),true,(56019/250000)⟩,
   ⟨areaIndex (0,3,8),true,(24321/100000)⟩, ⟨areaIndex (0,2,7),true,(51179/250000)⟩, ⟨areaIndex (1,2,8),true,(44123/125000)⟩,
   ⟨areaIndex (0,6,9),true,(5617/40000)⟩, ⟨areaIndex (1,2,5),true,(422419/1000000)⟩, ⟨areaIndex (3,7,9),true,(19401/200000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 104,[35, 556, 42, 0, 10, 563, 530],⟨areaIndex (2,4,8),true,(173769/1000000)⟩⟩, .regular ⟨.polynomial 105,[41, 553, 584, 37, 40, 79, 526],⟨areaIndex (0,3,7),true,(15169/62500)⟩⟩,
   .regular ⟨.polynomial 113,[586, 554, 583, 80, 585, 27, 527],⟨areaIndex (3,6,7),true,(102903/1000000)⟩⟩, .regular ⟨.polynomial 85,[44, 14, 38, 594, 43, 569, 545],⟨areaIndex (1,7,9),true,(118307/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[604, 601, 24],⟨areaIndex (0,1,2),true,(3621/12500)⟩⟩, .regular ⟨.polynomial 35,[605, 29, 589],⟨areaIndex (0,1,3),true,(42897/100000)⟩⟩,
   .regular ⟨.polynomial 36,[606, 28, 587],⟨areaIndex (0,1,7),true,(316997/1000000)⟩⟩, .regular ⟨.polynomial 37,[607, 16, 26],⟨areaIndex (0,1,9),true,(167083/500000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 6, 583],⟨areaIndex (0,2,3),true,(27021/50000)⟩⟩, .regular ⟨.polynomial 106,[15, 26, 569],⟨areaIndex (0,3,5),true,(459911/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[604, 27, 566],⟨areaIndex (0,4,5),true,(309701/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 602, 560],⟨areaIndex (0,8,9),true,(102519/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(102519/250000)⟩, ⟨areaIndex (0,4,5),true,(309701/1000000)⟩, ⟨areaIndex (0,3,5),true,(459911/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(27021/50000)⟩, ⟨areaIndex (0,1,9),true,(167083/500000)⟩, ⟨areaIndex (0,1,7),true,(316997/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(42897/100000)⟩, ⟨areaIndex (0,1,2),true,(3621/12500)⟩, ⟨areaIndex (1,7,9),true,(118307/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(102903/1000000)⟩, ⟨areaIndex (0,3,7),true,(15169/62500)⟩, ⟨areaIndex (2,4,8),true,(173769/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 88,[71, 28, 572],⟨areaIndex (1,3,5),true,(770367/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 29, 569],⟨areaIndex (1,4,5),true,(52219/125000)⟩⟩,
   .regular ⟨.polynomial 43,[542, 14, 570],⟨areaIndex (1,5,8),false,(5523/15625)⟩⟩, .regular ⟨.polynomial 107,[590, 586, 33],⟨areaIndex (2,3,4),true,(87041/250000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 31, 572],⟨areaIndex (2,4,5),true,(406041/1000000)⟩⟩, .regular ⟨.polynomial 108,[19, 583, 569],⟨areaIndex (2,5,9),true,(373887/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[578, 32, 569],⟨areaIndex (3,5,9),true,(450893/1000000)⟩⟩, .regular ⟨.polynomial 114,[16, 30, 86],⟨areaIndex (3,6,9),true,(299041/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[576, 33, 571],⟨areaIndex (4,5,9),true,(358053/1000000)⟩⟩, .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [16, 76] ⟨areaIndex (1,2,7),true,(86189/500000)⟩,
   .regular ⟨.polynomial 53,[64],⟨areaIndex (3,4,5),false,(270651/1000000)⟩⟩, .regular ⟨.polynomial 90,[7],⟨areaIndex (2,4,5),false,(162959/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(162959/250000)⟩, ⟨areaIndex (3,4,5),false,(270651/1000000)⟩, ⟨areaIndex (1,2,7),true,(86189/500000)⟩,
   ⟨areaIndex (4,5,9),true,(358053/1000000)⟩, ⟨areaIndex (3,6,9),true,(299041/1000000)⟩, ⟨areaIndex (3,5,9),true,(450893/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(373887/1000000)⟩, ⟨areaIndex (2,4,5),true,(406041/1000000)⟩, ⟨areaIndex (2,3,4),true,(87041/250000)⟩,
   ⟨areaIndex (1,5,8),false,(5523/15625)⟩, ⟨areaIndex (1,4,5),true,(52219/125000)⟩, ⟨areaIndex (1,3,5),true,(770367/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 90,[7],⟨areaIndex (2,3,4),false,(593959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[573, 45, 622, 625, 19, 16],⟨areaIndex (0,3,6),true,(122157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[574, 46, 623, 626, 19, 33],⟨areaIndex (0,6,7),true,(65743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[575, 47, 624, 627, 17, 14, 69],⟨areaIndex (3,5,6),true,(30303/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[576, 48, 625, 628, 17, 14, 11],⟨areaIndex (4,5,6),true,(361213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[577, 49, 626, 629, 620, 25, 595],⟨areaIndex (6,7,9),true,(49689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 6,5,9, false⟩,[577, 614, 4, 630, 566, 555, 11],⟨areaIndex (5,6,9),false,(741097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,9, false⟩,[86, 612, 4, 631, 574, 622],⟨areaIndex (0,6,9),false,(25781/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[87, 613, 5, 632, 27, 10],⟨areaIndex (1,2,6),true,(25933/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[88, 614, 6, 633, 25, 29],⟨areaIndex (1,6,9),true,(101581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[89, 615, 7, 634, 46, 621, 600],⟨areaIndex (2,6,9),true,(114789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[578, 1, 44, 635, 636, 71],⟨areaIndex (0,5,6),true,(62069/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(62069/500000)⟩, ⟨areaIndex (2,6,9),true,(114789/1000000)⟩, ⟨areaIndex (1,6,9),true,(101581/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(25933/250000)⟩, ⟨areaIndex (0,6,9),false,(25781/100000)⟩, ⟨areaIndex (5,6,9),false,(741097/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(49689/500000)⟩, ⟨areaIndex (4,5,6),true,(361213/1000000)⟩, ⟨areaIndex (3,5,6),true,(30303/50000)⟩,
   ⟨areaIndex (0,6,7),true,(65743/500000)⟩, ⟨areaIndex (0,3,6),true,(122157/500000)⟩, ⟨areaIndex (2,3,4),false,(593959/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[575, 47, 627, 34, 630, 599, 49],⟨areaIndex (4,7,8),true,(939/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[575, 593, 54, 631, 31, 623, 24],⟨areaIndex (1,3,8),true,(24603/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[576, 594, 55, 632, 31, 39, 91],⟨areaIndex (1,7,8),true,(15829/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[577, 595, 56, 633, 46, 610, 41],⟨areaIndex (2,7,8),true,(26091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[578, 596, 57, 634, 38, 58, 68],⟨areaIndex (3,7,8),true,(110057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[95, 590, 632, 46, 585, 584],⟨areaIndex (0,1,7),false,(82827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[570, 598, 58, 42, 34, 579, 578],⟨areaIndex (0,8,9),false,(34319/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[18, 61, 614, 618, 53, 30, 29],⟨areaIndex (1,5,7),true,(474237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[19, 62, 615, 619, 504, 608],⟨areaIndex (3,5,7),false,(608409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[20, 63, 616, 620, 21, 22],⟨areaIndex (4,5,7),false,(49009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[21, 64, 617, 621, 49, 18, 17],⟨areaIndex (5,6,7),true,(65337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[507, 75, 49, 622, 31, 611],⟨areaIndex (3,4,7),true,(16357/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(16357/100000)⟩, ⟨areaIndex (5,6,7),true,(65337/200000)⟩, ⟨areaIndex (4,5,7),false,(49009/100000)⟩,
   ⟨areaIndex (3,5,7),false,(608409/1000000)⟩, ⟨areaIndex (1,5,7),true,(474237/1000000)⟩, ⟨areaIndex (0,8,9),false,(34319/50000)⟩,
   ⟨areaIndex (0,1,7),false,(82827/200000)⟩, ⟨areaIndex (3,7,8),true,(110057/500000)⟩, ⟨areaIndex (2,7,8),true,(26091/200000)⟩,
   ⟨areaIndex (1,7,8),true,(15829/50000)⟩, ⟨areaIndex (1,3,8),true,(24603/50000)⟩, ⟨areaIndex (4,7,8),true,(939/8000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[568, 52, 614, 619, 71, 37, 84],⟨areaIndex (0,5,7),true,(352163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 602, 8, 609, 43, 650, 42],⟨areaIndex (0,1,8),true,(35719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[5, 603, 9, 610, 24, 14, 23],⟨areaIndex (0,6,8),true,(143631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 604, 10, 611, 38, 7],⟨areaIndex (1,5,8),true,(190247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 605, 15, 608, 41, 3],⟨areaIndex (0,5,8),true,(31399/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[22, 23, 605, 6, 34, 33],⟨areaIndex (3,7,9),true,(97989/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 607],⟨areaIndex (2,3,5),true,(146061/200000)⟩⟩, .regular ⟨.polynomial 0,[655, 652, 22],⟨areaIndex (0,1,2),true,(72433/250000)⟩⟩,
   .regular ⟨.polynomial 1,[656, 30, 640],⟨areaIndex (0,1,3),true,(215157/500000)⟩⟩, .regular ⟨.polynomial 56,[657, 30, 638],⟨areaIndex (0,1,7),true,(158743/500000)⟩⟩,
   .regular ⟨.polynomial 57,[658, 67, 24],⟨areaIndex (0,1,9),true,(167503/500000)⟩⟩, .regular ⟨.polynomial 2,[653, 6, 615],⟨areaIndex (0,4,5),true,(77899/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(77899/250000)⟩, ⟨areaIndex (0,1,9),true,(167503/500000)⟩, ⟨areaIndex (0,1,7),true,(158743/500000)⟩,
   ⟨areaIndex (0,1,3),true,(215157/500000)⟩, ⟨areaIndex (0,1,2),true,(72433/250000)⟩, ⟨areaIndex (2,3,5),true,(146061/200000)⟩,
   ⟨areaIndex (3,7,9),true,(97989/1000000)⟩, ⟨areaIndex (0,5,8),true,(31399/250000)⟩, ⟨areaIndex (1,5,8),true,(190247/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(143631/1000000)⟩, ⟨areaIndex (0,1,8),true,(35719/200000)⟩, ⟨areaIndex (0,5,7),true,(352163/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 59,[11, 651, 612],⟨areaIndex (0,5,9),true,(538163/1000000)⟩⟩, .regular ⟨.polynomial 60,[39, 644, 636],⟨areaIndex (1,2,3),true,(179189/500000)⟩⟩,
   .regular ⟨.polynomial 61,[24, 10, 622],⟨areaIndex (1,3,5),true,(775307/1000000)⟩⟩, .regular ⟨.polynomial 92,[63, 11, 619],⟨areaIndex (1,4,5),true,(419619/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[20, 60, 616],⟨areaIndex (1,5,9),true,(85693/125000)⟩⟩, .regular ⟨.polynomial 4,[26, 61, 614],⟨areaIndex (1,8,9),true,(527887/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[641, 637, 18],⟨areaIndex (2,3,4),true,(34957/100000)⟩⟩, .regular ⟨.polynomial 64,[27, 633, 616],⟨areaIndex (2,8,9),true,(63291/200000)⟩⟩,
   .regular ⟨.polynomial 95,[628, 27, 621],⟨areaIndex (3,5,7),true,(203057/500000)⟩⟩, .regular ⟨.polynomial 115,[66, 15, 39],⟨areaIndex (3,6,9),true,(30027/100000)⟩⟩,
   .regular ⟨.polynomial 65,[626, 33, 623],⟨areaIndex (4,5,7),true,(2427/8000)⟩⟩, .regular ⟨.polynomial 109,[24, 623, 41],⟨areaIndex (5,6,9),true,(519063/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(519063/1000000)⟩, ⟨areaIndex (4,5,7),true,(2427/8000)⟩, ⟨areaIndex (3,6,9),true,(30027/100000)⟩,
   ⟨areaIndex (3,5,7),true,(203057/500000)⟩, ⟨areaIndex (2,8,9),true,(63291/200000)⟩, ⟨areaIndex (2,3,4),true,(34957/100000)⟩,
   ⟨areaIndex (1,8,9),true,(527887/1000000)⟩, ⟨areaIndex (1,5,9),true,(85693/125000)⟩, ⟨areaIndex (1,4,5),true,(419619/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(775307/1000000)⟩, ⟨areaIndex (1,2,3),true,(179189/500000)⟩, ⟨areaIndex (0,5,9),true,(538163/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 96,[15, 669, 672, 63, 620],⟨areaIndex (0,3,6),true,(61163/250000)⟩⟩, .regular ⟨.polynomial 68,[17, 12, 674, 85, 616],⟨areaIndex (0,2,5),true,(343221/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[674, 81, 16, 671, 622],⟨areaIndex (0,6,7),true,(131609/1000000)⟩⟩, .regular ⟨.polynomial 71,[676, 84, 675, 14, 618],⟨areaIndex (0,5,6),true,(31193/250000)⟩⟩,
   .regular ⟨.polynomial 72,[20, 657, 676, 54, 34],⟨areaIndex (1,2,6),true,(103773/1000000)⟩⟩, .regular ⟨.polynomial 110,[677, 73, 18, 658, 35],⟨areaIndex (1,6,9),true,(101797/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[11, 9, 653, 642, 538],⟨areaIndex (3,4,7),true,(166057/1000000)⟩⟩, .regular ⟨.polynomial 111,[19, 632, 30, 635, 33],⟨areaIndex (0,5,8),true,(25191/200000)⟩⟩,
   .regular ⟨.polynomial 19,[17, 633, 36, 640, 35],⟨areaIndex (1,5,8),true,(95501/500000)⟩⟩, .regular ⟨.polynomial 75,[26, 634, 83, 641, 36],⟨areaIndex (2,5,8),true,(2193/15625)⟩⟩,
   .regular ⟨.polynomial 77,[44, 633, 16, 642, 67],⟨areaIndex (3,8,9),true,(4193/15625)⟩⟩, .regular ⟨.polynomial 117,[83, 636, 44, 639, 68],⟨areaIndex (4,7,8),true,(119173/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(119173/1000000)⟩, ⟨areaIndex (3,8,9),true,(4193/15625)⟩, ⟨areaIndex (2,5,8),true,(2193/15625)⟩,
   ⟨areaIndex (1,5,8),true,(95501/500000)⟩, ⟨areaIndex (0,5,8),true,(25191/200000)⟩, ⟨areaIndex (3,4,7),true,(166057/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(101797/1000000)⟩, ⟨areaIndex (1,2,6),true,(103773/1000000)⟩, ⟨areaIndex (0,5,6),true,(31193/250000)⟩,
   ⟨areaIndex (0,6,7),true,(131609/1000000)⟩, ⟨areaIndex (0,2,5),true,(343221/1000000)⟩, ⟨areaIndex (0,3,6),true,(61163/250000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 99,[84, 635, 18, 640, 69],⟨areaIndex (4,8,9),true,(174769/1000000)⟩⟩, .regular ⟨.polynomial 112,[26, 17, 73, 672, 609],⟨areaIndex (0,2,9),true,(96299/500000)⟩⟩,
   .regular ⟨.polynomial 116,[67, 56, 16, 638, 55],⟨areaIndex (3,7,9),true,(98143/1000000)⟩⟩, .regular ⟨.polynomial 100,[69, 687, 22, 684, 674, 11, 55],⟨areaIndex (1,2,5),true,(213589/500000)⟩⟩,
   .regular ⟨.polynomial 100,[70, 688, 23, 685, 675, 12, 620],⟨areaIndex (0,6,9),true,(70971/500000)⟩⟩, .regular ⟨.polynomial 79,[21, 689, 23, 686, 676, 38, 57],⟨areaIndex (1,2,8),true,(44549/125000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 681, 22, 32, 677, 95, 614],⟨areaIndex (0,2,7),true,(103181/500000)⟩⟩, .regular ⟨.polynomial 26,[677, 11, 655, 41, 28, 685, 619],⟨areaIndex (0,3,8),true,(122991/500000)⟩⟩,
   .regular ⟨.polynomial 81,[21, 42, 48, 686, 93, 12, 620],⟨areaIndex (0,7,8),true,(227773/1000000)⟩⟩, .regular ⟨.polynomial 82,[22, 666, 645, 26, 72, 668, 553],⟨areaIndex (4,7,9),true,(103663/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[695, 59, 29, 691, 33, 17, 637],⟨areaIndex (2,5,6),true,(64393/250000)⟩⟩, .regular ⟨.polynomial 103,[31, 661, 74, 73, 30, 666, 622],⟨areaIndex (2,5,7),true,(189993/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(189993/1000000)⟩, ⟨areaIndex (2,5,6),true,(64393/250000)⟩, ⟨areaIndex (4,7,9),true,(103663/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(227773/1000000)⟩, ⟨areaIndex (0,3,8),true,(122991/500000)⟩, ⟨areaIndex (0,2,7),true,(103181/500000)⟩,
   ⟨areaIndex (1,2,8),true,(44549/125000)⟩, ⟨areaIndex (0,6,9),true,(70971/500000)⟩, ⟨areaIndex (1,2,5),true,(213589/500000)⟩,
   ⟨areaIndex (3,7,9),true,(98143/1000000)⟩, ⟨areaIndex (0,2,9),true,(96299/500000)⟩, ⟨areaIndex (4,8,9),true,(174769/1000000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 83,[34, 25, 33, 667, 8, 17, 556],⟨areaIndex (1,4,7),true,(277577/1000000)⟩⟩, .regular ⟨.polynomial 31,[40, 653, 34, 691, 698, 660, 637],⟨areaIndex (1,4,8),true,(137219/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[36, 654, 43, 0, 10, 661, 628],⟨areaIndex (2,4,8),true,(43747/250000)⟩⟩, .regular ⟨.polynomial 105,[42, 651, 682, 38, 41, 80, 624],⟨areaIndex (0,3,7),true,(4897/20000)⟩⟩,
   .regular ⟨.polynomial 113,[684, 652, 681, 81, 683, 28, 625],⟨areaIndex (3,6,7),true,(12973/125000)⟩⟩, .regular ⟨.polynomial 85,[45, 14, 39, 692, 44, 667, 643],⟨areaIndex (1,7,9),true,(59459/500000)⟩⟩,
   .regular ⟨.polynomial 86,[702, 699, 25],⟨areaIndex (0,1,2),true,(289773/1000000)⟩⟩, .regular ⟨.polynomial 35,[703, 30, 687],⟨areaIndex (0,1,3),true,(107663/250000)⟩⟩,
   .regular ⟨.polynomial 36,[704, 29, 685],⟨areaIndex (0,1,7),true,(317609/1000000)⟩⟩, .regular ⟨.polynomial 37,[705, 16, 27],⟨areaIndex (0,1,9),true,(336739/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[15, 6, 681],⟨areaIndex (0,2,3),true,(136053/250000)⟩⟩, .regular ⟨.polynomial 106,[15, 27, 667],⟨areaIndex (0,3,5),true,(464937/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(464937/1000000)⟩, ⟨areaIndex (0,2,3),true,(136053/250000)⟩, ⟨areaIndex (0,1,9),true,(336739/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(317609/1000000)⟩, ⟨areaIndex (0,1,3),true,(107663/250000)⟩, ⟨areaIndex (0,1,2),true,(289773/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(59459/500000)⟩, ⟨areaIndex (3,6,7),true,(12973/125000)⟩, ⟨areaIndex (0,3,7),true,(4897/20000)⟩,
   ⟨areaIndex (2,4,8),true,(43747/250000)⟩, ⟨areaIndex (1,4,8),true,(137219/1000000)⟩, ⟨areaIndex (1,4,7),true,(277577/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 87,[702, 28, 664],⟨areaIndex (0,4,5),true,(62391/200000)⟩⟩, .regular ⟨.polynomial 41,[16, 700, 658],⟨areaIndex (0,8,9),true,(413773/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[72, 29, 670],⟨areaIndex (1,3,5),true,(388031/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 30, 667],⟨areaIndex (1,4,5),true,(421221/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[640, 14, 668],⟨areaIndex (1,5,8),false,(2821/8000)⟩⟩, .regular ⟨.polynomial 107,[688, 684, 34],⟨areaIndex (2,3,4),true,(352057/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 32, 670],⟨areaIndex (2,4,5),true,(20417/50000)⟩⟩, .regular ⟨.polynomial 108,[19, 681, 667],⟨areaIndex (2,5,9),true,(375993/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[676, 33, 667],⟨areaIndex (3,5,9),true,(28397/62500)⟩⟩, .regular ⟨.polynomial 114,[16, 30, 87],⟨areaIndex (3,6,9),true,(60261/200000)⟩⟩,
   .regular ⟨.polynomial 118,[674, 34, 671],⟨areaIndex (4,5,7),true,(305173/1000000)⟩⟩, .regular ⟨.polynomial 47,[675, 34, 670],⟨areaIndex (4,5,9),true,(360769/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(360769/1000000)⟩, ⟨areaIndex (4,5,7),true,(305173/1000000)⟩, ⟨areaIndex (3,6,9),true,(60261/200000)⟩,
   ⟨areaIndex (3,5,9),true,(28397/62500)⟩, ⟨areaIndex (2,5,9),true,(375993/1000000)⟩, ⟨areaIndex (2,4,5),true,(20417/50000)⟩,
   ⟨areaIndex (2,3,4),true,(352057/1000000)⟩, ⟨areaIndex (1,5,8),false,(2821/8000)⟩, ⟨areaIndex (1,4,5),true,(421221/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(388031/500000)⟩, ⟨areaIndex (0,8,9),true,(413773/1000000)⟩, ⟨areaIndex (0,4,5),true,(62391/200000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [17, 78] ⟨areaIndex (1,2,7),true,(34493/200000)⟩, .regular ⟨.polynomial 53,[66],⟨areaIndex (3,4,5),false,(53939/200000)⟩⟩,
   .regular ⟨.polynomial 90,[8],⟨areaIndex (2,4,5),false,(647943/1000000)⟩⟩, .regular ⟨.polynomial 90,[8],⟨areaIndex (2,3,4),false,(29583/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[672, 47, 721, 724, 20, 17],⟨areaIndex (0,3,6),true,(245693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[673, 48, 722, 725, 20, 34],⟨areaIndex (0,6,7),true,(26411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[674, 49, 723, 726, 18, 15, 71],⟨areaIndex (3,5,6),true,(610229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[675, 50, 724, 727, 18, 15, 12],⟨areaIndex (4,5,6),true,(45473/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[676, 51, 725, 728, 719, 26, 694],⟨areaIndex (6,7,9),true,(24883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 6,5,9, false⟩,[676, 713, 4, 729, 665, 654, 12],⟨areaIndex (5,6,9),false,(740601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,9, false⟩,[88, 711, 4, 730, 673, 721],⟨areaIndex (0,6,9),false,(257741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[89, 712, 5, 731, 28, 10],⟨areaIndex (1,2,6),true,(51901/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(51901/500000)⟩, ⟨areaIndex (0,6,9),false,(257741/1000000)⟩, ⟨areaIndex (5,6,9),false,(740601/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(24883/250000)⟩, ⟨areaIndex (4,5,6),true,(45473/125000)⟩, ⟨areaIndex (3,5,6),true,(610229/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(26411/200000)⟩, ⟨areaIndex (0,3,6),true,(245693/1000000)⟩, ⟨areaIndex (2,3,4),false,(29583/50000)⟩,
   ⟨areaIndex (2,4,5),false,(647943/1000000)⟩, ⟨areaIndex (3,4,5),false,(53939/200000)⟩, ⟨areaIndex (1,2,7),true,(34493/200000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[90, 713, 6, 732, 26, 30],⟨areaIndex (1,6,9),true,(25581/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[91, 714, 7, 733, 47, 720, 699],⟨areaIndex (2,6,9),true,(57683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[677, 1, 45, 734, 735, 73],⟨areaIndex (0,5,6),true,(125051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[673, 691, 55, 729, 31, 721, 24],⟨areaIndex (1,3,8),true,(247039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[674, 692, 56, 730, 31, 39, 92],⟨areaIndex (1,7,8),true,(320487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[675, 693, 57, 731, 46, 708, 41],⟨areaIndex (2,7,8),true,(26227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[676, 694, 58, 732, 38, 59, 69],⟨areaIndex (3,7,8),true,(111931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[96, 688, 730, 46, 683, 682],⟨areaIndex (0,1,7),false,(103513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[668, 696, 59, 42, 34, 677, 676],⟨areaIndex (0,8,9),false,(68597/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[17, 62, 712, 716, 53, 30, 29],⟨areaIndex (1,5,7),true,(119667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[18, 63, 713, 717, 602, 706],⟨areaIndex (3,5,7),false,(607249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 64, 714, 718, 20, 21],⟨areaIndex (4,5,7),false,(243321/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(243321/500000)⟩, ⟨areaIndex (3,5,7),false,(607249/1000000)⟩, ⟨areaIndex (1,5,7),true,(119667/250000)⟩,
   ⟨areaIndex (0,8,9),false,(68597/100000)⟩, ⟨areaIndex (0,1,7),false,(103513/250000)⟩, ⟨areaIndex (3,7,8),true,(111931/500000)⟩,
   ⟨areaIndex (2,7,8),true,(26227/200000)⟩, ⟨areaIndex (1,7,8),true,(320487/1000000)⟩, ⟨areaIndex (1,3,8),true,(247039/500000)⟩,
   ⟨areaIndex (0,5,6),true,(125051/1000000)⟩, ⟨areaIndex (2,6,9),true,(57683/500000)⟩, ⟨areaIndex (1,6,9),true,(25581/250000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[20, 65, 715, 719, 49, 17, 16],⟨areaIndex (5,6,7),true,(329699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[605, 76, 49, 720, 31, 709],⟨areaIndex (3,4,7),true,(167171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[666, 52, 712, 717, 72, 37, 85],⟨areaIndex (0,5,7),true,(44343/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 700, 8, 707, 43, 748, 42],⟨areaIndex (0,1,8),true,(17911/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[5, 701, 9, 708, 23, 13, 22],⟨areaIndex (0,6,8),true,(144599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 702, 10, 709, 38, 7],⟨areaIndex (1,5,8),true,(192161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 703, 66, 706, 41, 3],⟨areaIndex (0,5,8),true,(127409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[21, 22, 703, 6, 34, 33],⟨areaIndex (3,7,9),true,(98897/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 705],⟨areaIndex (2,3,5),true,(146197/200000)⟩⟩, .regular ⟨.polynomial 0,[753, 750, 21],⟨areaIndex (0,1,2),true,(144901/500000)⟩⟩,
   .regular ⟨.polynomial 1,[754, 29, 738],⟨areaIndex (0,1,3),true,(431693/1000000)⟩⟩, .regular ⟨.polynomial 56,[755, 29, 736],⟨areaIndex (0,1,7),true,(63611/200000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(63611/200000)⟩, ⟨areaIndex (0,1,3),true,(431693/1000000)⟩, ⟨areaIndex (0,1,2),true,(144901/500000)⟩,
   ⟨areaIndex (2,3,5),true,(146197/200000)⟩, ⟨areaIndex (3,7,9),true,(98897/1000000)⟩, ⟨areaIndex (0,5,8),true,(127409/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(192161/1000000)⟩, ⟨areaIndex (0,6,8),true,(144599/1000000)⟩, ⟨areaIndex (0,1,8),true,(17911/100000)⟩,
   ⟨areaIndex (0,5,7),true,(44343/125000)⟩, ⟨areaIndex (3,4,7),true,(167171/1000000)⟩, ⟨areaIndex (5,6,7),true,(329699/1000000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 57,[756, 67, 23],⟨areaIndex (0,1,9),true,(168633/500000)⟩⟩, .regular ⟨.polynomial 2,[751, 6, 713],⟨areaIndex (0,4,5),true,(313409/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 749, 710],⟨areaIndex (0,5,9),true,(67593/125000)⟩⟩, .regular ⟨.polynomial 60,[38, 742, 734],⟨areaIndex (1,2,3),true,(71693/200000)⟩⟩,
   .regular ⟨.polynomial 61,[24, 10, 720],⟨areaIndex (1,3,5),true,(779239/1000000)⟩⟩, .regular ⟨.polynomial 92,[63, 11, 717],⟨areaIndex (1,4,5),true,(21119/50000)⟩⟩,
   .regular ⟨.polynomial 93,[20, 60, 714],⟨areaIndex (1,5,9),true,(345293/500000)⟩⟩, .regular ⟨.polynomial 4,[26, 61, 712],⟨areaIndex (1,8,9),true,(106481/200000)⟩⟩,
   .regular ⟨.polynomial 62,[739, 735, 18],⟨areaIndex (2,3,4),true,(353171/1000000)⟩⟩, .regular ⟨.polynomial 64,[27, 731, 714],⟨areaIndex (2,8,9),true,(63427/200000)⟩⟩,
   .regular ⟨.polynomial 95,[726, 27, 719],⟨areaIndex (3,5,7),true,(204931/500000)⟩⟩, .regular ⟨.polynomial 115,[66, 15, 38],⟨areaIndex (3,6,9),true,(302213/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(302213/1000000)⟩, ⟨areaIndex (3,5,7),true,(204931/500000)⟩, ⟨areaIndex (2,8,9),true,(63427/200000)⟩,
   ⟨areaIndex (2,3,4),true,(353171/1000000)⟩, ⟨areaIndex (1,8,9),true,(106481/200000)⟩, ⟨areaIndex (1,5,9),true,(345293/500000)⟩,
   ⟨areaIndex (1,4,5),true,(21119/50000)⟩, ⟨areaIndex (1,3,5),true,(779239/1000000)⟩, ⟨areaIndex (1,2,3),true,(71693/200000)⟩,
   ⟨areaIndex (0,5,9),true,(67593/125000)⟩, ⟨areaIndex (0,4,5),true,(313409/1000000)⟩, ⟨areaIndex (0,1,9),true,(168633/500000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 109,[23, 720, 39],⟨areaIndex (5,6,9),true,(522231/1000000)⟩⟩, .regular ⟨.polynomial 96,[14, 766, 769, 62, 717],⟨areaIndex (0,3,6),true,(61489/250000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 11, 771, 84, 713],⟨areaIndex (0,2,5),true,(172621/500000)⟩⟩, .regular ⟨.polynomial 69,[771, 80, 15, 768, 719],⟨areaIndex (0,6,7),true,(16521/125000)⟩⟩,
   .regular ⟨.polynomial 71,[773, 83, 772, 13, 715],⟨areaIndex (0,5,6),true,(5021/40000)⟩⟩, .regular ⟨.polynomial 72,[19, 754, 773, 52, 33],⟨areaIndex (1,2,6),true,(103829/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[774, 72, 17, 755, 34],⟨areaIndex (1,6,9),true,(102463/1000000)⟩⟩, .regular ⟨.polynomial 98,[10, 8, 750, 739, 635],⟨areaIndex (3,4,7),true,(169129/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[18, 729, 29, 732, 32],⟨areaIndex (0,5,8),true,(127687/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 730, 35, 737, 34],⟨areaIndex (1,5,8),true,(24081/125000)⟩⟩,
   .regular ⟨.polynomial 75,[25, 731, 82, 738, 35],⟨areaIndex (2,5,8),true,(141047/1000000)⟩⟩, .regular ⟨.polynomial 77,[43, 730, 15, 739, 66],⟨areaIndex (3,8,9),true,(846/3125)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(846/3125)⟩, ⟨areaIndex (2,5,8),true,(141047/1000000)⟩, ⟨areaIndex (1,5,8),true,(24081/125000)⟩,
   ⟨areaIndex (0,5,8),true,(127687/1000000)⟩, ⟨areaIndex (3,4,7),true,(169129/1000000)⟩, ⟨areaIndex (1,6,9),true,(102463/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(103829/1000000)⟩, ⟨areaIndex (0,5,6),true,(5021/40000)⟩, ⟨areaIndex (0,6,7),true,(16521/125000)⟩,
   ⟨areaIndex (0,2,5),true,(172621/500000)⟩, ⟨areaIndex (0,3,6),true,(61489/250000)⟩, ⟨areaIndex (5,6,9),true,(522231/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 117,[82, 733, 43, 736, 67],⟨areaIndex (4,7,8),true,(120713/1000000)⟩⟩, .regular ⟨.polynomial 99,[83, 732, 17, 737, 68],⟨areaIndex (4,8,9),true,(44151/250000)⟩⟩,
   .regular ⟨.polynomial 112,[25, 16, 72, 769, 706],⟨areaIndex (0,2,9),true,(194319/1000000)⟩⟩, .regular ⟨.polynomial 116,[66, 54, 15, 735, 53],⟨areaIndex (3,7,9),true,(99011/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[68, 784, 21, 781, 771, 11, 53],⟨areaIndex (1,2,5),true,(430143/1000000)⟩⟩, .regular ⟨.polynomial 100,[69, 785, 22, 782, 772, 12, 717],⟨areaIndex (0,6,9),true,(142889/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[20, 786, 22, 783, 773, 37, 55],⟨areaIndex (1,2,8),true,(44839/125000)⟩⟩, .regular ⟨.polynomial 80,[0, 778, 21, 31, 774, 94, 711],⟨areaIndex (0,2,7),true,(5191/25000)⟩⟩,
   .regular ⟨.polynomial 26,[774, 11, 752, 40, 27, 782, 716],⟨areaIndex (0,3,8),true,(247981/1000000)⟩⟩, .regular ⟨.polynomial 81,[70, 41, 47, 783, 92, 12, 717],⟨areaIndex (0,7,8),true,(28871/125000)⟩⟩,
   .regular ⟨.polynomial 82,[71, 763, 742, 25, 70, 765, 650],⟨areaIndex (4,7,9),true,(20899/200000)⟩⟩, .regular ⟨.polynomial 102,[792, 57, 28, 788, 32, 17, 734],⟨areaIndex (2,5,6),true,(51839/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(51839/200000)⟩, ⟨areaIndex (4,7,9),true,(20899/200000)⟩, ⟨areaIndex (0,7,8),true,(28871/125000)⟩,
   ⟨areaIndex (0,3,8),true,(247981/1000000)⟩, ⟨areaIndex (0,2,7),true,(5191/25000)⟩, ⟨areaIndex (1,2,8),true,(44839/125000)⟩,
   ⟨areaIndex (0,6,9),true,(142889/1000000)⟩, ⟨areaIndex (1,2,5),true,(430143/1000000)⟩, ⟨areaIndex (3,7,9),true,(99011/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(194319/1000000)⟩, ⟨areaIndex (4,8,9),true,(44151/250000)⟩, ⟨areaIndex (4,7,8),true,(120713/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 103,[30, 758, 72, 71, 29, 763, 719],⟨areaIndex (2,5,7),true,(11963/62500)⟩⟩, .regular ⟨.polynomial 83,[33, 74, 32, 764, 8, 17, 653],⟨areaIndex (1,4,7),true,(280719/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 750, 33, 788, 795, 757, 734],⟨areaIndex (1,4,8),true,(6889/50000)⟩⟩, .regular ⟨.polynomial 104,[35, 751, 42, 0, 10, 758, 725],⟨areaIndex (2,4,8),true,(175783/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[41, 748, 779, 37, 40, 79, 721],⟨areaIndex (0,3,7),true,(246661/1000000)⟩⟩, .regular ⟨.polynomial 113,[781, 749, 778, 80, 780, 28, 722],⟨areaIndex (3,6,7),true,(104431/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[44, 14, 38, 789, 43, 764, 740],⟨areaIndex (1,7,9),true,(119379/1000000)⟩⟩, .regular ⟨.polynomial 86,[799, 796, 25],⟨areaIndex (0,1,2),true,(289829/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[800, 30, 784],⟨areaIndex (0,1,3),true,(107989/250000)⟩⟩, .regular ⟨.polynomial 36,[801, 29, 782],⟨areaIndex (0,1,7),true,(39771/125000)⟩⟩,
   .regular ⟨.polynomial 37,[802, 16, 27],⟨areaIndex (0,1,9),true,(21147/62500)⟩⟩, .regular ⟨.polynomial 38,[15, 6, 778],⟨areaIndex (0,2,3),true,(547301/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(547301/1000000)⟩, ⟨areaIndex (0,1,9),true,(21147/62500)⟩, ⟨areaIndex (0,1,7),true,(39771/125000)⟩,
   ⟨areaIndex (0,1,3),true,(107989/250000)⟩, ⟨areaIndex (0,1,2),true,(289829/1000000)⟩, ⟨areaIndex (1,7,9),true,(119379/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(104431/1000000)⟩, ⟨areaIndex (0,3,7),true,(246661/1000000)⟩, ⟨areaIndex (2,4,8),true,(175783/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(6889/50000)⟩, ⟨areaIndex (1,4,7),true,(280719/1000000)⟩, ⟨areaIndex (2,5,7),true,(11963/62500)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 106,[15, 27, 764],⟨areaIndex (0,3,5),true,(117167/250000)⟩⟩, .regular ⟨.polynomial 87,[799, 28, 761],⟨areaIndex (0,4,5),true,(313687/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 797, 755],⟨areaIndex (0,8,9),true,(52121/125000)⟩⟩, .regular ⟨.polynomial 88,[71, 29, 767],⟨areaIndex (1,3,5),true,(389863/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 30, 764],⟨areaIndex (1,4,5),true,(105857/250000)⟩⟩, .regular ⟨.polynomial 43,[737, 14, 765],⟨areaIndex (1,5,8),false,(5501/15625)⟩⟩,
   .regular ⟨.polynomial 107,[785, 781, 34],⟨areaIndex (2,3,4),true,(355129/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 32, 767],⟨areaIndex (2,4,5),true,(40983/100000)⟩⟩,
   .regular ⟨.polynomial 108,[19, 778, 764],⟨areaIndex (2,5,9),true,(5897/15625)⟩⟩, .regular ⟨.polynomial 89,[773, 33, 764],⟨areaIndex (3,5,9),true,(5709/12500)⟩⟩,
   .regular ⟨.polynomial 114,[16, 30, 85],⟨areaIndex (3,6,9),true,(151487/500000)⟩⟩, .regular ⟨.polynomial 118,[771, 34, 768],⟨areaIndex (4,5,7),true,(306713/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(306713/1000000)⟩, ⟨areaIndex (3,6,9),true,(151487/500000)⟩, ⟨areaIndex (3,5,9),true,(5709/12500)⟩,
   ⟨areaIndex (2,5,9),true,(5897/15625)⟩, ⟨areaIndex (2,4,5),true,(40983/100000)⟩, ⟨areaIndex (2,3,4),true,(355129/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(5501/15625)⟩, ⟨areaIndex (1,4,5),true,(105857/250000)⟩, ⟨areaIndex (1,3,5),true,(389863/500000)⟩,
   ⟨areaIndex (0,8,9),true,(52121/125000)⟩, ⟨areaIndex (0,4,5),true,(313687/1000000)⟩, ⟨areaIndex (0,3,5),true,(117167/250000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 47,[772, 34, 767],⟨areaIndex (4,5,9),true,(90651/250000)⟩⟩, .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [17, 77] ⟨areaIndex (1,2,7),true,(86261/500000)⟩,
   .regular ⟨.polynomial 53,[65],⟨areaIndex (3,4,5),false,(53803/200000)⟩⟩, .regular ⟨.polynomial 90,[8],⟨areaIndex (2,4,5),false,(644871/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[8],⟨areaIndex (2,3,4),false,(59017/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[769, 47, 818, 821, 20, 17],⟨areaIndex (0,3,6),true,(617/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[770, 48, 819, 822, 20, 34],⟨areaIndex (0,6,7),true,(66259/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[771, 49, 820, 823, 18, 15, 70],⟨areaIndex (3,5,6),true,(306587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[772, 50, 821, 824, 18, 15, 12],⟨areaIndex (4,5,6),true,(14623/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[773, 51, 822, 825, 816, 26, 791],⟨areaIndex (6,7,9),true,(1557/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 6,5,9, false⟩,[773, 810, 4, 826, 762, 751, 12],⟨areaIndex (5,6,9),false,(370131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,9, false⟩,[87, 808, 4, 827, 770, 818],⟨areaIndex (0,6,9),false,(64423/250000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(64423/250000)⟩, ⟨areaIndex (5,6,9),false,(370131/500000)⟩, ⟨areaIndex (6,7,9),true,(1557/15625)⟩,
   ⟨areaIndex (4,5,6),true,(14623/40000)⟩, ⟨areaIndex (3,5,6),true,(306587/500000)⟩, ⟨areaIndex (0,6,7),true,(66259/500000)⟩,
   ⟨areaIndex (0,3,6),true,(617/2500)⟩, ⟨areaIndex (2,3,4),false,(59017/100000)⟩, ⟨areaIndex (2,4,5),false,(644871/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(53803/200000)⟩, ⟨areaIndex (1,2,7),true,(86261/500000)⟩, ⟨areaIndex (4,5,9),true,(90651/250000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[88, 809, 5, 828, 28, 10],⟨areaIndex (1,2,6),true,(12981/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[89, 810, 6, 829, 26, 30],⟨areaIndex (1,6,9),true,(10281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[90, 811, 7, 830, 47, 817, 796],⟨areaIndex (2,6,9),true,(115757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[774, 1, 45, 831, 832, 72],⟨areaIndex (0,5,6),true,(1257/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[770, 788, 55, 826, 31, 818, 24],⟨areaIndex (1,3,8),true,(61937/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[771, 789, 56, 827, 31, 39, 91],⟨areaIndex (1,7,8),true,(161697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[772, 790, 57, 828, 46, 805, 41],⟨areaIndex (2,7,8),true,(16453/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[773, 791, 58, 829, 38, 59, 68],⟨areaIndex (3,7,8),true,(56707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[95, 785, 827, 46, 780, 779],⟨areaIndex (0,1,7),false,(413997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[765, 793, 59, 42, 34, 774, 773],⟨areaIndex (0,8,9),false,(42857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[17, 62, 809, 813, 53, 30, 29],⟨areaIndex (1,5,7),true,(240749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[18, 63, 810, 814, 699, 803],⟨areaIndex (3,5,7),false,(151623/250000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(151623/250000)⟩, ⟨areaIndex (1,5,7),true,(240749/500000)⟩, ⟨areaIndex (0,8,9),false,(42857/62500)⟩,
   ⟨areaIndex (0,1,7),false,(413997/1000000)⟩, ⟨areaIndex (3,7,8),true,(56707/250000)⟩, ⟨areaIndex (2,7,8),true,(16453/125000)⟩,
   ⟨areaIndex (1,7,8),true,(161697/500000)⟩, ⟨areaIndex (1,3,8),true,(61937/125000)⟩, ⟨areaIndex (0,5,6),true,(1257/10000)⟩,
   ⟨areaIndex (2,6,9),true,(115757/1000000)⟩, ⟨areaIndex (1,6,9),true,(10281/100000)⟩, ⟨areaIndex (1,2,6),true,(12981/125000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 64, 811, 815, 20, 21],⟨areaIndex (4,5,7),false,(60503/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[20, 65, 812, 816, 49, 17, 16],⟨areaIndex (5,6,7),true,(331739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[702, 75, 49, 817, 31, 806],⟨areaIndex (3,4,7),true,(85007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[763, 52, 809, 814, 72, 37, 84],⟨areaIndex (0,5,7),true,(178357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 797, 8, 804, 43, 845, 42],⟨areaIndex (0,1,8),true,(179503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[5, 798, 9, 805, 23, 13, 22],⟨areaIndex (0,6,8),true,(29063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 799, 10, 806, 38, 7],⟨areaIndex (1,5,8),true,(193397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 800, 66, 803, 41, 3],⟨areaIndex (0,5,8),true,(12881/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[21, 22, 800, 6, 34, 33],⟨areaIndex (3,7,9),true,(49771/500000)⟩⟩, .regular ⟨.polynomial 55,[14, 802],⟨areaIndex (2,3,5),true,(365737/500000)⟩⟩,
   .regular ⟨.polynomial 0,[850, 847, 21],⟨areaIndex (0,1,2),true,(36231/125000)⟩⟩, .regular ⟨.polynomial 1,[851, 29, 835],⟨areaIndex (0,1,3),true,(541/1250)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(541/1250)⟩, ⟨areaIndex (0,1,2),true,(36231/125000)⟩, ⟨areaIndex (2,3,5),true,(365737/500000)⟩,
   ⟨areaIndex (3,7,9),true,(49771/500000)⟩, ⟨areaIndex (0,5,8),true,(12881/100000)⟩, ⟨areaIndex (1,5,8),true,(193397/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(29063/200000)⟩, ⟨areaIndex (0,1,8),true,(179503/1000000)⟩, ⟨areaIndex (0,5,7),true,(178357/500000)⟩,
   ⟨areaIndex (3,4,7),true,(85007/500000)⟩, ⟨areaIndex (5,6,7),true,(331739/1000000)⟩, ⟨areaIndex (4,5,7),false,(60503/125000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 56,[852, 29, 833],⟨areaIndex (0,1,7),true,(159259/500000)⟩⟩, .regular ⟨.polynomial 57,[853, 67, 23],⟨areaIndex (0,1,9),true,(338699/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[848, 6, 810],⟨areaIndex (0,4,5),true,(31481/100000)⟩⟩, .regular ⟨.polynomial 59,[11, 846, 807],⟨areaIndex (0,5,9),true,(271357/500000)⟩⟩,
   .regular ⟨.polynomial 60,[38, 839, 831],⟨areaIndex (1,2,3),true,(179261/500000)⟩⟩, .regular ⟨.polynomial 61,[24, 10, 817],⟨areaIndex (1,3,5),true,(781893/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[63, 11, 814],⟨areaIndex (1,4,5),true,(424177/1000000)⟩⟩, .regular ⟨.polynomial 93,[20, 60, 811],⟨areaIndex (1,5,9),true,(693877/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[26, 61, 809],⟨areaIndex (1,8,9),true,(535773/1000000)⟩⟩, .regular ⟨.polynomial 62,[836, 832, 18],⟨areaIndex (2,3,4),true,(178007/500000)⟩⟩,
   .regular ⟨.polynomial 64,[27, 828, 811],⟨areaIndex (2,8,9),true,(39703/125000)⟩⟩, .regular ⟨.polynomial 95,[823, 27, 816],⟨areaIndex (3,5,7),true,(103207/250000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(103207/250000)⟩, ⟨areaIndex (2,8,9),true,(39703/125000)⟩, ⟨areaIndex (2,3,4),true,(178007/500000)⟩,
   ⟨areaIndex (1,8,9),true,(535773/1000000)⟩, ⟨areaIndex (1,5,9),true,(693877/1000000)⟩, ⟨areaIndex (1,4,5),true,(424177/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(781893/1000000)⟩, ⟨areaIndex (1,2,3),true,(179261/500000)⟩, ⟨areaIndex (0,5,9),true,(271357/500000)⟩,
   ⟨areaIndex (0,4,5),true,(31481/100000)⟩, ⟨areaIndex (0,1,9),true,(338699/1000000)⟩, ⟨areaIndex (0,1,7),true,(159259/500000)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 115,[66, 15, 38],⟨areaIndex (3,6,9),true,(303621/1000000)⟩⟩, .regular ⟨.polynomial 109,[23, 817, 39],⟨areaIndex (5,6,9),true,(524387/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[14, 863, 866, 62, 814],⟨areaIndex (0,3,6),true,(247013/1000000)⟩⟩, .regular ⟨.polynomial 68,[16, 11, 868, 84, 810],⟨areaIndex (0,2,5),true,(346737/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[868, 80, 15, 865, 816],⟨areaIndex (0,6,7),true,(66303/500000)⟩⟩, .regular ⟨.polynomial 71,[870, 83, 869, 13, 812],⟨areaIndex (0,5,6),true,(63031/500000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 851, 870, 52, 33],⟨areaIndex (1,2,6),true,(51933/500000)⟩⟩, .regular ⟨.polynomial 110,[871, 72, 17, 852, 34],⟨areaIndex (1,6,9),true,(51451/500000)⟩⟩,
   .regular ⟨.polynomial 98,[10, 8, 847, 836, 732],⟨areaIndex (3,4,7),true,(85789/500000)⟩⟩, .regular ⟨.polynomial 111,[18, 826, 29, 829, 32],⟨areaIndex (0,5,8),true,(64513/500000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 827, 35, 834, 34],⟨areaIndex (1,5,8),true,(193729/1000000)⟩⟩, .regular ⟨.polynomial 75,[25, 828, 82, 835, 35],⟨areaIndex (2,5,8),true,(28303/200000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(28303/200000)⟩, ⟨areaIndex (1,5,8),true,(193729/1000000)⟩, ⟨areaIndex (0,5,8),true,(64513/500000)⟩,
   ⟨areaIndex (3,4,7),true,(85789/500000)⟩, ⟨areaIndex (1,6,9),true,(51451/500000)⟩, ⟨areaIndex (1,2,6),true,(51933/500000)⟩,
   ⟨areaIndex (0,5,6),true,(63031/500000)⟩, ⟨areaIndex (0,6,7),true,(66303/500000)⟩, ⟨areaIndex (0,2,5),true,(346737/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(247013/1000000)⟩, ⟨areaIndex (5,6,9),true,(524387/1000000)⟩, ⟨areaIndex (3,6,9),true,(303621/1000000)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 77,[43, 827, 15, 836, 66],⟨areaIndex (3,8,9),true,(8513/31250)⟩⟩, .regular ⟨.polynomial 117,[82, 830, 43, 833, 67],⟨areaIndex (4,7,8),true,(60911/500000)⟩⟩,
   .regular ⟨.polynomial 99,[83, 829, 17, 834, 68],⟨areaIndex (4,8,9),true,(177923/1000000)⟩⟩, .regular ⟨.polynomial 112,[25, 16, 72, 866, 803],⟨areaIndex (0,2,9),true,(39109/200000)⟩⟩,
   .regular ⟨.polynomial 116,[66, 54, 15, 832, 53],⟨areaIndex (3,7,9),true,(12453/125000)⟩⟩, .regular ⟨.polynomial 100,[68, 881, 21, 878, 868, 11, 53],⟨areaIndex (1,2,5),true,(432117/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[69, 882, 22, 879, 869, 12, 814],⟨areaIndex (0,6,9),true,(71759/500000)⟩⟩, .regular ⟨.polynomial 79,[20, 883, 22, 880, 870, 37, 55],⟨areaIndex (1,2,8),true,(360431/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[0, 875, 21, 31, 871, 94, 808],⟨areaIndex (0,2,7),true,(41731/200000)⟩⟩, .regular ⟨.polynomial 26,[871, 11, 849, 40, 27, 879, 813],⟨areaIndex (0,3,8),true,(31183/125000)⟩⟩,
   .regular ⟨.polynomial 81,[70, 41, 47, 880, 92, 12, 814],⟨areaIndex (0,7,8),true,(233433/1000000)⟩⟩, .regular ⟨.polynomial 82,[71, 860, 839, 25, 70, 862, 747],⟨areaIndex (4,7,9),true,(105133/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(105133/1000000)⟩, ⟨areaIndex (0,7,8),true,(233433/1000000)⟩, ⟨areaIndex (0,3,8),true,(31183/125000)⟩,
   ⟨areaIndex (0,2,7),true,(41731/200000)⟩, ⟨areaIndex (1,2,8),true,(360431/1000000)⟩, ⟨areaIndex (0,6,9),true,(71759/500000)⟩,
   ⟨areaIndex (1,2,5),true,(432117/1000000)⟩, ⟨areaIndex (3,7,9),true,(12453/125000)⟩, ⟨areaIndex (0,2,9),true,(39109/200000)⟩,
   ⟨areaIndex (4,8,9),true,(177923/1000000)⟩, ⟨areaIndex (4,7,8),true,(60911/500000)⟩, ⟨areaIndex (3,8,9),true,(8513/31250)⟩] ++ state65

theorem steps66_checked : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.polynomial 102,[889, 57, 28, 885, 32, 17, 831],⟨areaIndex (2,5,6),true,(65079/250000)⟩⟩, .regular ⟨.polynomial 103,[30, 855, 72, 71, 29, 860, 816],⟨areaIndex (2,5,7),true,(24043/125000)⟩⟩,
   .regular ⟨.polynomial 83,[33, 74, 32, 861, 8, 17, 750],⟨areaIndex (1,4,7),true,(141577/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 847, 33, 885, 892, 854, 831],⟨areaIndex (1,4,8),true,(138177/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[35, 848, 42, 0, 10, 855, 822],⟨areaIndex (2,4,8),true,(35267/200000)⟩⟩, .regular ⟨.polynomial 105,[41, 845, 876, 37, 40, 79, 818],⟨areaIndex (0,3,7),true,(123987/500000)⟩⟩,
   .regular ⟨.polynomial 113,[878, 846, 875, 80, 877, 28, 819],⟨areaIndex (3,6,7),true,(104873/1000000)⟩⟩, .regular ⟨.polynomial 85,[44, 14, 38, 886, 43, 861, 837],⟨areaIndex (1,7,9),true,(59859/500000)⟩⟩,
   .regular ⟨.polynomial 86,[896, 893, 25],⟨areaIndex (0,1,2),true,(144933/500000)⟩⟩, .regular ⟨.polynomial 35,[897, 30, 881],⟨areaIndex (0,1,3),true,(433013/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[898, 29, 879],⟨areaIndex (0,1,7),true,(159303/500000)⟩⟩, .regular ⟨.polynomial 37,[899, 16, 27],⟨areaIndex (0,1,9),true,(16971/50000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(16971/50000)⟩, ⟨areaIndex (0,1,7),true,(159303/500000)⟩, ⟨areaIndex (0,1,3),true,(433013/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(144933/500000)⟩, ⟨areaIndex (1,7,9),true,(59859/500000)⟩, ⟨areaIndex (3,6,7),true,(104873/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(123987/500000)⟩, ⟨areaIndex (2,4,8),true,(35267/200000)⟩, ⟨areaIndex (1,4,8),true,(138177/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(141577/500000)⟩, ⟨areaIndex (2,5,7),true,(24043/125000)⟩, ⟨areaIndex (2,5,6),true,(65079/250000)⟩] ++ state66

theorem steps67_checked : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.polynomial 38,[15, 6, 875],⟨areaIndex (0,2,3),true,(549629/1000000)⟩⟩, .regular ⟨.polynomial 106,[15, 27, 861],⟨areaIndex (0,3,5),true,(47149/100000)⟩⟩,
   .regular ⟨.polynomial 87,[896, 28, 858],⟨areaIndex (0,4,5),true,(157513/500000)⟩⟩, .regular ⟨.polynomial 88,[70, 28, 863],⟨areaIndex (1,3,5),true,(31289/40000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 29, 860],⟨areaIndex (1,4,5),true,(212453/500000)⟩⟩, .regular ⟨.polynomial 43,[833, 13, 861],⟨areaIndex (1,5,8),false,(351667/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[881, 877, 33],⟨areaIndex (2,3,4),true,(178789/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 31, 863],⟨areaIndex (2,4,5),true,(8217/20000)⟩⟩,
   .regular ⟨.polynomial 108,[18, 874, 860],⟨areaIndex (2,5,9),true,(47293/125000)⟩⟩, .regular ⟨.polynomial 89,[869, 32, 860],⟨areaIndex (3,5,9),true,(28651/62500)⟩⟩,
   .regular ⟨.polynomial 114,[15, 29, 84],⟨areaIndex (3,6,9),true,(60829/200000)⟩⟩, .regular ⟨.polynomial 118,[867, 33, 864],⟨areaIndex (4,5,7),true,(153911/500000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(153911/500000)⟩, ⟨areaIndex (3,6,9),true,(60829/200000)⟩, ⟨areaIndex (3,5,9),true,(28651/62500)⟩,
   ⟨areaIndex (2,5,9),true,(47293/125000)⟩, ⟨areaIndex (2,4,5),true,(8217/20000)⟩, ⟨areaIndex (2,3,4),true,(178789/500000)⟩,
   ⟨areaIndex (1,5,8),false,(351667/1000000)⟩, ⟨areaIndex (1,4,5),true,(212453/500000)⟩, ⟨areaIndex (1,3,5),true,(31289/40000)⟩,
   ⟨areaIndex (0,4,5),true,(157513/500000)⟩, ⟨areaIndex (0,3,5),true,(47149/100000)⟩, ⟨areaIndex (0,2,3),true,(549629/1000000)⟩] ++ state67

theorem steps68_checked : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.regular ⟨.polynomial 47,[868, 33, 863],⟨areaIndex (4,5,9),true,(363923/1000000)⟩⟩, .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [16, 76] ⟨areaIndex (1,2,7),true,(2157/12500)⟩,
   .regular ⟨.polynomial 53,[64],⟨areaIndex (3,4,5),false,(134263/500000)⟩⟩, .regular ⟨.polynomial 90,[8],⟨areaIndex (2,4,5),false,(321211/500000)⟩⟩,
   .regular ⟨.polynomial 90,[8],⟨areaIndex (2,3,4),false,(11783/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[865, 46, 914, 917, 19, 16],⟨areaIndex (0,3,6),true,(247653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[866, 47, 915, 918, 19, 33],⟨areaIndex (0,6,7),true,(33221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[867, 48, 916, 919, 17, 15, 69],⟨areaIndex (3,5,6),true,(615327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[868, 49, 917, 920, 17, 15, 12],⟨areaIndex (4,5,6),true,(366869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[869, 50, 918, 921, 912, 25, 887],⟨areaIndex (6,7,9),true,(99733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 6,5,9, false⟩,[869, 906, 4, 922, 858, 847, 12],⟨areaIndex (5,6,9),false,(740019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,9, false⟩,[86, 904, 4, 923, 866, 914],⟨areaIndex (0,6,9),false,(257659/1000000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(257659/1000000)⟩, ⟨areaIndex (5,6,9),false,(740019/1000000)⟩, ⟨areaIndex (6,7,9),true,(99733/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(366869/1000000)⟩, ⟨areaIndex (3,5,6),true,(615327/1000000)⟩, ⟨areaIndex (0,6,7),true,(33221/250000)⟩,
   ⟨areaIndex (0,3,6),true,(247653/1000000)⟩, ⟨areaIndex (2,3,4),false,(11783/20000)⟩, ⟨areaIndex (2,4,5),false,(321211/500000)⟩,
   ⟨areaIndex (3,4,5),false,(134263/500000)⟩, ⟨areaIndex (1,2,7),true,(2157/12500)⟩, ⟨areaIndex (4,5,9),true,(363923/1000000)⟩] ++ state68

theorem steps69_checked : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[87, 905, 5, 924, 27, 10],⟨areaIndex (1,2,6),true,(103879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[88, 906, 6, 925, 25, 29],⟨areaIndex (1,6,9),true,(5157/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[89, 907, 7, 926, 46, 913, 892],⟨areaIndex (2,6,9),true,(23207/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[870, 1, 44, 927, 928, 71],⟨areaIndex (0,5,6),true,(126177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[866, 884, 54, 922, 30, 914, 24],⟨areaIndex (1,3,8),true,(248277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[867, 885, 55, 923, 30, 38, 90],⟨areaIndex (1,7,8),true,(325539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[868, 886, 56, 924, 45, 901, 40],⟨areaIndex (2,7,8),true,(131977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[869, 887, 57, 925, 37, 58, 67],⟨areaIndex (3,7,8),true,(57291/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[94, 881, 923, 45, 876, 875],⟨areaIndex (0,1,7),false,(206981/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,9, true⟩,[861, 889, 58, 41, 33, 870, 869],⟨areaIndex (0,8,9),false,(342771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[17, 61, 905, 909, 52, 30, 29],⟨areaIndex (1,5,7),true,(48341/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[18, 62, 906, 910, 795, 899],⟨areaIndex (3,5,7),false,(151493/250000)⟩⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(151493/250000)⟩, ⟨areaIndex (1,5,7),true,(48341/100000)⟩, ⟨areaIndex (0,8,9),false,(342771/500000)⟩,
   ⟨areaIndex (0,1,7),false,(206981/500000)⟩, ⟨areaIndex (3,7,8),true,(57291/250000)⟩, ⟨areaIndex (2,7,8),true,(131977/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(325539/1000000)⟩, ⟨areaIndex (1,3,8),true,(248277/500000)⟩, ⟨areaIndex (0,5,6),true,(126177/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(23207/200000)⟩, ⟨areaIndex (1,6,9),true,(5157/50000)⟩, ⟨areaIndex (1,2,6),true,(103879/1000000)⟩] ++ state69

theorem steps70_checked : replayFast facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 63, 907, 911, 20, 21],⟨areaIndex (4,5,7),false,(60249/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[20, 64, 908, 912, 48, 17, 16],⟨areaIndex (5,6,7),true,(13327/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[798, 74, 48, 913, 31, 902],⟨areaIndex (3,4,7),true,(17229/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[859, 51, 905, 910, 71, 36, 83],⟨areaIndex (0,5,7),true,(358221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 893, 8, 900, 42, 941, 41],⟨areaIndex (0,1,8),true,(89903/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[5, 894, 9, 901, 23, 13, 22],⟨areaIndex (0,6,8),true,(145849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 895, 10, 902, 38, 7],⟨areaIndex (1,5,8),true,(607/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 896, 65, 899, 40, 3],⟨areaIndex (0,5,8),true,(64951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,9), 7,3,9, true⟩,[21, 22, 896, 6, 34, 33],⟨areaIndex (3,7,9),true,(100003/1000000)⟩⟩, .regular ⟨.polynomial 55,[14, 898],⟨areaIndex (2,3,5),true,(731827/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[946, 943, 21],⟨areaIndex (0,1,2),true,(289879/1000000)⟩⟩, .regular ⟨.polynomial 1,[947, 29, 931],⟨areaIndex (0,1,3),true,(433653/1000000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(433653/1000000)⟩, ⟨areaIndex (0,1,2),true,(289879/1000000)⟩, ⟨areaIndex (2,3,5),true,(731827/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(100003/1000000)⟩, ⟨areaIndex (0,5,8),true,(64951/500000)⟩, ⟨areaIndex (1,5,8),true,(607/3125)⟩,
   ⟨areaIndex (0,6,8),true,(145849/1000000)⟩, ⟨areaIndex (0,1,8),true,(89903/500000)⟩, ⟨areaIndex (0,5,7),true,(358221/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(17229/100000)⟩, ⟨areaIndex (5,6,7),true,(13327/40000)⟩, ⟨areaIndex (4,5,7),false,(60249/125000)⟩] ++ state70

theorem steps71_checked : replayFast facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step :=
  [.regular ⟨.polynomial 56,[948, 29, 929],⟨areaIndex (0,1,7),true,(79721/250000)⟩⟩, .regular ⟨.polynomial 57,[949, 66, 23],⟨areaIndex (0,1,9),true,(169829/500000)⟩⟩,
   .regular ⟨.polynomial 2,[944, 6, 906],⟨areaIndex (0,4,5),true,(157951/500000)⟩⟩, .regular ⟨.polynomial 59,[11, 942, 903],⟨areaIndex (0,5,9),true,(544221/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[18, 943, 901],⟨areaIndex (0,7,8),false,(249771/500000)⟩⟩, .regular ⟨.polynomial 60,[39, 936, 928],⟨areaIndex (1,2,3),true,(2241/6250)⟩⟩,
   .regular ⟨.polynomial 61,[25, 11, 914],⟨areaIndex (1,3,5),true,(391897/500000)⟩⟩, .regular ⟨.polynomial 92,[63, 12, 911],⟨areaIndex (1,4,5),true,(425417/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[21, 60, 908],⟨areaIndex (1,5,9),true,(10877/15625)⟩⟩, .regular ⟨.polynomial 4,[27, 61, 906],⟨areaIndex (1,8,9),true,(538257/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[933, 929, 19],⟨areaIndex (2,3,4),true,(35829/100000)⟩⟩, .regular ⟨.polynomial 64,[28, 925, 908],⟨areaIndex (2,8,9),true,(317977/1000000)⟩⟩]

def state72 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(317977/1000000)⟩, ⟨areaIndex (2,3,4),true,(35829/100000)⟩, ⟨areaIndex (1,8,9),true,(538257/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(10877/15625)⟩, ⟨areaIndex (1,4,5),true,(425417/1000000)⟩, ⟨areaIndex (1,3,5),true,(391897/500000)⟩,
   ⟨areaIndex (1,2,3),true,(2241/6250)⟩, ⟨areaIndex (0,7,8),false,(249771/500000)⟩, ⟨areaIndex (0,5,9),true,(544221/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(157951/500000)⟩, ⟨areaIndex (0,1,9),true,(169829/500000)⟩, ⟨areaIndex (0,1,7),true,(79721/250000)⟩] ++ state71

theorem steps72_checked : replayFast facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step :=
  [.regular ⟨.polynomial 95,[920, 28, 913],⟨areaIndex (3,5,7),true,(103791/250000)⟩⟩, .regular ⟨.polynomial 115,[66, 16, 39],⟨areaIndex (3,6,9),true,(304609/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[24, 914, 40],⟨areaIndex (5,6,9),true,(131477/250000)⟩⟩, .regular ⟨.polynomial 96,[15, 960, 963, 62, 911],⟨areaIndex (0,3,6),true,(49563/200000)⟩⟩,
   .regular ⟨.polynomial 68,[17, 12, 965, 84, 907],⟨areaIndex (0,2,5),true,(347859/1000000)⟩⟩, .regular ⟨.polynomial 69,[965, 80, 16, 962, 913],⟨areaIndex (0,6,7),true,(66477/500000)⟩⟩,
   .regular ⟨.polynomial 71,[967, 83, 966, 14, 909],⟨areaIndex (0,5,6),true,(25291/200000)⟩⟩, .regular ⟨.polynomial 72,[20, 948, 967, 53, 34],⟨areaIndex (1,2,6),true,(10389/100000)⟩⟩,
   .regular ⟨.polynomial 110,[968, 72, 18, 949, 35],⟨areaIndex (1,6,9),true,(51601/500000)⟩⟩, .regular ⟨.polynomial 98,[10, 8, 944, 933, 829],⟨areaIndex (3,4,7),true,(173537/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[19, 923, 30, 926, 33],⟨areaIndex (0,5,8),true,(130071/1000000)⟩⟩, .regular ⟨.polynomial 19,[16, 924, 36, 931, 35],⟨areaIndex (1,5,8),true,(2431/12500)⟩⟩]

def state73 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(2431/12500)⟩, ⟨areaIndex (0,5,8),true,(130071/1000000)⟩, ⟨areaIndex (3,4,7),true,(173537/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(51601/500000)⟩, ⟨areaIndex (1,2,6),true,(10389/100000)⟩, ⟨areaIndex (0,5,6),true,(25291/200000)⟩,
   ⟨areaIndex (0,6,7),true,(66477/500000)⟩, ⟨areaIndex (0,2,5),true,(347859/1000000)⟩, ⟨areaIndex (0,3,6),true,(49563/200000)⟩,
   ⟨areaIndex (5,6,9),true,(131477/250000)⟩, ⟨areaIndex (3,6,9),true,(304609/1000000)⟩, ⟨areaIndex (3,5,7),true,(103791/250000)⟩] ++ state72

theorem steps73_checked : replayFast facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step :=
  [.regular ⟨.polynomial 75,[26, 925, 82, 932, 36],⟨areaIndex (2,5,8),true,(70917/500000)⟩⟩, .regular ⟨.polynomial 119,[24, 922, 964, 43, 20],⟨areaIndex (1,7,9),true,(29993/250000)⟩⟩,
   .regular ⟨.polynomial 77,[45, 925, 16, 934, 68],⟨areaIndex (3,8,9),true,(13683/50000)⟩⟩, .regular ⟨.polynomial 117,[83, 928, 45, 931, 69],⟨areaIndex (4,7,8),true,(122631/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[84, 927, 18, 932, 70],⟨areaIndex (4,8,9),true,(89443/500000)⟩⟩, .regular ⟨.polynomial 116,[67, 55, 15, 929, 54],⟨areaIndex (3,7,9),true,(50031/500000)⟩⟩,
   .regular ⟨.polynomial 100,[69, 978, 21, 975, 965, 11, 54],⟨areaIndex (1,2,5),true,(86693/200000)⟩⟩, .regular ⟨.polynomial 100,[70, 979, 22, 976, 966, 12, 911],⟨areaIndex (0,6,9),true,(143947/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[20, 980, 22, 977, 967, 38, 56],⟨areaIndex (1,2,8),true,(180847/500000)⟩⟩, .regular ⟨.polynomial 80,[0, 972, 21, 32, 968, 94, 905],⟨areaIndex (0,2,7),true,(209423/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[968, 11, 946, 41, 27, 976, 910],⟨areaIndex (0,3,8),true,(125297/500000)⟩⟩, .regular ⟨.polynomial 82,[71, 956, 935, 24, 70, 958, 843],⟨areaIndex (4,7,9),true,(21123/200000)⟩⟩]

def state74 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(21123/200000)⟩, ⟨areaIndex (0,3,8),true,(125297/500000)⟩, ⟨areaIndex (0,2,7),true,(209423/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(180847/500000)⟩, ⟨areaIndex (0,6,9),true,(143947/1000000)⟩, ⟨areaIndex (1,2,5),true,(86693/200000)⟩,
   ⟨areaIndex (3,7,9),true,(50031/500000)⟩, ⟨areaIndex (4,8,9),true,(89443/500000)⟩, ⟨areaIndex (4,7,8),true,(122631/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(13683/50000)⟩, ⟨areaIndex (1,7,9),true,(29993/250000)⟩, ⟨areaIndex (2,5,8),true,(70917/500000)⟩] ++ state73

theorem steps74_checked : replayFast facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step :=
  [.regular ⟨.polynomial 102,[985, 57, 27, 981, 32, 16, 927],⟨areaIndex (2,5,6),true,(65279/250000)⟩⟩, .regular ⟨.polynomial 103,[29, 951, 72, 71, 28, 956, 912],⟨areaIndex (2,5,7),true,(96499/500000)⟩⟩,
   .regular ⟨.polynomial 31,[38, 942, 31, 980, 987, 949, 926],⟨areaIndex (1,4,8),true,(34617/250000)⟩⟩, .regular ⟨.polynomial 104,[33, 943, 41, 0, 8, 950, 917],⟨areaIndex (2,4,8),true,(17673/100000)⟩⟩,
   .regular ⟨.polynomial 105,[40, 940, 971, 36, 39, 78, 913],⟨areaIndex (0,3,7),true,(248947/1000000)⟩⟩, .regular ⟨.polynomial 113,[973, 941, 970, 79, 972, 26, 914],⟨areaIndex (3,6,7),true,(105187/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[990, 987, 22],⟨areaIndex (0,1,2),true,(28989/100000)⟩⟩, .regular ⟨.polynomial 86,[939, 988, 23],⟨areaIndex (0,1,6),false,(43029/250000)⟩⟩,
   .regular ⟨.polynomial 35,[992, 28, 976],⟨areaIndex (0,1,3),true,(86763/200000)⟩⟩, .regular ⟨.polynomial 36,[993, 27, 974],⟨areaIndex (0,1,7),true,(159477/500000)⟩⟩,
   .regular ⟨.polynomial 37,[994, 14, 25],⟨areaIndex (0,1,9),true,(340149/1000000)⟩⟩, .regular ⟨.polynomial 120,[6, 986, 17],⟨areaIndex (0,3,9),true,(442009/1000000)⟩⟩]

def state75 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(442009/1000000)⟩, ⟨areaIndex (0,1,9),true,(340149/1000000)⟩, ⟨areaIndex (0,1,7),true,(159477/500000)⟩,
   ⟨areaIndex (0,1,3),true,(86763/200000)⟩, ⟨areaIndex (0,1,6),false,(43029/250000)⟩, ⟨areaIndex (0,1,2),true,(28989/100000)⟩,
   ⟨areaIndex (3,6,7),true,(105187/1000000)⟩, ⟨areaIndex (0,3,7),true,(248947/1000000)⟩, ⟨areaIndex (2,4,8),true,(17673/100000)⟩,
   ⟨areaIndex (1,4,8),true,(34617/250000)⟩, ⟨areaIndex (2,5,7),true,(96499/500000)⟩, ⟨areaIndex (2,5,6),true,(65279/250000)⟩] ++ state74

theorem steps75_checked : replayFast facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step :=
  [.regular ⟨.polynomial 87,[990, 25, 952],⟨areaIndex (0,4,5),true,(316071/1000000)⟩⟩, .regular ⟨.polynomial 88,[68, 25, 957],⟨areaIndex (1,3,5),true,(392017/500000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 26, 954],⟨areaIndex (1,4,5),true,(106487/250000)⟩⟩, .regular ⟨.polynomial 107,[974, 970, 29],⟨areaIndex (2,3,4),true,(359537/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 27, 956],⟨areaIndex (2,4,5),true,(102891/250000)⟩⟩, .regular ⟨.polynomial 121,[972, 967, 17],⟨areaIndex (2,4,9),true,(58323/200000)⟩⟩,
   .regular ⟨.polynomial 108,[16, 968, 954],⟨areaIndex (2,5,9),true,(189499/500000)⟩⟩, .regular ⟨.polynomial 89,[963, 28, 954],⟨areaIndex (3,5,9),true,(22983/50000)⟩⟩,
   .regular ⟨.polynomial 114,[14, 26, 82],⟨areaIndex (3,6,9),true,(152491/500000)⟩⟩, .regular ⟨.polynomial 118,[961, 29, 958],⟨areaIndex (4,5,7),true,(308631/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[962, 29, 957],⟨areaIndex (4,5,9),true,(182443/500000)⟩⟩, .support 49 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [16, 74] ⟨areaIndex (1,2,7),true,(21573/125000)⟩]

def state76 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(21573/125000)⟩, ⟨areaIndex (4,5,9),true,(182443/500000)⟩, ⟨areaIndex (4,5,7),true,(308631/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(152491/500000)⟩, ⟨areaIndex (3,5,9),true,(22983/50000)⟩, ⟨areaIndex (2,5,9),true,(189499/500000)⟩,
   ⟨areaIndex (2,4,9),true,(58323/200000)⟩, ⟨areaIndex (2,4,5),true,(102891/250000)⟩, ⟨areaIndex (2,3,4),true,(359537/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(106487/250000)⟩, ⟨areaIndex (1,3,5),true,(392017/500000)⟩, ⟨areaIndex (0,4,5),true,(316071/1000000)⟩] ++ state75

theorem steps76_checked : replayFast facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step :=
  [.regular ⟨.polynomial 53,[62],⟨areaIndex (3,4,5),false,(268173/1000000)⟩⟩, .regular ⟨.polynomial 90,[9],⟨areaIndex (2,4,5),false,(640463/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[9],⟨areaIndex (2,3,4),false,(147109/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[959, 43, 1008, 1011, 17, 29],⟨areaIndex (0,6,7),true,(66583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,5, false⟩,[960, 44, 1009, 1012, 15, 13, 11],⟨areaIndex (4,5,6),true,(36783/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[961, 45, 1010, 1013, 1004, 39, 979],⟨areaIndex (6,7,9),true,(99797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[81, 995, 2, 1014, 23, 6],⟨areaIndex (1,2,6),true,(51949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[82, 996, 3, 1015, 20, 41],⟨areaIndex (1,6,9),true,(10337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,0,5, true⟩,[959, 0, 36, 1016, 1017, 64],⟨areaIndex (0,5,6),true,(126533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[955, 973, 46, 1011, 28, 47, 56],⟨areaIndex (3,7,8),true,(231013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 48, 989, 993, 39, 20, 19],⟨areaIndex (1,5,7),true,(242379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 49, 990, 994, 879, 983],⟨areaIndex (3,5,7),false,(605607/1000000)⟩⟩]

def state77 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(605607/1000000)⟩, ⟨areaIndex (1,5,7),true,(242379/500000)⟩, ⟨areaIndex (3,7,8),true,(231013/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(126533/1000000)⟩, ⟨areaIndex (1,6,9),true,(10337/100000)⟩, ⟨areaIndex (1,2,6),true,(51949/500000)⟩,
   ⟨areaIndex (6,7,9),true,(99797/1000000)⟩, ⟨areaIndex (4,5,6),true,(36783/100000)⟩, ⟨areaIndex (0,6,7),true,(66583/500000)⟩,
   ⟨areaIndex (2,3,4),false,(147109/250000)⟩, ⟨areaIndex (2,4,5),false,(640463/1000000)⟩, ⟨areaIndex (3,4,5),false,(268173/1000000)⟩] ++ state76

theorem steps77_checked : replayFast facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 50, 991, 995, 10, 11],⟨areaIndex (4,5,7),false,(240201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[941, 37, 987, 992, 56, 24, 69],⟨areaIndex (0,5,7),true,(359383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 975, 4, 982, 29, 1023, 28],⟨areaIndex (0,1,8),true,(36007/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 976, 5, 983, 25, 4],⟨areaIndex (1,5,8),true,(194841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 977, 6, 984, 78, 38],⟨areaIndex (2,5,8),true,(7101/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[4, 978, 49, 981, 28, 3],⟨areaIndex (0,5,8),true,(130759/1000000)⟩⟩]

def state78 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(130759/1000000)⟩, ⟨areaIndex (2,5,8),true,(7101/50000)⟩, ⟨areaIndex (1,5,8),true,(194841/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(36007/200000)⟩, ⟨areaIndex (0,5,7),true,(359383/1000000)⟩, ⟨areaIndex (4,5,7),false,(240201/500000)⟩] ++ state77

theorem steps78_checked : replayFast facts clauses state77 steps78 = some state78 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(28989/100000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,6),false,(43029/250000)⟩, ⟨areaIndex (0,1,7),true,(159477/500000)⟩, ⟨areaIndex (0,1,8),true,(36007/200000)⟩,
   ⟨areaIndex (0,2,5),true,(347859/1000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(125297/500000)⟩,
   ⟨areaIndex (0,3,9),true,(442009/1000000)⟩, ⟨areaIndex (0,4,5),true,(316071/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(126533/1000000)⟩, ⟨areaIndex (0,5,8),true,(130759/1000000)⟩, ⟨areaIndex (0,5,9),true,(544221/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(51949/500000)⟩, ⟨areaIndex (1,2,6),false,(91503/500000)⟩,
   ⟨areaIndex (1,2,7),true,(21573/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(194841/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(731827/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(58323/200000)⟩,
   ⟨areaIndex (2,5,6),true,(65279/250000)⟩, ⟨areaIndex (2,5,8),true,(7101/50000)⟩, ⟨areaIndex (2,5,9),true,(189499/500000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(317977/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(22983/50000)⟩, ⟨areaIndex (3,6,9),true,(152491/500000)⟩,
   ⟨areaIndex (4,5,6),true,(36783/100000)⟩, ⟨areaIndex (4,5,7),true,(308631/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(182443/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(99797/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  have hb65 := replayFast_sound hs hx hr hb64 steps64_checked
  have hb66 := replayFast_sound hs hx hr hb65 steps65_checked
  have hb67 := replayFast_sound hs hx hr hb66 steps66_checked
  have hb68 := replayFast_sound hs hx hr hb67 steps67_checked
  have hb69 := replayFast_sound hs hx hr hb68 steps68_checked
  have hb70 := replayFast_sound hs hx hr hb69 steps69_checked
  have hb71 := replayFast_sound hs hx hr hb70 steps70_checked
  have hb72 := replayFast_sound hs hx hr hb71 steps71_checked
  have hb73 := replayFast_sound hs hx hr hb72 steps72_checked
  have hb74 := replayFast_sound hs hx hr hb73 steps73_checked
  have hb75 := replayFast_sound hs hx hr hb74 steps74_checked
  have hb76 := replayFast_sound hs hx hr hb75 steps75_checked
  have hb77 := replayFast_sound hs hx hr hb76 steps76_checked
  have hb78 := replayFast_sound hs hx hr hb77 steps77_checked
  have hb79 := replayFast_sound hs hx hr hb78 steps78_checked
  have hsub : exported.all (state78.contains) = true := by decide +kernel
  intro e he
  exact hb79 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmllmStage0
