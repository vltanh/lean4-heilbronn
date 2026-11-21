module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmHpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhpmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((21039/40000),(318567/500000)), ((210719/1000000),(440981/1000000)), ((13857/20000),(878879/1000000)), ((766087/1000000),(907/1000)), ((670567/1000000),(841543/1000000)), ((887511/1000000),(1)), ((235627/1000000),(114471/250000)), ((34797/250000),(360503/1000000)), ((499561/1000000),(775099/1000000)), ((29023/100000),(313559/500000)), ((215047/1000000),(55593/125000)), ((189403/250000),(443501/500000)), ((21063/25000),(1)), ((34797/250000),(512943/1000000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (0,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (1,5,6) false, Bracket.fact (1,4,6) true, Bracket.fact (1,6,7) false,
   Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(19561441/25000000)⟩, ⟨areaIndex (2,4,5),false,(105717861163/125000000000)⟩, ⟨areaIndex (2,3,9),false,(1179167279/5000000000)⟩,
   ⟨areaIndex (2,3,8),false,(354765096621/500000000000)⟩, ⟨areaIndex (2,3,5),false,(18711299/20000000)⟩, ⟨areaIndex (1,8,9),false,(349745709949/500000000000)⟩,
   ⟨areaIndex (1,5,9),false,(897367836017/1000000000000)⟩, ⟨areaIndex (1,5,8),false,(210466587219/500000000000)⟩, ⟨areaIndex (1,4,9),false,(22664864893/31250000000)⟩,
   ⟨areaIndex (1,4,5),false,(841543/1000000)⟩, ⟨areaIndex (1,3,9),false,(151504855793/250000000000)⟩, ⟨areaIndex (1,3,8),false,(350386554519/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(980403133/1000000000)⟩, ⟨areaIndex (1,3,4),false,(54624678153/125000000000)⟩, ⟨areaIndex (1,2,5),false,(2088/3125)⟩,
   ⟨areaIndex (0,5,9),false,(18961/40000)⟩, ⟨areaIndex (0,4,5),false,(15956496823/40000000000)⟩, ⟨areaIndex (0,3,5),false,(18961/40000)⟩,
   ⟨areaIndex (0,1,9),false,(610964596671/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(8361440741/40000000000)⟩, ⟨areaIndex (0,1,4),false,(174048167327/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(378069889273/500000000000)⟩, ⟨areaIndex (0,1,2),false,(83145987/195312500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(17403135233/125000000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(211385653511/500000000000)⟩, ⟨areaIndex (2,3,5),true,(48799624769/62500000000)⟩, ⟨areaIndex (2,3,4),true,(18715453029/125000000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(52122832691/62500000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(192953566603/1000000000000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(125078584497/1000000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(389000248617/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(67881078381/500000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(339326371539/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(865420749/1250000000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (19561441/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (105717861163/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (1179167279/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (354765096621/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (18711299/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (349745709949/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (897367836017/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (210466587219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (22664864893/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (841543/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (151504855793/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (350386554519/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (980403133/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (54624678153/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (2088/3125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (18961/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (15956496823/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (18961/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (610964596671/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (8361440741/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (174048167327/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (378069889273/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (83145987/195312500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,8,9) true true
      [((-1),[10, 13]), ((1),[3, 10]), ((1),[13]), ((1),[11, 12]), ((-1),[11]), ((-1),[3, 12])] (17403135233/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (211385653511/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (48799624769/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (18715453029/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (52122832691/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (192953566603/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (125078584497/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (389000248617/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (67881078381/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (339326371539/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (865420749/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,1,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,1,2,7,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 1 2 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 4 3 5 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 4 3 5 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 6 1 2 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 8 1 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 3 2 5 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 4 0 5 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 4 0 7 8 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 6 0 5 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 9 0 2 5 6

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 5 0 4 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 3 5 0 4 8 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 4 7 0 1 3 5

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 4 8 0 1 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 7 0 1 2 6

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 8 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,6,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,5,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,7,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,2,5,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,3,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,6,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (4,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (4,5,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,6,7)]), ((1),[(6,7,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 6 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,1,2) 6

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,1,7) 6

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,4,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,3,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,5,7) 6

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (1,8,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,5,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (3,5,7) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (4,5,7) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 9 0 1 3 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 3 5 0 1 4 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 7 8 0 2 3 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,1,2,6)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (1,3,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,5,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,3,5) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (1,2,4) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,3,5) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,5,9) 6

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,4,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (1,5,9) 7

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 7 8 0 1 2 9

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,2,5) 6

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨1,2,5,6,7⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (0,1,3,5)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .affine (1,5,7,9)

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (2,3,5,7)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .affine (2,3,7,8)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (0,1,9) 6

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .fan (3,5,6) 8

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨1,5,6,7,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 1 3 0 4 5 8

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (0,1,3,8)

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .fan (2,3,8) 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨6,0,1,2,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .six 0 2 1 5 6 7

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .six 1 7 0 3 4 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 1 7 0 4 5 8

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 2 7 0 1 3 5

def clause114 : Clause := [(relation114.index facts false).getD []]

def relation115 : Relation := .six 2 8 1 3 5 7

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 3 8 0 1 5 7

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .affine (0,1,2,7)

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .affine (0,3,4,5)

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .affine (2,3,5,8)

def clause119 : Clause := [(relation119.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 58, 25],⟨areaIndex (0,5,9),true,(155539/500000)⟩⟩, .regular ⟨.polynomial 0,[16, 59, 26],⟨areaIndex (0,5,7),false,(11521/40000)⟩⟩,
   .regular ⟨.polynomial 1,[14, 53, 49],⟨areaIndex (3,5,7),false,(152101/250000)⟩⟩, .regular ⟨.polynomial 2,[33, 32, 27],⟨areaIndex (3,5,9),true,(13009/40000)⟩⟩,
   .regular ⟨.polynomial 3,[77, 71, 75, 73, 26],⟨areaIndex (0,3,6),true,(151429/500000)⟩⟩, .regular ⟨.polynomial 4,[79, 69, 77, 73, 25],⟨areaIndex (0,2,5),true,(101233/500000)⟩⟩,
   .regular ⟨.polynomial 5,[79, 70, 78, 72, 26],⟨areaIndex (0,3,5),true,(4629/15625)⟩⟩, .regular ⟨.polynomial 6,[80, 57, 79, 60, 19],⟨areaIndex (0,1,4),true,(16179/31250)⟩⟩,
   .regular ⟨.polynomial 7,[81, 54, 27, 18, 20],⟨areaIndex (0,1,9),true,(362051/1000000)⟩⟩, .regular ⟨.polynomial 8,[61, 58, 60, 59, 22],⟨areaIndex (1,5,7),true,(13007/40000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 49, 53, 50, 11],⟨areaIndex (2,3,7),true,(51161/500000)⟩⟩, .regular ⟨.polynomial 10,[54, 48, 0, 49, 14],⟨areaIndex (2,5,7),true,(14469/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14469/125000)⟩, ⟨areaIndex (2,3,7),true,(51161/500000)⟩, ⟨areaIndex (1,5,7),true,(13007/40000)⟩,
   ⟨areaIndex (0,1,9),true,(362051/1000000)⟩, ⟨areaIndex (0,1,4),true,(16179/31250)⟩, ⟨areaIndex (0,3,5),true,(4629/15625)⟩,
   ⟨areaIndex (0,2,5),true,(101233/500000)⟩, ⟨areaIndex (0,3,6),true,(151429/500000)⟩, ⟨areaIndex (3,5,9),true,(13009/40000)⟩,
   ⟨areaIndex (3,5,7),false,(152101/250000)⟩, ⟨areaIndex (0,5,7),false,(11521/40000)⟩, ⟨areaIndex (0,5,9),true,(155539/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[85, 47, 5, 65, 24],⟨areaIndex (0,3,4),true,(150139/1000000)⟩⟩, .regular ⟨.polynomial 12,[69, 9, 65, 54, 17],⟨areaIndex (1,3,9),true,(5999/40000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 42, 78, 63, 23],⟨areaIndex (0,4,7),true,(202477/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 42, 78, 65, 31],⟨areaIndex (1,4,8),true,(141247/500000)⟩⟩,
   .regular ⟨.polynomial 15,[68, 40, 62, 46, 16],⟨areaIndex (1,5,8),true,(22701/125000)⟩⟩, .regular ⟨.polynomial 15,[69, 41, 63, 47, 24],⟨areaIndex (3,5,9),true,(67517/200000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 44, 6, 48, 15],⟨areaIndex (2,5,8),true,(27409/200000)⟩⟩, .regular ⟨.polynomial 17,[4, 44, 77, 47, 17],⟨areaIndex (4,7,9),true,(155463/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 45, 78, 66, 35],⟨areaIndex (1,7,9),true,(51797/250000)⟩⟩, .regular ⟨.polynomial 19,[75, 45, 67, 57, 26],⟨areaIndex (2,5,9),true,(144587/500000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 45, 1, 58, 27],⟨areaIndex (2,7,9),true,(95003/1000000)⟩⟩, .regular ⟨.polynomial 21,[53, 97, 4, 96, 65, 95, 27],⟨areaIndex (0,1,8),true,(171419/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(171419/1000000)⟩, ⟨areaIndex (2,7,9),true,(95003/1000000)⟩, ⟨areaIndex (2,5,9),true,(144587/500000)⟩,
   ⟨areaIndex (1,7,9),true,(51797/250000)⟩, ⟨areaIndex (4,7,9),true,(155463/1000000)⟩, ⟨areaIndex (2,5,8),true,(27409/200000)⟩,
   ⟨areaIndex (3,5,9),true,(67517/200000)⟩, ⟨areaIndex (1,5,8),true,(22701/125000)⟩, ⟨areaIndex (1,4,8),true,(141247/500000)⟩,
   ⟨areaIndex (0,4,7),true,(202477/1000000)⟩, ⟨areaIndex (1,3,9),true,(5999/40000)⟩, ⟨areaIndex (0,3,4),true,(150139/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[55, 87, 50, 11, 54, 9, 40],⟨areaIndex (3,7,8),true,(147251/1000000)⟩⟩, .regular ⟨.polynomial 23,[55, 87, 49, 12, 7, 88, 41],⟨areaIndex (3,8,9),true,(102197/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 97, 72, 93, 80, 87, 40],⟨areaIndex (0,6,9),true,(14979/100000)⟩⟩, .regular ⟨.polynomial 25,[80, 86, 62, 3, 79, 90, 36],⟨areaIndex (0,3,8),true,(70969/500000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 84, 65, 80, 9, 79, 39],⟨areaIndex (2,5,7),true,(15447/100000)⟩⟩, .regular ⟨.polynomial 27,[54, 21, 87, 79, 28, 78, 37],⟨areaIndex (0,5,7),true,(39053/200000)⟩⟩,
   .regular ⟨.polynomial 28,[53, 22, 87, 79, 88, 14, 38],⟨areaIndex (0,7,8),true,(27677/200000)⟩⟩, .regular ⟨.polynomial 29,[56, 102, 89, 79, 30, 76, 29],⟨areaIndex (1,6,9),true,(321/2000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 0, 93, 86, 99, 78, 50],⟨areaIndex (2,5,6),true,(172983/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 63, 2, 68, 96, 64, 50],⟨areaIndex (4,7,8),true,(30403/250000)⟩⟩,
   .regular ⟨.polynomial 32,[97, 16, 91, 69, 96, 64, 51],⟨areaIndex (4,8,9),true,(197287/1000000)⟩⟩, .regular ⟨.polynomial 33,[108, 63, 28, 84, 107, 69, 47],⟨areaIndex (0,4,7),true,(11721/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(11721/50000)⟩, ⟨areaIndex (4,8,9),true,(197287/1000000)⟩, ⟨areaIndex (4,7,8),true,(30403/250000)⟩,
   ⟨areaIndex (2,5,6),true,(172983/1000000)⟩, ⟨areaIndex (1,6,9),true,(321/2000)⟩, ⟨areaIndex (0,7,8),true,(27677/200000)⟩,
   ⟨areaIndex (0,5,7),true,(39053/200000)⟩, ⟨areaIndex (2,5,7),true,(15447/100000)⟩, ⟨areaIndex (0,3,8),true,(70969/500000)⟩,
   ⟨areaIndex (0,6,9),true,(14979/100000)⟩, ⟨areaIndex (3,8,9),true,(102197/500000)⟩, ⟨areaIndex (3,7,8),true,(147251/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[109, 63, 88, 99, 108, 69, 53],⟨areaIndex (1,4,8),true,(15901/50000)⟩⟩, .regular ⟨.polynomial 35,[92, 7, 104, 27, 108, 8, 59],⟨areaIndex (5,6,7),true,(1843/12500)⟩⟩,
   .regular ⟨.polynomial 36,[91, 64, 87, 68, 89, 65, 45],⟨areaIndex (3,4,7),true,(6421/62500)⟩⟩, .regular ⟨.polynomial 37,[110, 12, 7],⟨areaIndex (0,1,9),true,(40329/100000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 99, 70],⟨areaIndex (0,3,5),true,(163969/500000)⟩⟩, .regular ⟨.polynomial 39,[5, 99, 21],⟨areaIndex (0,4,9),true,(482883/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 100, 67],⟨areaIndex (0,5,9),true,(76253/200000)⟩⟩, .regular ⟨.polynomial 41,[12, 101, 66],⟨areaIndex (0,8,9),true,(64877/200000)⟩⟩,
   .regular ⟨.polynomial 42,[99, 92, 11],⟨areaIndex (1,2,5),true,(358983/1000000)⟩⟩, .regular ⟨.polynomial 43,[96, 94, 6],⟨areaIndex (1,3,4),true,(9023/31250)⟩⟩,
   .regular ⟨.polynomial 44,[94, 91, 8],⟨areaIndex (1,5,7),true,(1042/3125)⟩⟩, .regular ⟨.polynomial 45,[84, 24, 70],⟨areaIndex (2,8,9),true,(281003/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(281003/1000000)⟩, ⟨areaIndex (1,5,7),true,(1042/3125)⟩, ⟨areaIndex (1,3,4),true,(9023/31250)⟩,
   ⟨areaIndex (1,2,5),true,(358983/1000000)⟩, ⟨areaIndex (0,8,9),true,(64877/200000)⟩, ⟨areaIndex (0,5,9),true,(76253/200000)⟩,
   ⟨areaIndex (0,4,9),true,(482883/1000000)⟩, ⟨areaIndex (0,3,5),true,(163969/500000)⟩, ⟨areaIndex (0,1,9),true,(40329/100000)⟩,
   ⟨areaIndex (3,4,7),true,(6421/62500)⟩, ⟨areaIndex (5,6,7),true,(1843/12500)⟩, ⟨areaIndex (1,4,8),true,(15901/50000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[78, 23, 74],⟨areaIndex (3,5,7),true,(333251/1000000)⟩⟩, .regular ⟨.polynomial 47,[79, 23, 73],⟨areaIndex (3,5,9),true,(195197/500000)⟩⟩,
   .regular ⟨.polynomial 48,[77, 16, 76],⟨areaIndex (4,5,7),true,(76903/250000)⟩⟩, .regular ⟨.polynomial 49,[78, 16, 75],⟨areaIndex (4,5,9),true,(383287/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[126],⟨areaIndex (1,2,3),true,(279/1000)⟩⟩, .regular ⟨.polynomial 51,[117],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 52,[89],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[77, 110, 122, 126, 25, 8, 26],⟨areaIndex (5,6,7),true,(202479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[78, 111, 123, 127, 114, 35, 33],⟨areaIndex (6,7,9),true,(118383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[73, 84, 116, 120, 130, 11, 109],⟨areaIndex (1,3,8),true,(63791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[74, 85, 117, 121, 128, 107, 11],⟨areaIndex (1,7,8),true,(192417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[75, 86, 118, 122, 124, 20, 10],⟨areaIndex (3,7,8),true,(1891/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(1891/12500)⟩, ⟨areaIndex (1,7,8),true,(192417/1000000)⟩, ⟨areaIndex (1,3,8),true,(63791/125000)⟩,
   ⟨areaIndex (6,7,9),true,(118383/1000000)⟩, ⟨areaIndex (5,6,7),true,(202479/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(383287/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(76903/250000)⟩, ⟨areaIndex (3,5,9),true,(195197/500000)⟩, ⟨areaIndex (3,5,7),true,(333251/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,0,1, true⟩,[75, 85, 118, 30, 79, 78],⟨areaIndex (0,1,7),false,(412243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[76, 86, 119, 31, 135, 16, 115],⟨areaIndex (1,2,7),true,(7267/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[77, 87, 120, 32, 134, 68],⟨areaIndex (1,5,7),false,(527009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[78, 88, 121, 33, 23, 109],⟨areaIndex (1,7,9),true,(215279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[79, 89, 122, 34, 51, 99, 96],⟨areaIndex (3,4,7),true,(10421/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[80, 90, 123, 35, 23, 13],⟨areaIndex (4,7,9),true,(33987/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[79, 1, 115, 117, 79],⟨areaIndex (1,3,7),false,(59947/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,5, true⟩,[80, 2, 116, 118, 79, 102],⟨areaIndex (3,5,7),false,(543321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[80, 19, 21, 119, 15, 111],⟨areaIndex (2,3,7),true,(1689/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, false⟩,[81, 99, 52, 11, 142, 141],⟨areaIndex (0,1,8),true,(44241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[82, 100, 53, 12, 82],⟨areaIndex (1,5,8),false,(94269/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[83, 101, 54, 13, 18, 114],⟨areaIndex (2,3,8),true,(432891/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(432891/1000000)⟩, ⟨areaIndex (1,5,8),false,(94269/250000)⟩, ⟨areaIndex (0,1,8),true,(44241/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1689/10000)⟩, ⟨areaIndex (3,5,7),false,(543321/1000000)⟩, ⟨areaIndex (1,3,7),false,(59947/250000)⟩,
   ⟨areaIndex (4,7,9),true,(33987/200000)⟩, ⟨areaIndex (3,4,7),true,(10421/100000)⟩, ⟨areaIndex (1,7,9),true,(215279/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(527009/1000000)⟩, ⟨areaIndex (1,2,7),true,(7267/40000)⟩, ⟨areaIndex (0,1,7),false,(412243/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[84, 102, 55, 14, 58, 22],⟨areaIndex (3,8,9),true,(217437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[84, 13, 14, 124, 127, 114, 25],⟨areaIndex (2,7,9),true,(117949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,4,7, true⟩,[83, 101, 57, 37, 123, 23],⟨areaIndex (4,7,8),true,(31631/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[83, 9, 11, 124, 5, 138, 31],⟨areaIndex (0,7,8),true,(71171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,2, false⟩,[13, 20, 121, 124, 31, 14],⟨areaIndex (1,2,6),true,(5963/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[82, 100, 13, 18, 31, 110, 109],⟨areaIndex (3,4,7),true,(119023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[23, 108, 59, 6, 152, 151, 150],⟨areaIndex (0,1,8),true,(634/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,6, false⟩,[24, 109, 60, 7, 146, 74, 140],⟨areaIndex (0,6,8),true,(31177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[25, 110, 61, 8, 25],⟨areaIndex (2,3,8),false,(135391/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 21, 118, 12, 155, 154, 2],⟨areaIndex (0,1,7),true,(898/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[1, 22, 119, 13, 149, 77, 2],⟨areaIndex (0,6,7),true,(129741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[15, 109, 23, 113, 156, 155, 1],⟨areaIndex (0,1,8),true,(229141/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(229141/1000000)⟩, ⟨areaIndex (0,6,7),true,(129741/1000000)⟩, ⟨areaIndex (0,1,7),true,(898/3125)⟩,
   ⟨areaIndex (2,3,8),false,(135391/200000)⟩, ⟨areaIndex (0,6,8),true,(31177/250000)⟩, ⟨areaIndex (0,1,8),true,(634/3125)⟩,
   ⟨areaIndex (3,4,7),true,(119023/1000000)⟩, ⟨areaIndex (1,2,6),true,(5963/62500)⟩, ⟨areaIndex (0,7,8),true,(71171/500000)⟩,
   ⟨areaIndex (4,7,8),true,(31631/250000)⟩, ⟨areaIndex (2,7,9),true,(117949/1000000)⟩, ⟨areaIndex (3,8,9),true,(217437/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,6, false⟩,[16, 110, 24, 114, 79, 145, 1],⟨areaIndex (0,6,8),true,(13521/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[17, 111, 25, 115, 97, 18],⟨areaIndex (1,3,8),false,(342909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[18, 112, 26, 116, 129, 57],⟨areaIndex (2,5,8),true,(20011/125000)⟩⟩, .regular ⟨.polynomial 53,[132, 30],⟨areaIndex (1,5,9),true,(718233/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[159, 155, 11],⟨areaIndex (0,1,2),true,(4397/15625)⟩⟩, .regular ⟨.polynomial 55,[160, 6, 134],⟨areaIndex (0,1,7),true,(315741/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[54, 148, 24],⟨areaIndex (0,4,9),true,(99471/200000)⟩⟩, .regular ⟨.polynomial 57,[15, 149, 114],⟨areaIndex (0,8,9),true,(164171/500000)⟩⟩,
   .regular ⟨.polynomial 58,[143, 141, 14],⟨areaIndex (1,3,4),true,(305023/1000000)⟩⟩, .regular ⟨.polynomial 59,[141, 138, 37],⟨areaIndex (1,5,7),true,(388479/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[35, 30, 117],⟨areaIndex (1,8,9),true,(62587/125000)⟩⟩, .regular ⟨.polynomial 61,[40, 8, 125],⟨areaIndex (2,3,8),false,(81739/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(81739/125000)⟩, ⟨areaIndex (1,8,9),true,(62587/125000)⟩, ⟨areaIndex (1,5,7),true,(388479/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(305023/1000000)⟩, ⟨areaIndex (0,8,9),true,(164171/500000)⟩, ⟨areaIndex (0,4,9),true,(99471/200000)⟩,
   ⟨areaIndex (0,1,7),true,(315741/1000000)⟩, ⟨areaIndex (0,1,2),true,(4397/15625)⟩, ⟨areaIndex (1,5,9),true,(718233/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(20011/125000)⟩, ⟨areaIndex (1,3,8),false,(342909/500000)⟩, ⟨areaIndex (0,6,8),true,(13521/100000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[67, 22, 121],⟨areaIndex (2,5,9),true,(365419/1000000)⟩⟩, .regular ⟨.polynomial 63,[127, 37, 123],⟨areaIndex (3,5,7),true,(1054/3125)⟩⟩,
   .regular ⟨.polynomial 2,[128, 25, 122],⟨areaIndex (3,5,9),true,(403437/1000000)⟩⟩, .regular ⟨.polynomial 64,[126, 24, 125],⟨areaIndex (4,5,7),true,(78131/250000)⟩⟩,
   .regular ⟨.polynomial 65,[11, 145, 171, 38, 39],⟨areaIndex (1,2,6),true,(104469/1000000)⟩⟩, .regular ⟨.polynomial 6,[174, 151, 173, 8, 113],⟨areaIndex (0,1,4),true,(520197/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[115, 39, 154, 151, 152],⟨areaIndex (1,3,7),false,(220091/1000000)⟩⟩, .regular ⟨.polynomial 66,[176, 5, 120, 0, 115],⟨areaIndex (0,3,7),true,(132337/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[51, 5, 156, 145, 49],⟨areaIndex (1,3,9),true,(209611/1000000)⟩⟩, .regular ⟨.polynomial 67,[157, 131, 11, 135, 37],⟨areaIndex (1,5,8),true,(41849/200000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 131, 164, 12, 104],⟨areaIndex (1,7,9),true,(28423/125000)⟩⟩, .regular ⟨.polynomial 17,[71, 132, 165, 7, 105],⟨areaIndex (4,7,9),true,(88301/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(88301/500000)⟩, ⟨areaIndex (1,7,9),true,(28423/125000)⟩, ⟨areaIndex (1,5,8),true,(41849/200000)⟩,
   ⟨areaIndex (1,3,9),true,(209611/1000000)⟩, ⟨areaIndex (0,3,7),true,(132337/1000000)⟩, ⟨areaIndex (1,3,7),false,(220091/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(520197/1000000)⟩, ⟨areaIndex (1,2,6),true,(104469/1000000)⟩, ⟨areaIndex (4,5,7),true,(78131/250000)⟩,
   ⟨areaIndex (3,5,9),true,(403437/1000000)⟩, ⟨areaIndex (3,5,7),true,(1054/3125)⟩, ⟨areaIndex (2,5,9),true,(365419/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[50, 134, 49, 138, 37],⟨areaIndex (3,7,8),true,(173321/1000000)⟩⟩, .regular ⟨.polynomial 70,[51, 133, 14, 139, 38],⟨areaIndex (3,8,9),true,(249353/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 169, 145, 26, 162, 173, 119],⟨areaIndex (0,3,8),true,(151193/1000000)⟩⟩, .regular ⟨.polynomial 26,[137, 58, 148, 163, 24, 162, 25],⟨areaIndex (2,5,7),true,(172631/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[137, 10, 170, 162, 69, 161, 120],⟨areaIndex (0,5,7),true,(204581/1000000)⟩⟩, .regular ⟨.polynomial 28,[136, 11, 21, 162, 171, 76, 121],⟨areaIndex (0,7,8),true,(9349/62500)⟩⟩,
   .regular ⟨.polynomial 29,[139, 185, 172, 162, 71, 159, 112],⟨areaIndex (1,6,9),true,(183163/1000000)⟩⟩, .regular ⟨.polynomial 30,[61, 0, 176, 169, 182, 27, 133],⟨areaIndex (2,5,6),true,(103563/500000)⟩⟩,
   .regular ⟨.polynomial 71,[189, 19, 75, 170, 135, 118, 128],⟨areaIndex (0,2,9),true,(119747/500000)⟩⟩, .regular ⟨.polynomial 72,[15, 19, 166, 76, 27, 152, 129],⟨areaIndex (0,4,7),true,(240017/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 148, 4, 153, 181, 20, 135],⟨areaIndex (4,7,8),true,(8913/62500)⟩⟩, .regular ⟨.polynomial 32,[182, 20, 27, 154, 28, 149, 136],⟨areaIndex (4,8,9),true,(120573/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(120573/500000)⟩, ⟨areaIndex (4,7,8),true,(8913/62500)⟩, ⟨areaIndex (0,4,7),true,(240017/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(119747/500000)⟩, ⟨areaIndex (2,5,6),true,(103563/500000)⟩, ⟨areaIndex (1,6,9),true,(183163/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(9349/62500)⟩, ⟨areaIndex (0,5,7),true,(204581/1000000)⟩, ⟨areaIndex (2,5,7),true,(172631/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(151193/1000000)⟩, ⟨areaIndex (3,8,9),true,(249353/1000000)⟩, ⟨areaIndex (3,7,8),true,(173321/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[193, 20, 79, 169, 192, 42, 132],⟨areaIndex (0,4,7),true,(2109/8000)⟩⟩, .regular ⟨.polynomial 36,[28, 147, 170, 151, 172, 148, 50],⟨areaIndex (3,4,7),true,(121103/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[191, 148, 81, 159, 68, 13, 67],⟨areaIndex (0,7,8),true,(157929/1000000)⟩⟩, .regular ⟨.polynomial 74,[194, 190, 22],⟨areaIndex (0,1,2),true,(290469/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 183, 154],⟨areaIndex (0,3,5),true,(337193/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 183, 17],⟨areaIndex (0,4,9),true,(533227/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 184, 151],⟨areaIndex (0,5,9),true,(390581/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 185, 150],⟨areaIndex (0,8,9),true,(343929/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 176, 12],⟨areaIndex (1,2,5),true,(80919/200000)⟩⟩, .regular ⟨.polynomial 43,[180, 178, 7],⟨areaIndex (1,3,4),true,(307103/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[142, 181, 36],⟨areaIndex (3,5,7),false,(19957/40000)⟩⟩, .regular ⟨.polynomial 76,[19, 57, 156],⟨areaIndex (2,5,9),true,(19179/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(19179/50000)⟩, ⟨areaIndex (3,5,7),false,(19957/40000)⟩, ⟨areaIndex (1,3,4),true,(307103/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(80919/200000)⟩, ⟨areaIndex (0,8,9),true,(343929/1000000)⟩, ⟨areaIndex (0,5,9),true,(390581/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(533227/1000000)⟩, ⟨areaIndex (0,3,5),true,(337193/1000000)⟩, ⟨areaIndex (0,1,2),true,(290469/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(157929/1000000)⟩, ⟨areaIndex (3,4,7),true,(121103/1000000)⟩, ⟨areaIndex (0,4,7),true,(2109/8000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[162, 23, 158],⟨areaIndex (3,5,7),true,(359321/1000000)⟩⟩, .regular ⟨.polynomial 47,[163, 23, 157],⟨areaIndex (3,5,9),true,(435353/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[161, 15, 160],⟨areaIndex (4,5,7),true,(10269/31250)⟩⟩, .regular ⟨.polynomial 49,[162, 15, 159],⟨areaIndex (4,5,9),true,(213573/500000)⟩⟩,
   .regular ⟨.polynomial 50,[12],⟨areaIndex (1,2,3),true,(290469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[159, 36, 204, 208, 24, 43, 25],⟨areaIndex (5,6,7),true,(1821/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,9, true⟩,[160, 37, 205, 209, 11, 50, 6],⟨areaIndex (5,6,9),true,(229203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[78, 184, 56, 210, 15, 77],⟨areaIndex (1,2,6),true,(106513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[156, 167, 199, 203, 213, 10, 192],⟨areaIndex (1,3,8),true,(520131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[157, 168, 200, 204, 51, 190, 47],⟨areaIndex (1,7,8),true,(106907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[158, 169, 201, 205, 38, 20, 9],⟨areaIndex (3,7,8),true,(89629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[158, 168, 201, 30, 19, 14, 197],⟨areaIndex (1,2,7),true,(96437/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96437/500000)⟩, ⟨areaIndex (3,7,8),true,(89629/500000)⟩, ⟨areaIndex (1,7,8),true,(106907/500000)⟩,
   ⟨areaIndex (1,3,8),true,(520131/1000000)⟩, ⟨areaIndex (1,2,6),true,(106513/1000000)⟩, ⟨areaIndex (5,6,9),true,(229203/500000)⟩,
   ⟨areaIndex (5,6,7),true,(1821/8000)⟩, ⟨areaIndex (1,2,3),true,(290469/1000000)⟩, ⟨areaIndex (4,5,9),true,(213573/500000)⟩,
   ⟨areaIndex (4,5,7),true,(10269/31250)⟩, ⟨areaIndex (3,5,9),true,(435353/1000000)⟩, ⟨areaIndex (3,5,7),true,(359321/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[159, 169, 202, 31, 27, 12],⟨areaIndex (2,7,9),true,(61121/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[160, 170, 203, 32, 19, 9],⟨areaIndex (4,7,9),true,(188417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[158, 13, 52, 197, 9, 189],⟨areaIndex (2,3,7),true,(180523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[159, 177, 41, 6, 159],⟨areaIndex (1,5,8),false,(367273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[160, 178, 42, 7, 43, 14],⟨areaIndex (3,8,9),true,(5017/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[157, 3, 42, 198, 65, 212, 21],⟨areaIndex (0,7,8),true,(160543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[155, 173, 43, 8, 20, 183, 182],⟨areaIndex (3,4,7),true,(24293/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,6, false⟩,[55, 8, 188, 4, 218, 146, 66],⟨areaIndex (0,6,7),true,(67249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[21, 178, 9, 182, 225, 224, 62],⟨areaIndex (0,1,8),true,(49309/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[22, 179, 10, 183, 28, 40],⟨areaIndex (0,5,8),true,(100987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[23, 180, 11, 184, 166, 51],⟨areaIndex (1,3,8),false,(655933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[24, 181, 12, 185, 207, 61],⟨areaIndex (1,5,8),true,(28483/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(28483/125000)⟩, ⟨areaIndex (1,3,8),false,(655933/1000000)⟩, ⟨areaIndex (0,5,8),true,(100987/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(49309/200000)⟩, ⟨areaIndex (0,6,7),true,(67249/500000)⟩, ⟨areaIndex (3,4,7),true,(24293/200000)⟩,
   ⟨areaIndex (0,7,8),true,(160543/1000000)⟩, ⟨areaIndex (3,8,9),true,(5017/20000)⟩, ⟨areaIndex (1,5,8),false,(367273/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(180523/1000000)⟩, ⟨areaIndex (4,7,9),true,(188417/1000000)⟩, ⟨areaIndex (2,7,9),true,(61121/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[25, 182, 13, 186, 199, 44],⟨areaIndex (2,5,8),true,(177719/1000000)⟩⟩, .regular ⟨.polynomial 54,[228, 224, 17],⟨areaIndex (0,1,2),true,(292513/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[229, 6, 203],⟨areaIndex (0,1,7),true,(160249/500000)⟩⟩, .regular ⟨.polynomial 77,[48, 5, 189],⟨areaIndex (0,3,5),true,(17259/50000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 218, 14],⟨areaIndex (0,4,9),true,(272521/500000)⟩⟩, .regular ⟨.polynomial 57,[11, 219, 184],⟨areaIndex (0,8,9),true,(346543/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[18, 211, 202],⟨areaIndex (1,2,4),true,(189437/500000)⟩⟩, .regular ⟨.polynomial 58,[214, 212, 12],⟨areaIndex (1,3,4),true,(61493/200000)⟩⟩,
   .regular ⟨.polynomial 79,[23, 8, 194],⟨areaIndex (1,3,5),true,(168199/200000)⟩⟩, .regular ⟨.polynomial 59,[213, 210, 27],⟨areaIndex (1,5,7),true,(3309/8000)⟩⟩,
   .regular ⟨.polynomial 80,[214, 51, 27],⟨areaIndex (1,5,9),true,(734569/1000000)⟩⟩, .regular ⟨.polynomial 61,[112, 10, 197],⟨areaIndex (2,3,8),false,(636281/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(636281/1000000)⟩, ⟨areaIndex (1,5,9),true,(734569/1000000)⟩, ⟨areaIndex (1,5,7),true,(3309/8000)⟩,
   ⟨areaIndex (1,3,5),true,(168199/200000)⟩, ⟨areaIndex (1,3,4),true,(61493/200000)⟩, ⟨areaIndex (1,2,4),true,(189437/500000)⟩,
   ⟨areaIndex (0,8,9),true,(346543/1000000)⟩, ⟨areaIndex (0,4,9),true,(272521/500000)⟩, ⟨areaIndex (0,3,5),true,(17259/50000)⟩,
   ⟨areaIndex (0,1,7),true,(160249/500000)⟩, ⟨areaIndex (0,1,2),true,(292513/1000000)⟩, ⟨areaIndex (2,5,8),true,(177719/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[56, 23, 193],⟨areaIndex (2,5,9),true,(387873/1000000)⟩⟩, .regular ⟨.polynomial 63,[199, 26, 195],⟨areaIndex (3,5,7),true,(182629/500000)⟩⟩,
   .regular ⟨.polynomial 2,[200, 21, 194],⟨areaIndex (3,5,9),true,(8737/20000)⟩⟩, .regular ⟨.polynomial 65,[13, 216, 242, 27, 110],⟨areaIndex (1,2,6),true,(219/2000)⟩⟩,
   .regular ⟨.polynomial 6,[245, 222, 244, 8, 184],⟨areaIndex (0,1,4),true,(520429/1000000)⟩⟩, .regular ⟨.polynomial 8,[186, 110, 8, 222, 223],⟨areaIndex (1,3,7),false,(219149/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[247, 209, 14, 10, 186],⟨areaIndex (0,3,4),true,(43521/250000)⟩⟩, .regular ⟨.polynomial 66,[248, 5, 192, 1, 187],⟨areaIndex (0,3,7),true,(152597/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[12, 6, 227, 211, 188],⟨areaIndex (3,4,7),true,(12337/100000)⟩⟩, .regular ⟨.polynomial 82,[17, 203, 64, 207, 46],⟨areaIndex (0,5,8),true,(4099/40000)⟩⟩,
   .regular ⟨.polynomial 67,[13, 204, 12, 208, 47],⟨areaIndex (1,5,8),true,(116931/500000)⟩⟩, .regular ⟨.polynomial 68,[20, 204, 237, 13, 177],⟨areaIndex (1,7,9),true,(237039/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(237039/1000000)⟩, ⟨areaIndex (1,5,8),true,(116931/500000)⟩, ⟨areaIndex (0,5,8),true,(4099/40000)⟩,
   ⟨areaIndex (3,4,7),true,(12337/100000)⟩, ⟨areaIndex (0,3,7),true,(152597/1000000)⟩, ⟨areaIndex (0,3,4),true,(43521/250000)⟩,
   ⟨areaIndex (1,3,7),false,(219149/1000000)⟩, ⟨areaIndex (0,1,4),true,(520429/1000000)⟩, ⟨areaIndex (1,2,6),true,(219/2000)⟩,
   ⟨areaIndex (3,5,9),true,(8737/20000)⟩, ⟨areaIndex (3,5,7),true,(182629/500000)⟩, ⟨areaIndex (2,5,9),true,(387873/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[59, 205, 238, 45, 178],⟨areaIndex (4,7,9),true,(7649/40000)⟩⟩, .regular ⟨.polynomial 22,[11, 244, 207, 6, 211, 60, 197],⟨areaIndex (3,7,8),true,(93599/500000)⟩⟩,
   .regular ⟨.polynomial 23,[212, 21, 206, 7, 11, 245, 198],⟨areaIndex (3,8,9),true,(269497/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 254, 16, 250, 237, 244, 197],⟨areaIndex (0,6,9),true,(6767/40000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 6, 219, 31, 19, 247, 193],⟨areaIndex (0,3,8),true,(1261/8000)⟩⟩, .regular ⟨.polynomial 26,[211, 48, 222, 20, 28, 236, 30],⟨areaIndex (2,5,7),true,(185619/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[211, 13, 244, 236, 59, 235, 194],⟨areaIndex (0,5,7),true,(41161/200000)⟩⟩, .regular ⟨.polynomial 29,[212, 258, 245, 235, 60, 232, 185],⟨areaIndex (1,6,9),true,(186171/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[134, 0, 249, 242, 255, 21, 206],⟨areaIndex (2,5,6),true,(210987/1000000)⟩⟩, .regular ⟨.polynomial 31,[68, 219, 39, 224, 252, 19, 206],⟨areaIndex (4,7,8),true,(154879/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[253, 19, 28, 225, 29, 220, 207],⟨areaIndex (4,8,9),true,(65157/250000)⟩⟩, .regular ⟨.polynomial 33,[264, 56, 31, 240, 263, 14, 203],⟨areaIndex (0,4,7),true,(138529/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(138529/500000)⟩, ⟨areaIndex (4,8,9),true,(65157/250000)⟩, ⟨areaIndex (4,7,8),true,(154879/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(210987/1000000)⟩, ⟨areaIndex (1,6,9),true,(186171/1000000)⟩, ⟨areaIndex (0,5,7),true,(41161/200000)⟩,
   ⟨areaIndex (2,5,7),true,(185619/1000000)⟩, ⟨areaIndex (0,3,8),true,(1261/8000)⟩, ⟨areaIndex (0,6,9),true,(6767/40000)⟩,
   ⟨areaIndex (3,8,9),true,(269497/1000000)⟩, ⟨areaIndex (3,7,8),true,(93599/500000)⟩, ⟨areaIndex (4,7,9),true,(7649/40000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[28, 218, 241, 222, 243, 219, 44],⟨areaIndex (3,4,7),true,(62477/500000)⟩⟩, .regular ⟨.polynomial 73,[262, 219, 33, 230, 139, 11, 138],⟨areaIndex (0,7,8),true,(81983/500000)⟩⟩,
   .regular ⟨.polynomial 74,[265, 261, 22],⟨areaIndex (0,1,2),true,(591/2000)⟩⟩, .regular ⟨.polynomial 37,[266, 11, 7],⟨areaIndex (0,1,9),true,(224173/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 18, 226],⟨areaIndex (0,3,5),true,(3531/10000)⟩⟩, .regular ⟨.polynomial 83,[260, 19, 224],⟨areaIndex (0,4,5),true,(11539/40000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 256, 17],⟨areaIndex (0,4,9),true,(561283/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 257, 224],⟨areaIndex (0,5,9),true,(78361/200000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 258, 223],⟨areaIndex (0,8,9),true,(174983/500000)⟩⟩, .regular ⟨.polynomial 42,[29, 249, 12],⟨areaIndex (1,2,5),true,(413487/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[253, 251, 9],⟨areaIndex (1,3,4),true,(155477/500000)⟩⟩, .regular ⟨.polynomial 75,[254, 37, 33],⟨areaIndex (1,3,5),true,(871883/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(871883/1000000)⟩, ⟨areaIndex (1,3,4),true,(155477/500000)⟩, ⟨areaIndex (1,2,5),true,(413487/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(174983/500000)⟩, ⟨areaIndex (0,5,9),true,(78361/200000)⟩, ⟨areaIndex (0,4,9),true,(561283/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(11539/40000)⟩, ⟨areaIndex (0,3,5),true,(3531/10000)⟩, ⟨areaIndex (0,1,9),true,(224173/500000)⟩,
   ⟨areaIndex (0,1,2),true,(591/2000)⟩, ⟨areaIndex (0,7,8),true,(81983/500000)⟩, ⟨areaIndex (3,4,7),true,(62477/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 75,[216, 255, 38],⟨areaIndex (3,5,7),false,(473779/1000000)⟩⟩, .regular ⟨.polynomial 46,[235, 23, 231],⟨areaIndex (3,5,7),true,(186599/500000)⟩⟩,
   .regular ⟨.polynomial 47,[236, 23, 230],⟨areaIndex (3,5,9),true,(455497/1000000)⟩⟩, .regular ⟨.polynomial 48,[234, 17, 233],⟨areaIndex (4,5,7),true,(340879/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[235, 17, 232],⟨areaIndex (4,5,9),true,(111657/250000)⟩⟩, .regular ⟨.polynomial 50,[14],⟨areaIndex (1,2,3),true,(591/2000)⟩⟩,
   .regular ⟨.polynomial 51,[12],⟨areaIndex (0,2,5),true,(11539/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[233, 39, 278, 282, 24, 45, 25],⟨areaIndex (5,6,7),true,(240621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[151, 257, 60, 283, 17, 68],⟨areaIndex (1,2,6),true,(55087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[229, 240, 35, 276, 18, 50, 11],⟨areaIndex (1,2,8),true,(43053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[230, 241, 36, 277, 287, 11, 10],⟨areaIndex (1,3,8),true,(265513/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[231, 242, 37, 278, 56, 264, 49],⟨areaIndex (1,7,8),true,(110393/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(110393/500000)⟩, ⟨areaIndex (1,3,8),true,(265513/500000)⟩, ⟨areaIndex (1,2,8),true,(43053/125000)⟩,
   ⟨areaIndex (1,2,6),true,(55087/500000)⟩, ⟨areaIndex (5,6,7),true,(240621/1000000)⟩, ⟨areaIndex (0,2,5),true,(11539/40000)⟩,
   ⟨areaIndex (1,2,3),true,(591/2000)⟩, ⟨areaIndex (4,5,9),true,(111657/250000)⟩, ⟨areaIndex (4,5,7),true,(340879/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(455497/1000000)⟩, ⟨areaIndex (3,5,7),true,(186599/500000)⟩, ⟨areaIndex (3,5,7),false,(473779/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[232, 243, 38, 279, 40, 23, 10],⟨areaIndex (3,7,8),true,(23659/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[232, 242, 275, 30, 22, 15, 271],⟨areaIndex (1,2,7),true,(39121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[233, 243, 276, 31, 19, 9],⟨areaIndex (4,7,9),true,(12359/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,3, true⟩,[231, 13, 53, 270, 231],⟨areaIndex (1,3,7),false,(193581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[232, 14, 54, 271, 232],⟨areaIndex (1,5,7),false,(257103/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[233, 15, 55, 272, 11, 264],⟨areaIndex (2,3,7),true,(186549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[234, 16, 56, 273, 19, 257],⟨areaIndex (3,4,7),true,(31797/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[235, 253, 44, 8, 235],⟨areaIndex (1,5,8),false,(178189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[232, 5, 44, 273, 71, 287, 23],⟨areaIndex (0,7,8),true,(167813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[170, 19, 39, 3, 170],⟨areaIndex (2,3,7),false,(348183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[58, 9, 263, 4, 31, 299, 73],⟨areaIndex (0,1,7),true,(81627/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[22, 253, 10, 257, 300, 299, 0],⟨areaIndex (0,1,8),true,(32101/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(32101/125000)⟩, ⟨areaIndex (0,1,7),true,(81627/250000)⟩, ⟨areaIndex (2,3,7),false,(348183/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(167813/1000000)⟩, ⟨areaIndex (1,5,8),false,(178189/500000)⟩, ⟨areaIndex (3,4,7),true,(31797/250000)⟩,
   ⟨areaIndex (2,3,7),true,(186549/1000000)⟩, ⟨areaIndex (1,5,7),false,(257103/500000)⟩, ⟨areaIndex (1,3,7),false,(193581/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12359/62500)⟩, ⟨areaIndex (1,2,7),true,(39121/200000)⟩, ⟨areaIndex (3,7,8),true,(23659/125000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[23, 254, 11, 258, 31, 41],⟨areaIndex (0,5,8),true,(109709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[24, 255, 12, 259, 241, 9],⟨areaIndex (1,3,8),false,(158377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[25, 256, 13, 260, 27, 239, 279],⟨areaIndex (1,4,8),false,(43187/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[26, 257, 14, 261, 282, 10],⟨areaIndex (1,7,8),false,(919/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[27, 258, 15, 262, 177, 6],⟨areaIndex (2,3,8),false,(619269/1000000)⟩⟩, .regular ⟨.polynomial 54,[304, 300, 20],⟨areaIndex (0,1,2),true,(148087/500000)⟩⟩,
   .regular ⟨.polynomial 77,[49, 5, 264],⟨areaIndex (0,3,5),true,(180167/500000)⟩⟩, .regular ⟨.polynomial 56,[43, 293, 16],⟨areaIndex (0,4,9),true,(283901/500000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 294, 259],⟨areaIndex (0,8,9),true,(353813/1000000)⟩⟩, .regular ⟨.polynomial 78,[19, 286, 277],⟨areaIndex (1,2,4),true,(76321/200000)⟩⟩,
   .regular ⟨.polynomial 58,[289, 287, 15],⟨areaIndex (1,3,4),true,(78297/250000)⟩⟩, .regular ⟨.polynomial 1,[290, 73, 33],⟨areaIndex (1,3,5),true,(879823/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(879823/1000000)⟩, ⟨areaIndex (1,3,4),true,(78297/250000)⟩, ⟨areaIndex (1,2,4),true,(76321/200000)⟩,
   ⟨areaIndex (0,8,9),true,(353813/1000000)⟩, ⟨areaIndex (0,4,9),true,(283901/500000)⟩, ⟨areaIndex (0,3,5),true,(180167/500000)⟩,
   ⟨areaIndex (0,1,2),true,(148087/500000)⟩, ⟨areaIndex (2,3,8),false,(619269/1000000)⟩, ⟨areaIndex (1,7,8),false,(919/3125)⟩,
   ⟨areaIndex (1,4,8),false,(43187/100000)⟩, ⟨areaIndex (1,3,8),false,(158377/250000)⟩, ⟨areaIndex (0,5,8),true,(109709/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 59,[288, 285, 28],⟨areaIndex (1,5,7),true,(426621/1000000)⟩⟩, .regular ⟨.polynomial 84,[0, 61, 266],⟨areaIndex (1,5,9),true,(37833/50000)⟩⟩,
   .regular ⟨.polynomial 63,[272, 25, 268],⟨areaIndex (3,5,7),true,(46909/125000)⟩⟩, .regular ⟨.polynomial 65,[9, 288, 314, 25, 182],⟨areaIndex (1,2,6),true,(55471/500000)⟩⟩,
   .regular ⟨.polynomial 6,[317, 294, 316, 5, 256],⟨areaIndex (0,1,4),true,(520971/1000000)⟩⟩, .regular ⟨.polynomial 66,[318, 2, 262, 25, 257],⟨areaIndex (0,3,7),true,(10753/62500)⟩⟩,
   .regular ⟨.polynomial 82,[11, 272, 59, 276, 41],⟨areaIndex (0,5,8),true,(111129/1000000)⟩⟩, .regular ⟨.polynomial 67,[7, 273, 6, 277, 42],⟨areaIndex (1,5,8),true,(256447/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 273, 306, 7, 246],⟨areaIndex (1,7,9),true,(30397/125000)⟩⟩, .regular ⟨.polynomial 17,[57, 274, 307, 41, 247],⟨areaIndex (4,7,9),true,(49881/250000)⟩⟩,
   .regular ⟨.polynomial 85,[32, 273, 1, 287, 18],⟨areaIndex (2,7,9),true,(3469/25000)⟩⟩, .regular ⟨.polynomial 86,[302, 43, 300, 8, 30],⟨areaIndex (3,4,7),true,(32381/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(32381/250000)⟩, ⟨areaIndex (2,7,9),true,(3469/25000)⟩, ⟨areaIndex (4,7,9),true,(49881/250000)⟩,
   ⟨areaIndex (1,7,9),true,(30397/125000)⟩, ⟨areaIndex (1,5,8),true,(256447/1000000)⟩, ⟨areaIndex (0,5,8),true,(111129/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(10753/62500)⟩, ⟨areaIndex (0,1,4),true,(520971/1000000)⟩, ⟨areaIndex (1,2,6),true,(55471/500000)⟩,
   ⟨areaIndex (3,5,7),true,(46909/125000)⟩, ⟨areaIndex (1,5,9),true,(37833/50000)⟩, ⟨areaIndex (1,5,7),true,(426621/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 87,[24, 285, 315, 37, 21],⟨areaIndex (0,3,8),true,(84827/500000)⟩⟩, .regular ⟨.polynomial 88,[39, 279, 5, 290, 21],⟨areaIndex (2,5,8),true,(190019/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[39, 280, 38, 284, 30],⟨areaIndex (3,7,8),true,(6131/31250)⟩⟩, .regular ⟨.polynomial 26,[281, 45, 292, 15, 1, 306, 25],⟨areaIndex (2,5,7),true,(100217/500000)⟩⟩,
   .regular ⟨.polynomial 27,[281, 11, 314, 306, 56, 305, 264],⟨areaIndex (0,5,7),true,(12877/62500)⟩⟩, .regular ⟨.polynomial 29,[282, 328, 315, 305, 57, 302, 255],⟨areaIndex (1,6,9),true,(93283/500000)⟩⟩,
   .regular ⟨.polynomial 30,[47, 0, 319, 312, 325, 16, 276],⟨areaIndex (2,5,6),true,(217423/1000000)⟩⟩, .regular ⟨.polynomial 31,[67, 289, 34, 294, 322, 16, 276],⟨areaIndex (4,7,8),true,(32181/200000)⟩⟩,
   .regular ⟨.polynomial 32,[323, 53, 23, 295, 24, 290, 277],⟨areaIndex (4,8,9),true,(135089/500000)⟩⟩, .regular ⟨.polynomial 33,[334, 53, 26, 310, 333, 9, 273],⟨areaIndex (0,4,7),true,(143883/500000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 288, 311, 292, 313, 289, 38],⟨areaIndex (3,4,7),true,(130267/1000000)⟩⟩, .regular ⟨.polynomial 89,[29, 286, 317, 38, 67, 300, 31],⟨areaIndex (0,2,9),true,(72129/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(72129/250000)⟩, ⟨areaIndex (3,4,7),true,(130267/1000000)⟩, ⟨areaIndex (0,4,7),true,(143883/500000)⟩,
   ⟨areaIndex (4,8,9),true,(135089/500000)⟩, ⟨areaIndex (4,7,8),true,(32181/200000)⟩, ⟨areaIndex (2,5,6),true,(217423/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(93283/500000)⟩, ⟨areaIndex (0,5,7),true,(12877/62500)⟩, ⟨areaIndex (2,5,7),true,(100217/500000)⟩,
   ⟨areaIndex (3,7,8),true,(6131/31250)⟩, ⟨areaIndex (2,5,8),true,(190019/1000000)⟩, ⟨areaIndex (0,3,8),true,(84827/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 73,[333, 290, 29, 301, 53, 9, 209],⟨areaIndex (0,7,8),true,(5323/31250)⟩⟩, .regular ⟨.polynomial 74,[336, 332, 21],⟨areaIndex (0,1,2),true,(148471/500000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 19, 296],⟨areaIndex (0,3,5),true,(373783/1000000)⟩⟩, .regular ⟨.polynomial 83,[330, 20, 294],⟨areaIndex (0,4,5),true,(297129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 326, 18],⟨areaIndex (0,4,9),true,(58029/100000)⟩⟩, .regular ⟨.polynomial 41,[4, 327, 292],⟨areaIndex (0,8,9),true,(22271/62500)⟩⟩,
   .regular ⟨.polynomial 42,[26, 318, 11],⟨areaIndex (1,2,5),true,(84273/200000)⟩⟩, .regular ⟨.polynomial 43,[322, 320, 8],⟨areaIndex (1,3,4),true,(316267/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[323, 31, 29],⟨areaIndex (1,3,5),true,(894893/1000000)⟩⟩, .regular ⟨.polynomial 75,[285, 324, 32],⟨areaIndex (3,5,7),false,(460783/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[18, 23, 299],⟨areaIndex (2,5,9),true,(216097/500000)⟩⟩, .regular ⟨.polynomial 46,[305, 20, 301],⟨areaIndex (3,5,7),true,(23887/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(23887/62500)⟩, ⟨areaIndex (2,5,9),true,(216097/500000)⟩, ⟨areaIndex (3,5,7),false,(460783/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(894893/1000000)⟩, ⟨areaIndex (1,3,4),true,(316267/1000000)⟩, ⟨areaIndex (1,2,5),true,(84273/200000)⟩,
   ⟨areaIndex (0,8,9),true,(22271/62500)⟩, ⟨areaIndex (0,4,9),true,(58029/100000)⟩, ⟨areaIndex (0,4,5),true,(297129/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(373783/1000000)⟩, ⟨areaIndex (0,1,2),true,(148471/500000)⟩, ⟨areaIndex (0,7,8),true,(5323/31250)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[303, 16, 302],⟨areaIndex (4,5,7),true,(69381/200000)⟩⟩, .regular ⟨.polynomial 49,[304, 16, 301],⟨areaIndex (4,5,9),true,(228089/500000)⟩⟩,
   .regular ⟨.polynomial 50,[12],⟨areaIndex (1,2,3),true,(148471/500000)⟩⟩, .regular ⟨.polynomial 51,[11],⟨areaIndex (0,2,5),true,(297129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[302, 36, 347, 351, 23, 39, 24],⟨areaIndex (5,6,7),true,(50261/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[297, 308, 34, 344, 15, 43, 10],⟨areaIndex (1,2,8),true,(174767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[298, 309, 35, 345, 355, 10, 9],⟨areaIndex (1,3,8),true,(269613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[299, 310, 36, 346, 56, 332, 42],⟨areaIndex (1,7,8),true,(3519/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[300, 311, 37, 347, 38, 21, 8],⟨areaIndex (3,7,8),true,(198739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[300, 310, 343, 28, 19, 14, 339],⟨areaIndex (1,2,7),true,(98717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[301, 311, 344, 29, 22, 11],⟨areaIndex (2,7,9),true,(141397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[302, 312, 345, 30, 18, 9],⟨areaIndex (4,7,9),true,(101673/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(101673/500000)⟩, ⟨areaIndex (2,7,9),true,(141397/1000000)⟩, ⟨areaIndex (1,2,7),true,(98717/500000)⟩,
   ⟨areaIndex (3,7,8),true,(198739/1000000)⟩, ⟨areaIndex (1,7,8),true,(3519/15625)⟩, ⟨areaIndex (1,3,8),true,(269613/500000)⟩,
   ⟨areaIndex (1,2,8),true,(174767/500000)⟩, ⟨areaIndex (5,6,7),true,(50261/200000)⟩, ⟨areaIndex (0,2,5),true,(297129/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(148471/500000)⟩, ⟨areaIndex (4,5,9),true,(228089/500000)⟩, ⟨areaIndex (4,5,7),true,(69381/200000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,3, true⟩,[300, 12, 47, 339, 300],⟨areaIndex (1,3,7),false,(171591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[301, 13, 48, 340, 301],⟨areaIndex (1,5,7),false,(126303/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[302, 14, 49, 341, 11, 333],⟨areaIndex (2,3,7),true,(94911/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[303, 321, 43, 8, 303],⟨areaIndex (1,5,8),false,(174089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[300, 4, 43, 341, 64, 355, 22],⟨areaIndex (0,7,8),true,(172693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,2, false⟩,[3, 12, 338, 341, 22, 7],⟨areaIndex (1,2,6),true,(113909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[239, 18, 38, 3, 239],⟨areaIndex (2,3,7),false,(162187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[62, 10, 332, 4, 29, 368, 67],⟨areaIndex (0,1,7),true,(20959/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[63, 11, 333, 5, 16, 29, 49],⟨areaIndex (0,5,7),true,(42053/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[23, 323, 12, 327, 370, 369, 1],⟨areaIndex (0,1,8),true,(65803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[24, 324, 13, 328, 31, 1],⟨areaIndex (0,5,8),true,(58939/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[25, 325, 14, 329, 311, 10],⟨areaIndex (1,3,8),false,(309643/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(309643/500000)⟩, ⟨areaIndex (0,5,8),true,(58939/500000)⟩, ⟨areaIndex (0,1,8),true,(65803/250000)⟩,
   ⟨areaIndex (0,5,7),true,(42053/200000)⟩, ⟨areaIndex (0,1,7),true,(20959/62500)⟩, ⟨areaIndex (2,3,7),false,(162187/500000)⟩,
   ⟨areaIndex (1,2,6),true,(113909/1000000)⟩, ⟨areaIndex (0,7,8),true,(172693/1000000)⟩, ⟨areaIndex (1,5,8),false,(174089/500000)⟩,
   ⟨areaIndex (2,3,7),true,(94911/500000)⟩, ⟨areaIndex (1,5,7),false,(126303/250000)⟩, ⟨areaIndex (1,3,7),false,(171591/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[26, 326, 15, 330, 28, 309, 349],⟨areaIndex (1,4,8),false,(419243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[27, 327, 16, 331, 352, 11],⟨areaIndex (1,7,8),false,(70627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[28, 328, 17, 332, 247, 7],⟨areaIndex (2,3,8),false,(606349/1000000)⟩⟩, .regular ⟨.polynomial 77,[50, 4, 333],⟨areaIndex (0,3,5),true,(95133/250000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 362, 329],⟨areaIndex (0,5,9),true,(79253/200000)⟩⟩, .regular ⟨.polynomial 78,[19, 354, 345],⟨areaIndex (1,2,4),true,(191717/500000)⟩⟩,
   .regular ⟨.polynomial 90,[12, 354, 47],⟨areaIndex (1,2,5),true,(106083/250000)⟩⟩, .regular ⟨.polynomial 1,[358, 66, 31],⟨areaIndex (1,3,5),true,(901813/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[356, 353, 27],⟨areaIndex (1,5,7),true,(87461/200000)⟩⟩, .regular ⟨.polynomial 84,[0, 60, 334],⟨areaIndex (1,5,9),true,(773481/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[54, 23, 335],⟨areaIndex (2,5,9),true,(434831/1000000)⟩⟩, .regular ⟨.polynomial 63,[341, 26, 337],⟨areaIndex (3,5,7),true,(384739/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(384739/1000000)⟩, ⟨areaIndex (2,5,9),true,(434831/1000000)⟩, ⟨areaIndex (1,5,9),true,(773481/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(87461/200000)⟩, ⟨areaIndex (1,3,5),true,(901813/1000000)⟩, ⟨areaIndex (1,2,5),true,(106083/250000)⟩,
   ⟨areaIndex (1,2,4),true,(191717/500000)⟩, ⟨areaIndex (0,5,9),true,(79253/200000)⟩, ⟨areaIndex (0,3,5),true,(95133/250000)⟩,
   ⟨areaIndex (2,3,8),false,(606349/1000000)⟩, ⟨areaIndex (1,7,8),false,(70627/250000)⟩, ⟨areaIndex (1,4,8),false,(419243/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 91,[5, 357, 26, 360, 22],⟨areaIndex (1,2,6),true,(22891/200000)⟩⟩, .regular ⟨.polynomial 66,[386, 1, 330, 24, 325],⟨areaIndex (0,3,7),true,(189381/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[35, 2, 365, 357, 326],⟨areaIndex (2,3,7),true,(95297/500000)⟩⟩, .regular ⟨.polynomial 82,[11, 341, 18, 345, 41],⟨areaIndex (0,5,8),true,(2981/25000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 342, 7, 346, 42],⟨areaIndex (1,5,8),true,(135137/500000)⟩⟩, .regular ⟨.polynomial 68,[21, 342, 375, 8, 315],⟨areaIndex (1,7,9),true,(249479/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[369, 41, 367, 6, 28],⟨areaIndex (3,4,7),true,(134681/1000000)⟩⟩, .regular ⟨.polynomial 87,[21, 352, 382, 36, 18],⟨areaIndex (0,3,8),true,(178003/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[38, 346, 3, 357, 18],⟨areaIndex (2,5,8),true,(204037/1000000)⟩⟩, .regular ⟨.polynomial 69,[38, 347, 37, 351, 29],⟨areaIndex (3,7,8),true,(102093/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 393, 12, 389, 376, 383, 336],⟨areaIndex (0,6,9),true,(181127/1000000)⟩⟩, .regular ⟨.polynomial 26,[349, 44, 360, 15, 2, 374, 23],⟨areaIndex (2,5,7),true,(210661/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(210661/1000000)⟩, ⟨areaIndex (0,6,9),true,(181127/1000000)⟩, ⟨areaIndex (3,7,8),true,(102093/500000)⟩,
   ⟨areaIndex (2,5,8),true,(204037/1000000)⟩, ⟨areaIndex (0,3,8),true,(178003/1000000)⟩, ⟨areaIndex (3,4,7),true,(134681/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(249479/1000000)⟩, ⟨areaIndex (1,5,8),true,(135137/500000)⟩, ⟨areaIndex (0,5,8),true,(2981/25000)⟩,
   ⟨areaIndex (2,3,7),true,(95297/500000)⟩, ⟨areaIndex (0,3,7),true,(189381/1000000)⟩, ⟨areaIndex (1,2,6),true,(22891/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[349, 395, 382, 372, 19, 369, 322],⟨areaIndex (1,6,9),true,(94003/500000)⟩⟩, .regular ⟨.polynomial 30,[45, 0, 386, 379, 392, 15, 343],⟨areaIndex (2,5,6),true,(111663/500000)⟩⟩,
   .regular ⟨.polynomial 31,[64, 356, 33, 361, 389, 14, 343],⟨areaIndex (4,7,8),true,(165821/1000000)⟩⟩, .regular ⟨.polynomial 34,[400, 354, 19, 390, 399, 360, 344],⟨areaIndex (1,4,8),true,(331331/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[397, 354, 24, 365, 48, 6, 273],⟨areaIndex (0,7,8),true,(176897/1000000)⟩⟩, .regular ⟨.polynomial 74,[400, 396, 16],⟨areaIndex (0,1,2),true,(60091/200000)⟩⟩,
   .regular ⟨.polynomial 93,[403, 26, 342],⟨areaIndex (0,1,5),true,(5883/62500)⟩⟩, .regular ⟨.polynomial 38,[11, 15, 361],⟨areaIndex (0,3,5),true,(390243/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[395, 16, 359],⟨areaIndex (0,4,5),true,(7631/25000)⟩⟩, .regular ⟨.polynomial 42,[20, 381, 7],⟨areaIndex (1,2,5),true,(430781/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[385, 383, 15],⟨areaIndex (1,3,4),true,(320681/1000000)⟩⟩, .regular ⟨.polynomial 75,[386, 26, 23],⟨areaIndex (1,3,5),true,(228761/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(228761/250000)⟩, ⟨areaIndex (1,3,4),true,(320681/1000000)⟩, ⟨areaIndex (1,2,5),true,(430781/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(7631/25000)⟩, ⟨areaIndex (0,3,5),true,(390243/1000000)⟩, ⟨areaIndex (0,1,5),true,(5883/62500)⟩,
   ⟨areaIndex (0,1,2),true,(60091/200000)⟩, ⟨areaIndex (0,7,8),true,(176897/1000000)⟩, ⟨areaIndex (1,4,8),true,(331331/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(165821/1000000)⟩, ⟨areaIndex (2,5,6),true,(111663/500000)⟩, ⟨areaIndex (1,6,9),true,(94003/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 75,[348, 387, 27],⟨areaIndex (3,5,7),false,(450099/1000000)⟩⟩, .regular ⟨.polynomial 94,[28, 19, 362],⟨areaIndex (1,5,9),true,(97473/125000)⟩⟩,
   .regular ⟨.polynomial 95,[23, 14, 26],⟨areaIndex (2,3,5),true,(392997/500000)⟩⟩, .regular ⟨.polynomial 96,[24, 376, 17],⟨areaIndex (2,3,8),true,(24389/50000)⟩⟩,
   .regular ⟨.polynomial 46,[370, 18, 366],⟨areaIndex (3,5,7),true,(195093/500000)⟩⟩, .regular ⟨.polynomial 48,[368, 14, 367],⟨areaIndex (4,5,7),true,(351821/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12],⟨areaIndex (1,2,3),true,(60091/200000)⟩⟩, .regular ⟨.polynomial 51,[10],⟨areaIndex (0,2,5),true,(7631/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[366, 31, 411, 415, 12, 8, 5],⟨areaIndex (3,5,6),true,(295673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,8, false⟩,[367, 32, 412, 416, 25, 62, 5],⟨areaIndex (3,6,8),true,(324589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[368, 33, 413, 417, 49, 37, 22],⟨areaIndex (5,6,7),true,(5199/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[363, 374, 31, 410, 17, 41, 13],⟨areaIndex (1,2,8),true,(355641/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(355641/1000000)⟩, ⟨areaIndex (5,6,7),true,(5199/20000)⟩, ⟨areaIndex (3,6,8),true,(324589/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(295673/500000)⟩, ⟨areaIndex (0,2,5),true,(7631/25000)⟩, ⟨areaIndex (1,2,3),true,(60091/200000)⟩,
   ⟨areaIndex (4,5,7),true,(351821/1000000)⟩, ⟨areaIndex (3,5,7),true,(195093/500000)⟩, ⟨areaIndex (2,3,8),true,(24389/50000)⟩,
   ⟨areaIndex (2,3,5),true,(392997/500000)⟩, ⟨areaIndex (1,5,9),true,(97473/125000)⟩, ⟨areaIndex (3,5,7),false,(450099/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[364, 375, 32, 411, 421, 13, 12],⟨areaIndex (1,3,8),true,(13657/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[365, 376, 33, 412, 53, 398, 40],⟨areaIndex (1,7,8),true,(229767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[366, 377, 34, 413, 36, 31, 9],⟨areaIndex (3,7,8),true,(207/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[366, 376, 409, 54, 21, 17, 405],⟨areaIndex (1,2,7),true,(199971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,3, true⟩,[364, 11, 43, 403, 364],⟨areaIndex (1,3,7),false,(152913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[365, 12, 44, 404, 365],⟨areaIndex (1,5,7),false,(248609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[366, 13, 45, 405, 11, 15],⟨areaIndex (2,3,7),true,(38827/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[367, 14, 46, 406, 20, 390],⟨areaIndex (3,4,7),true,(2132/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[368, 386, 39, 7, 368],⟨areaIndex (1,5,8),false,(85281/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,1,2, false⟩,[3, 10, 402, 405, 23, 5],⟨areaIndex (1,2,6),true,(14747/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,1,9, false⟩,[4, 11, 403, 406, 20, 40],⟨areaIndex (1,6,9),true,(96257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[304, 18, 35, 4, 304],⟨areaIndex (2,3,7),false,(306153/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(306153/1000000)⟩, ⟨areaIndex (1,6,9),true,(96257/500000)⟩, ⟨areaIndex (1,2,6),true,(14747/125000)⟩,
   ⟨areaIndex (1,5,8),false,(85281/250000)⟩, ⟨areaIndex (3,4,7),true,(2132/15625)⟩, ⟨areaIndex (2,3,7),true,(38827/200000)⟩,
   ⟨areaIndex (1,5,7),false,(248609/500000)⟩, ⟨areaIndex (1,3,7),false,(152913/1000000)⟩, ⟨areaIndex (1,2,7),true,(199971/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(207/1000)⟩, ⟨areaIndex (1,7,8),true,(229767/1000000)⟩, ⟨areaIndex (1,3,8),true,(13657/25000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[57, 9, 397, 5, 30, 433, 62],⟨areaIndex (0,1,7),true,(341999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[58, 10, 398, 6, 17, 29, 45],⟨areaIndex (0,5,7),true,(224303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[25, 388, 11, 392, 435, 31, 1],⟨areaIndex (0,1,8),true,(269289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[26, 389, 12, 393, 31, 1],⟨areaIndex (0,5,8),true,(63489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[27, 390, 13, 394, 376, 11],⟨areaIndex (1,3,8),false,(121371/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[28, 391, 14, 395, 30, 374, 414],⟨areaIndex (1,4,8),false,(408307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[29, 392, 15, 396, 417, 12],⟨areaIndex (1,7,8),false,(272531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[30, 393, 16, 397, 312, 7],⟨areaIndex (2,3,8),false,(595447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[31, 394, 17, 398, 23, 21],⟨areaIndex (5,6,8),true,(35179/200000)⟩⟩, .regular ⟨.polynomial 54,[440, 436, 11],⟨areaIndex (0,1,2),true,(37997/125000)⟩⟩,
   .regular ⟨.polynomial 97,[441, 47, 11],⟨areaIndex (0,1,9),true,(466641/1000000)⟩⟩, .regular ⟨.polynomial 77,[51, 7, 401],⟨areaIndex (0,3,5),true,(397981/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(397981/1000000)⟩, ⟨areaIndex (0,1,9),true,(466641/1000000)⟩, ⟨areaIndex (0,1,2),true,(37997/125000)⟩,
   ⟨areaIndex (5,6,8),true,(35179/200000)⟩, ⟨areaIndex (2,3,8),false,(595447/1000000)⟩, ⟨areaIndex (1,7,8),false,(272531/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(408307/1000000)⟩, ⟨areaIndex (1,3,8),false,(121371/200000)⟩, ⟨areaIndex (0,5,8),true,(63489/500000)⟩,
   ⟨areaIndex (0,1,8),true,(269289/1000000)⟩, ⟨areaIndex (0,5,7),true,(224303/1000000)⟩, ⟨areaIndex (0,1,7),true,(341999/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 78,[20, 421, 412],⟨areaIndex (1,2,4),true,(385971/1000000)⟩⟩, .regular ⟨.polynomial 90,[15, 421, 47],⟨areaIndex (1,2,5),true,(217151/500000)⟩⟩,
   .regular ⟨.polynomial 58,[425, 423, 18],⟨areaIndex (1,3,4),true,(20153/62500)⟩⟩, .regular ⟨.polynomial 1,[426, 66, 34],⟨areaIndex (1,3,5),true,(920491/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[424, 421, 29],⟨areaIndex (1,5,7),true,(8919/20000)⟩⟩, .regular ⟨.polynomial 84,[0, 59, 402],⟨areaIndex (1,5,9),true,(788429/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[408, 32, 9],⟨areaIndex (3,5,6),true,(148371/250000)⟩⟩, .regular ⟨.polynomial 63,[409, 28, 405],⟨areaIndex (3,5,7),true,(393/1000)⟩⟩,
   .regular ⟨.polynomial 91,[6, 425, 28, 428, 26],⟨areaIndex (1,2,6),true,(59317/500000)⟩⟩, .regular ⟨.polynomial 99,[429, 63, 3, 426, 27],⟨areaIndex (1,6,9),true,(194131/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[455, 2, 399, 29, 394],⟨areaIndex (0,3,7),true,(10213/50000)⟩⟩, .regular ⟨.polynomial 100,[52, 4, 11, 431, 395],⟨areaIndex (0,5,6),true,(23683/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(23683/250000)⟩, ⟨areaIndex (0,3,7),true,(10213/50000)⟩, ⟨areaIndex (1,6,9),true,(194131/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(59317/500000)⟩, ⟨areaIndex (3,5,7),true,(393/1000)⟩, ⟨areaIndex (3,5,6),true,(148371/250000)⟩,
   ⟨areaIndex (1,5,9),true,(788429/1000000)⟩, ⟨areaIndex (1,5,7),true,(8919/20000)⟩, ⟨areaIndex (1,3,5),true,(920491/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(20153/62500)⟩, ⟨areaIndex (1,2,5),true,(217151/500000)⟩, ⟨areaIndex (1,2,4),true,(385971/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 101,[40, 4, 12, 60, 329],⟨areaIndex (0,5,7),true,(44939/200000)⟩⟩, .regular ⟨.polynomial 82,[13, 411, 0, 415, 48],⟨areaIndex (0,5,8),true,(64329/500000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 412, 9, 416, 49],⟨areaIndex (1,5,8),true,(56467/200000)⟩⟩, .regular ⟨.polynomial 68,[26, 412, 445, 10, 385],⟨areaIndex (1,7,9),true,(254419/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[36, 8, 439, 64, 34],⟨areaIndex (2,3,7),true,(98729/500000)⟩⟩, .regular ⟨.polynomial 85,[37, 412, 1, 426, 22],⟨areaIndex (2,7,9),true,(77529/500000)⟩⟩,
   .regular ⟨.polynomial 86,[441, 48, 439, 10, 36],⟨areaIndex (3,4,7),true,(139311/1000000)⟩⟩, .regular ⟨.polynomial 87,[28, 424, 454, 42, 25],⟨areaIndex (0,3,8),true,(185761/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[44, 418, 5, 429, 25],⟨areaIndex (2,5,8),true,(108853/500000)⟩⟩, .regular ⟨.polynomial 103,[65, 423, 6, 426, 28],⟨areaIndex (4,5,8),true,(94043/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[45, 420, 44, 424, 37],⟨areaIndex (3,7,8),true,(52893/250000)⟩⟩, .regular ⟨.polynomial 104,[1, 468, 9, 20, 458, 19, 30],⟨areaIndex (0,4,5),true,(316973/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(316973/1000000)⟩, ⟨areaIndex (3,7,8),true,(52893/250000)⟩, ⟨areaIndex (4,5,8),true,(94043/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(108853/500000)⟩, ⟨areaIndex (0,3,8),true,(185761/1000000)⟩, ⟨areaIndex (3,4,7),true,(139311/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(77529/500000)⟩, ⟨areaIndex (2,3,7),true,(98729/500000)⟩, ⟨areaIndex (1,7,9),true,(254419/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(56467/200000)⟩, ⟨areaIndex (0,5,8),true,(64329/500000)⟩, ⟨areaIndex (0,5,7),true,(44939/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 26,[422, 53, 433, 20, 3, 447, 31],⟨areaIndex (2,5,7),true,(27559/125000)⟩⟩, .regular ⟨.polynomial 30,[53, 15, 13, 451, 464, 19, 415],⟨areaIndex (2,5,6),true,(231421/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[28, 421, 452, 69, 27, 435, 31],⟨areaIndex (0,2,9),true,(161667/500000)⟩⟩, .regular ⟨.polynomial 73,[468, 425, 27, 436, 55, 4, 344],⟨areaIndex (0,7,8),true,(91499/500000)⟩⟩,
   .regular ⟨.polynomial 74,[471, 467, 19],⟨areaIndex (0,1,2),true,(152317/500000)⟩⟩, .regular ⟨.polynomial 93,[474, 29, 413],⟨areaIndex (0,1,5),true,(111577/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[475, 10, 37],⟨areaIndex (0,1,8),true,(136453/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 17, 433],⟨areaIndex (0,3,5),true,(407419/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 462, 429],⟨areaIndex (0,5,9),true,(82139/200000)⟩⟩, .regular ⟨.polynomial 42,[24, 453, 7],⟨areaIndex (1,2,5),true,(88611/200000)⟩⟩,
   .regular ⟨.polynomial 43,[457, 455, 15],⟨areaIndex (1,3,4),true,(325311/1000000)⟩⟩, .regular ⟨.polynomial 75,[458, 30, 27],⟨areaIndex (1,3,5),true,(18639/20000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(18639/20000)⟩, ⟨areaIndex (1,3,4),true,(325311/1000000)⟩, ⟨areaIndex (1,2,5),true,(88611/200000)⟩,
   ⟨areaIndex (0,5,9),true,(82139/200000)⟩, ⟨areaIndex (0,3,5),true,(407419/1000000)⟩, ⟨areaIndex (0,1,8),true,(136453/500000)⟩,
   ⟨areaIndex (0,1,5),true,(111577/1000000)⟩, ⟨areaIndex (0,1,2),true,(152317/500000)⟩, ⟨areaIndex (0,7,8),true,(91499/500000)⟩,
   ⟨areaIndex (0,2,9),true,(161667/500000)⟩, ⟨areaIndex (2,5,6),true,(231421/1000000)⟩, ⟨areaIndex (2,5,7),true,(27559/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 75,[420, 459, 31],⟨areaIndex (3,5,7),false,(220727/500000)⟩⟩, .regular ⟨.polynomial 95,[20, 12, 29],⟨areaIndex (2,3,5),true,(81093/100000)⟩⟩,
   .regular ⟨.polynomial 96,[21, 447, 15],⟨areaIndex (2,3,8),true,(50203/100000)⟩⟩, .regular ⟨.polynomial 76,[14, 21, 436],⟨areaIndex (2,5,9),true,(46853/100000)⟩⟩,
   .regular ⟨.polynomial 46,[442, 17, 438],⟨areaIndex (3,5,7),true,(99393/250000)⟩⟩, .regular ⟨.polynomial 50,[12],⟨areaIndex (1,2,3),true,(152317/500000)⟩⟩,
   .regular ⟨.polynomial 51,[18],⟨areaIndex (0,2,5),true,(316973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,3,5, false⟩,[437, 34, 482, 486, 11, 7, 5],⟨areaIndex (3,5,6),true,(305079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,3,8, false⟩,[438, 35, 483, 487, 24, 67, 5],⟨areaIndex (3,6,8),true,(83403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[439, 36, 484, 488, 32, 40, 20],⟨areaIndex (5,6,7),true,(135453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[434, 24, 32, 481, 17, 45, 12],⟨areaIndex (1,2,8),true,(363137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[435, 25, 33, 482, 492, 12, 11],⟨areaIndex (1,3,8),true,(69207/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(69207/125000)⟩, ⟨areaIndex (1,2,8),true,(363137/1000000)⟩, ⟨areaIndex (5,6,7),true,(135453/500000)⟩,
   ⟨areaIndex (3,6,8),true,(83403/250000)⟩, ⟨areaIndex (3,5,6),true,(305079/500000)⟩, ⟨areaIndex (0,2,5),true,(316973/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(152317/500000)⟩, ⟨areaIndex (3,5,7),true,(99393/250000)⟩, ⟨areaIndex (2,5,9),true,(46853/100000)⟩,
   ⟨areaIndex (2,3,8),true,(50203/100000)⟩, ⟨areaIndex (2,3,5),true,(81093/100000)⟩, ⟨areaIndex (3,5,7),false,(220727/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[436, 26, 34, 483, 59, 469, 43],⟨areaIndex (1,7,8),true,(46797/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[437, 27, 35, 484, 38, 30, 8],⟨areaIndex (3,7,8),true,(13427/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[437, 447, 480, 37, 21, 16, 476],⟨areaIndex (1,2,7),true,(101599/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[438, 448, 481, 38, 24, 11],⟨areaIndex (2,7,9),true,(155357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,1, true⟩,[436, 11, 47, 475, 445, 443],⟨areaIndex (0,1,7),false,(198807/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,3, true⟩,[437, 12, 48, 476, 437],⟨areaIndex (1,3,7),false,(68441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[438, 13, 49, 477, 438],⟨areaIndex (1,5,7),false,(61229/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[439, 14, 50, 478, 13, 17],⟨areaIndex (2,3,7),true,(100229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[440, 15, 51, 479, 21, 463],⟨areaIndex (3,4,7),true,(140741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,3, true⟩,[441, 459, 42, 9, 502, 446],⟨areaIndex (0,3,8),false,(226719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[442, 460, 43, 10, 442],⟨areaIndex (1,5,8),false,(83437/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,9, false⟩,[4, 13, 476, 479, 449, 26, 489],⟨areaIndex (0,6,9),false,(35417/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(35417/125000)⟩, ⟨areaIndex (1,5,8),false,(83437/250000)⟩, ⟨areaIndex (0,3,8),false,(226719/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(140741/1000000)⟩, ⟨areaIndex (2,3,7),true,(100229/500000)⟩, ⟨areaIndex (1,5,7),false,(61229/125000)⟩,
   ⟨areaIndex (1,3,7),false,(68441/500000)⟩, ⟨areaIndex (0,1,7),false,(198807/500000)⟩, ⟨areaIndex (2,7,9),true,(155357/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(101599/500000)⟩, ⟨areaIndex (3,7,8),true,(13427/62500)⟩, ⟨areaIndex (1,7,8),true,(46797/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[5, 14, 477, 480, 486, 20, 8],⟨areaIndex (2,6,9),true,(176137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,5,7, false⟩,[6, 15, 478, 481, 6],⟨areaIndex (5,6,7),false,(37979/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[379, 464, 41, 23, 19, 30],⟨areaIndex (0,5,8),true,(130293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[67, 13, 472, 7, 34, 508, 32],⟨areaIndex (0,1,7),true,(350121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[68, 14, 473, 8, 21, 32, 1],⟨areaIndex (0,5,7),true,(7529/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[69, 15, 474, 9, 69],⟨areaIndex (2,3,7),false,(57523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[29, 464, 16, 468, 511, 36, 2],⟨areaIndex (0,1,8),true,(17783/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[30, 465, 17, 469, 35, 2],⟨areaIndex (0,5,8),true,(27317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, true⟩,[31, 466, 18, 470, 452, 14],⟨areaIndex (1,3,8),false,(298081/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[32, 467, 19, 471, 34, 450, 490],⟨areaIndex (1,4,8),false,(398847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[33, 468, 20, 472, 34, 65],⟨areaIndex (1,5,8),true,(145139/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[34, 469, 21, 473, 494, 16],⟨areaIndex (1,7,8),false,(263857/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(263857/1000000)⟩, ⟨areaIndex (1,5,8),true,(145139/500000)⟩, ⟨areaIndex (1,4,8),false,(398847/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(298081/500000)⟩, ⟨areaIndex (0,5,8),true,(27317/200000)⟩, ⟨areaIndex (0,1,8),true,(17783/62500)⟩,
   ⟨areaIndex (2,3,7),false,(57523/200000)⟩, ⟨areaIndex (0,5,7),true,(7529/31250)⟩, ⟨areaIndex (0,1,7),true,(350121/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(130293/1000000)⟩, ⟨areaIndex (5,6,7),false,(37979/125000)⟩, ⟨areaIndex (2,6,9),true,(176137/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[35, 470, 22, 474, 389, 6],⟨areaIndex (2,3,8),false,(585441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[36, 471, 23, 475, 29, 27],⟨areaIndex (5,6,8),true,(185611/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[54, 6, 476],⟨areaIndex (0,3,5),true,(207673/500000)⟩⟩, .regular ⟨.polynomial 58,[498, 496, 18],⟨areaIndex (1,3,4),true,(326741/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[28, 5, 478],⟨areaIndex (1,3,5),true,(468467/500000)⟩⟩, .regular ⟨.polynomial 59,[497, 494, 31],⟨areaIndex (1,5,7),true,(228453/500000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 62, 475],⟨areaIndex (1,5,9),true,(32173/40000)⟩⟩, .regular ⟨.polynomial 106,[6, 488, 29],⟨areaIndex (2,3,7),false,(277609/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[482, 35, 6],⟨areaIndex (3,5,6),true,(612223/1000000)⟩⟩, .regular ⟨.polynomial 63,[483, 31, 479],⟨areaIndex (3,5,7),true,(6263/15625)⟩⟩,
   .regular ⟨.polynomial 99,[502, 66, 3, 499, 27],⟨areaIndex (1,6,9),true,(100507/500000)⟩⟩, .regular ⟨.polynomial 66,[528, 1, 472, 29, 467],⟨areaIndex (0,3,7),true,(43511/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(43511/200000)⟩, ⟨areaIndex (1,6,9),true,(100507/500000)⟩, ⟨areaIndex (3,5,7),true,(6263/15625)⟩,
   ⟨areaIndex (3,5,6),true,(612223/1000000)⟩, ⟨areaIndex (2,3,7),false,(277609/1000000)⟩, ⟨areaIndex (1,5,9),true,(32173/40000)⟩,
   ⟨areaIndex (1,5,7),true,(228453/500000)⟩, ⟨areaIndex (1,3,5),true,(468467/500000)⟩, ⟨areaIndex (1,3,4),true,(326741/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(207673/500000)⟩, ⟨areaIndex (5,6,8),true,(185611/1000000)⟩, ⟨areaIndex (2,3,8),false,(585441/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 100,[54, 3, 9, 504, 468],⟨areaIndex (0,5,6),true,(54537/500000)⟩⟩, .regular ⟨.polynomial 67,[8, 483, 7, 487, 48],⟨areaIndex (1,5,8),true,(73409/250000)⟩⟩,
   .regular ⟨.polynomial 107,[529, 25, 525, 3, 26],⟨areaIndex (1,2,6),true,(123793/1000000)⟩⟩, .regular ⟨.polynomial 108,[23, 496, 59, 36, 15],⟨areaIndex (0,2,7),true,(66083/250000)⟩⟩,
   .regular ⟨.polynomial 102,[37, 6, 511, 63, 33],⟨areaIndex (2,3,7),true,(26017/125000)⟩⟩, .regular ⟨.polynomial 102,[34, 9, 512, 64, 7],⟨areaIndex (1,2,7),false,(9003/31250)⟩⟩,
   .regular ⟨.polynomial 109,[39, 488, 12, 499, 18],⟨areaIndex (2,5,7),true,(116331/500000)⟩⟩, .regular ⟨.polynomial 87,[24, 496, 526, 43, 21],⟨areaIndex (0,3,8),true,(195441/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[25, 497, 527, 44, 34],⟨areaIndex (1,4,8),true,(171911/500000)⟩⟩, .regular ⟨.polynomial 110,[26, 495, 1, 7, 24],⟨areaIndex (0,5,8),true,(140649/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[47, 492, 8, 503, 22],⟨areaIndex (2,5,8),true,(3617/15625)⟩⟩, .regular ⟨.polynomial 103,[2, 497, 9, 500, 26],⟨areaIndex (4,5,8),true,(49721/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(49721/500000)⟩, ⟨areaIndex (2,5,8),true,(3617/15625)⟩, ⟨areaIndex (0,5,8),true,(140649/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(171911/500000)⟩, ⟨areaIndex (0,3,8),true,(195441/1000000)⟩, ⟨areaIndex (2,5,7),true,(116331/500000)⟩,
   ⟨areaIndex (1,2,7),false,(9003/31250)⟩, ⟨areaIndex (2,3,7),true,(26017/125000)⟩, ⟨areaIndex (0,2,7),true,(66083/250000)⟩,
   ⟨areaIndex (1,2,6),true,(123793/1000000)⟩, ⟨areaIndex (1,5,8),true,(73409/250000)⟩, ⟨areaIndex (0,5,6),true,(54537/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 69,[48, 494, 47, 498, 37],⟨areaIndex (3,7,8),true,(109739/500000)⟩⟩, .regular ⟨.polynomial 111,[517, 9, 514, 54, 19, 536, 35],⟨areaIndex (0,1,2),true,(158893/500000)⟩⟩,
   .regular ⟨.polynomial 112,[503, 34, 533, 521, 6, 519, 26],⟨areaIndex (0,3,4),true,(225069/1000000)⟩⟩, .regular ⟨.polynomial 113,[3, 35, 5, 520, 534, 21, 27],⟨areaIndex (0,4,5),true,(342569/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[57, 17, 15, 526, 539, 21, 490],⟨areaIndex (2,5,6),true,(243323/1000000)⟩⟩, .regular ⟨.polynomial 114,[546, 10, 26, 50, 71, 12, 485],⟨areaIndex (0,2,7),true,(137233/500000)⟩⟩,
   .regular ⟨.polynomial 115,[25, 511, 20, 55, 525, 7, 47],⟨areaIndex (2,3,8),true,(259497/500000)⟩⟩, .regular ⟨.polynomial 116,[73, 6, 25, 11, 39, 505, 34],⟨areaIndex (0,5,7),true,(245483/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 502, 525, 506, 527, 8, 45],⟨areaIndex (3,4,7),true,(4521/31250)⟩⟩, .regular ⟨.polynomial 117,[52, 3, 15],⟨areaIndex (0,1,2),false,(102811/250000)⟩⟩,
   .regular ⟨.polynomial 118,[7, 495, 6],⟨areaIndex (3,4,5),true,(93613/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 527, 6],⟨areaIndex (1,2,5),true,(115029/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(115029/250000)⟩, ⟨areaIndex (3,4,5),true,(93613/1000000)⟩, ⟨areaIndex (0,1,2),false,(102811/250000)⟩,
   ⟨areaIndex (3,4,7),true,(4521/31250)⟩, ⟨areaIndex (0,5,7),true,(245483/1000000)⟩, ⟨areaIndex (2,3,8),true,(259497/500000)⟩,
   ⟨areaIndex (0,2,7),true,(137233/500000)⟩, ⟨areaIndex (2,5,6),true,(243323/1000000)⟩, ⟨areaIndex (0,4,5),true,(342569/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(225069/1000000)⟩, ⟨areaIndex (0,1,2),true,(158893/500000)⟩, ⟨areaIndex (3,7,8),true,(109739/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 43,[531, 529, 3],⟨areaIndex (1,3,4),true,(20667/62500)⟩⟩, .regular ⟨.polynomial 75,[532, 31, 27],⟨areaIndex (1,3,5),true,(475369/500000)⟩⟩,
   .regular ⟨.polynomial 75,[494, 533, 32],⟨areaIndex (3,5,7),false,(215249/500000)⟩⟩, .regular ⟨.polynomial 119,[8, 16, 513],⟨areaIndex (2,3,5),true,(421741/500000)⟩⟩,
   .regular ⟨.polynomial 96,[23, 521, 15],⟨areaIndex (2,3,8),true,(260307/500000)⟩⟩, .regular ⟨.polynomial 46,[515, 16, 511],⟨areaIndex (3,5,7),true,(202739/500000)⟩⟩,
   .regular ⟨.polynomial 50,[16],⟨areaIndex (1,2,3),true,(158893/500000)⟩⟩, .regular ⟨.polynomial 52,[8],⟨areaIndex (2,3,5),false,(906387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[10, 29, 555, 559, 12, 38, 25],⟨areaIndex (5,6,7),true,(4488/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[506, 519, 23, 25, 19, 2, 9],⟨areaIndex (1,2,8),true,(94117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[506, 22, 24, 553, 563, 9, 8],⟨areaIndex (1,3,8),true,(565801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[507, 23, 25, 554, 35, 14, 5],⟨areaIndex (3,7,8),true,(223643/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(223643/1000000)⟩, ⟨areaIndex (1,3,8),true,(565801/1000000)⟩, ⟨areaIndex (1,2,8),true,(94117/250000)⟩,
   ⟨areaIndex (5,6,7),true,(4488/15625)⟩, ⟨areaIndex (2,3,5),false,(906387/1000000)⟩, ⟨areaIndex (1,2,3),true,(158893/500000)⟩,
   ⟨areaIndex (3,5,7),true,(202739/500000)⟩, ⟨areaIndex (2,3,8),true,(260307/500000)⟩, ⟨areaIndex (2,3,5),true,(421741/500000)⟩,
   ⟨areaIndex (3,5,7),false,(215249/500000)⟩, ⟨areaIndex (1,3,5),true,(475369/500000)⟩, ⟨areaIndex (1,3,4),true,(20667/62500)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[504, 6, 42, 543, 504],⟨areaIndex (1,5,7),false,(240963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[505, 7, 43, 544, 6, 9],⟨areaIndex (2,3,7),true,(105721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[506, 524, 36, 3, 14, 6],⟨areaIndex (2,5,8),false,(253677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 525, 28, 10, 7],⟨areaIndex (2,3,8),false,(581899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 4, 533, 2, 16, 14, 38],⟨areaIndex (1,5,7),true,(231319/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[14, 523, 5, 527, 15, 0],⟨areaIndex (1,5,8),true,(30533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,7, true⟩,[15, 524, 6, 528, 549, 5],⟨areaIndex (1,7,8),false,(15851/62500)⟩⟩, .regular ⟨.polynomial 1,[511, 550, 2],⟨areaIndex (3,5,7),false,(212383/500000)⟩⟩,
   .regular ⟨.polynomial 79,[9, 2, 530],⟨areaIndex (1,3,5),true,(964131/1000000)⟩⟩, .regular ⟨.polynomial 59,[549, 546, 12],⟨areaIndex (1,5,7),true,(29577/62500)⟩⟩,
   .regular ⟨.polynomial 63,[2, 532, 528],⟨areaIndex (3,7,8),false,(119383/500000)⟩⟩, .regular ⟨.polynomial 67,[2, 529, 1, 533, 3],⟨areaIndex (1,5,8),true,(157351/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(157351/500000)⟩, ⟨areaIndex (3,7,8),false,(119383/500000)⟩, ⟨areaIndex (1,5,7),true,(29577/62500)⟩,
   ⟨areaIndex (1,3,5),true,(964131/1000000)⟩, ⟨areaIndex (3,5,7),false,(212383/500000)⟩, ⟨areaIndex (1,7,8),false,(15851/62500)⟩,
   ⟨areaIndex (1,5,8),true,(30533/100000)⟩, ⟨areaIndex (1,5,7),true,(231319/500000)⟩, ⟨areaIndex (2,3,8),false,(581899/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(253677/1000000)⟩, ⟨areaIndex (2,3,7),true,(105721/500000)⟩, ⟨areaIndex (1,5,7),false,(240963/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 88,[14, 530, 0, 541, 9],⟨areaIndex (1,7,8),true,(63347/250000)⟩⟩, .regular ⟨.polynomial 88,[6, 10, 15, 531, 542],⟨areaIndex (1,5,8),false,(315323/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 532, 1, 536, 3],⟨areaIndex (1,5,8),true,(79769/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(79769/250000)⟩, ⟨areaIndex (1,5,8),false,(315323/1000000)⟩, ⟨areaIndex (1,7,8),true,(63347/250000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (1,5,8)) (low := (79769/250000))
    (high := (315323/1000000)) hb43
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmhpmStage1
