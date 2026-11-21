module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHHLLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhllmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((80091/500000),(1017907/4000000)), ((55369/500000),(11129/40000)), ((135501/250000),(1382651/2000000)), ((313303/500000),(907/1000)), ((55369/500000),(140901/500000)), ((427091/500000),(1)), ((27013/200000),(180011/500000)), ((172353/500000),(134021/200000)), ((7211/15625),(682617/1000000)), ((126591/500000),(46037/100000)), ((352143/500000),(219393/250000)), ((626157/1000000),(166669/200000)), ((826369/1000000),(1)), ((80091/500000),(680741/2000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (1,4,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,6,7) false, Bracket.fact (0,6,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,5,6) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,8) false, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,8,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,7,9) true, Bracket.fact (0,6,8) false,
   Bracket.fact (0,3,6) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(424577131/500000000)⟩, ⟨areaIndex (1,3,5),false,(494850683/500000000)⟩, ⟨areaIndex (1,3,4),false,(444631/500000)⟩,
   ⟨areaIndex (1,2,8),false,(7741275043/16000000000)⟩, ⟨areaIndex (1,2,5),false,(46447/80000)⟩, ⟨areaIndex (1,2,4),false,(46447/80000)⟩,
   ⟨areaIndex (1,2,3),false,(42127429/80000000)⟩, ⟨areaIndex (0,4,9),false,(419909/500000)⟩, ⟨areaIndex (0,3,5),false,(419909/500000)⟩,
   ⟨areaIndex (0,3,4),false,(49260446193/62500000000)⟩, ⟨areaIndex (0,2,5),false,(580587598759/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(625727206723/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(5644661696543/8000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,6),true,(100140968797/500000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(887897853829/2000000000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(174213227003/250000000000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(84616024987/200000000000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(55369/500000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(3954323337/5000000000)⟩, ⟨areaIndex (1,3,4),true,(718530661/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(844728023403/2000000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(66184719579/500000000000)⟩, ⟨areaIndex (0,2,8),true,(2854486359/7812500000)⟩, ⟨areaIndex (0,2,7),true,(932375554727/8000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(864513659869/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(12905802303/31250000000)⟩, ⟨areaIndex (0,1,8),true,(82207539801/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(55369/500000)⟩, ⟨areaIndex (0,1,3),true,(13239553807/62500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (424577131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494850683/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (444631/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (7741275043/16000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (46447/80000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (46447/80000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (42127429/80000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (419909/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (419909/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (49260446193/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (580587598759/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (625727206723/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (5644661696543/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (100140968797/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (887897853829/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (174213227003/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (84616024987/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (3954323337/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (718530661/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (844728023403/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (66184719579/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (2854486359/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (932375554727/8000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (864513659869/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (12905802303/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (82207539801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (55369/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (13239553807/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,6,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 1 4 5 6

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 3 2 4 5 6

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 4 5 6 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 4 2 3 5 6

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 6 1 2 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 2 4 6

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 1 3 5 6

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 9 2 4 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 6 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 3 5 6

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 2 5 6 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 1 6 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 1 4 6 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 7 0 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 7 1 3 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 8 1 3 7 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 3 4 1 2 5 6

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 6 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 6 1 2 3 4

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 9 0 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,4,6,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,6,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,4,6)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,5,6,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,6,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((-1),[(2,6,8),(1,2,8)]), ((1023/1000),[(2,6,8)]), ((-1023/1000),[(1,6,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 6) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,4) 6

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,4,8) 6

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,4) 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,2,3,5,6⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 7 0 1 3 4

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 7 0 3 4 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 3 4 0 2 5 6

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 5 6 0 2 4 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,3,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,2,5,6)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,6,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,5,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,4,7) 6

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,4,7) 6

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 9 2 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,2,3,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,5) 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,5,6)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,5,6,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 8 0 1 4 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,4,6,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 5 6 0 2 3 4

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,5,7) 6

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,2,3,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 60, 21],⟨areaIndex (0,4,8),false,(75271/125000)⟩⟩, .regular ⟨.polynomial 1,[9, 61, 21],⟨areaIndex (0,5,8),false,(326909/500000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 56, 62, 60, 1],⟨areaIndex (0,3,6),true,(24309/200000)⟩⟩, .regular ⟨.polynomial 3,[76, 25, 65, 47, 5],⟨areaIndex (0,3,7),true,(869/6250)⟩⟩,
   .regular ⟨.polynomial 4,[77, 24, 64, 49, 12],⟨areaIndex (1,3,8),true,(27759/250000)⟩⟩, .regular ⟨.polynomial 5,[72, 26, 65, 42, 14],⟨areaIndex (2,3,8),true,(130619/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[78, 29, 68, 47, 8],⟨areaIndex (0,4,6),true,(97519/1000000)⟩⟩, .regular ⟨.polynomial 7,[73, 31, 66, 44, 16],⟨areaIndex (2,4,5),true,(33223/250000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 5, 25, 81, 49, 69, 17],⟨areaIndex (1,5,6),true,(123961/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 6, 26, 76, 40, 71, 17],⟨areaIndex (2,4,6),true,(70909/500000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 6, 24, 72, 26, 7, 18],⟨areaIndex (4,6,7),true,(105709/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 4, 42, 73, 46, 70, 22],⟨areaIndex (3,5,6),true,(126609/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(126609/500000)⟩, ⟨areaIndex (4,6,7),true,(105709/1000000)⟩, ⟨areaIndex (2,4,6),true,(70909/500000)⟩,
   ⟨areaIndex (1,5,6),true,(123961/1000000)⟩, ⟨areaIndex (2,4,5),true,(33223/250000)⟩, ⟨areaIndex (0,4,6),true,(97519/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(130619/1000000)⟩, ⟨areaIndex (1,3,8),true,(27759/250000)⟩, ⟨areaIndex (0,3,7),true,(869/6250)⟩,
   ⟨areaIndex (0,3,6),true,(24309/200000)⟩, ⟨areaIndex (0,5,8),false,(326909/500000)⟩, ⟨areaIndex (0,4,8),false,(75271/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 5, 49, 82, 63, 9, 14],⟨areaIndex (0,2,6),true,(141309/1000000)⟩⟩, .regular ⟨.polynomial 13,[64, 67, 3, 81, 54, 77, 12],⟨areaIndex (1,2,6),true,(432/3125)⟩⟩,
   .regular ⟨.polynomial 14,[59, 68, 2, 82, 5, 74, 12],⟨areaIndex (1,3,6),true,(96901/500000)⟩⟩, .regular ⟨.polynomial 15,[7, 68, 31, 78, 48, 71, 22],⟨areaIndex (2,5,7),true,(53113/500000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 11, 43, 62, 48, 60, 22],⟨areaIndex (4,7,8),true,(9789/50000)⟩⟩, .regular ⟨.polynomial 17,[1, 12, 44, 62, 47, 61, 23],⟨areaIndex (5,7,8),true,(9619/40000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 13, 45, 3, 46, 62, 24],⟨areaIndex (6,7,8),true,(103109/1000000)⟩⟩, .regular ⟨.polynomial 19,[80, 60, 7, 91, 16, 61, 21],⟨areaIndex (0,5,6),true,(119247/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 60, 48, 62, 50, 61, 25],⟨areaIndex (5,6,8),true,(192097/1000000)⟩⟩, .regular ⟨.polynomial 21,[91, 51, 75, 71, 89, 52, 31],⟨areaIndex (1,6,8),true,(7107/50000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 52, 0, 14, 62, 53, 26],⟨areaIndex (4,6,8),true,(171417/1000000)⟩⟩, .regular ⟨.polynomial 23,[85, 50, 44, 88, 83, 56, 22],⟨areaIndex (2,3,7),true,(27909/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(27909/200000)⟩, ⟨areaIndex (4,6,8),true,(171417/1000000)⟩, ⟨areaIndex (1,6,8),true,(7107/50000)⟩,
   ⟨areaIndex (5,6,8),true,(192097/1000000)⟩, ⟨areaIndex (0,5,6),true,(119247/1000000)⟩, ⟨areaIndex (6,7,8),true,(103109/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(9619/40000)⟩, ⟨areaIndex (4,7,8),true,(9789/50000)⟩, ⟨areaIndex (2,5,7),true,(53113/500000)⟩,
   ⟨areaIndex (1,3,6),true,(96901/500000)⟩, ⟨areaIndex (1,2,6),true,(432/3125)⟩, ⟨areaIndex (0,2,6),true,(141309/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[48, 73, 66, 0, 69, 57, 26],⟨areaIndex (2,5,7),true,(27453/250000)⟩⟩, .regular ⟨.polynomial 25,[69, 50, 63, 19, 68, 52, 28],⟨areaIndex (3,7,9),true,(96611/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[57, 72, 17, 63, 12, 50, 30],⟨areaIndex (3,4,6),true,(57083/200000)⟩⟩, .regular ⟨.polynomial 27,[100, 44, 88, 68, 98, 0, 28],⟨areaIndex (0,4,6),true,(55969/500000)⟩⟩,
   .regular ⟨.polynomial 28,[80, 45, 65, 19, 74, 59, 33],⟨areaIndex (3,5,6),true,(153981/500000)⟩⟩, .regular ⟨.polynomial 29,[91, 42, 53, 82, 88, 3, 37],⟨areaIndex (4,7,9),true,(97849/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 85, 19],⟨areaIndex (0,4,7),true,(310647/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 85, 8],⟨areaIndex (0,4,8),true,(75271/200000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 73, 22],⟨areaIndex (1,2,4),true,(186529/500000)⟩⟩, .regular ⟨.polynomial 33,[77, 71, 7],⟨areaIndex (1,3,9),true,(282611/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 73, 48],⟨areaIndex (1,5,7),true,(309961/1000000)⟩⟩, .regular ⟨.polynomial 35,[68, 62, 18],⟨areaIndex (2,4,8),true,(19089/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(19089/50000)⟩, ⟨areaIndex (1,5,7),true,(309961/1000000)⟩, ⟨areaIndex (1,3,9),true,(282611/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(186529/500000)⟩, ⟨areaIndex (0,4,8),true,(75271/200000)⟩, ⟨areaIndex (0,4,7),true,(310647/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(97849/1000000)⟩, ⟨areaIndex (3,5,6),true,(153981/500000)⟩, ⟨areaIndex (0,4,6),true,(55969/500000)⟩,
   ⟨areaIndex (3,4,6),true,(57083/200000)⟩, ⟨areaIndex (3,7,9),true,(96611/1000000)⟩, ⟨areaIndex (2,5,7),true,(27453/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[65, 63, 17],⟨areaIndex (2,6,8),true,(289109/1000000)⟩⟩, .regular ⟨.polynomial 37,[58, 56, 20],⟨areaIndex (3,4,7),true,(19089/50000)⟩⟩,
   .regular ⟨.polynomial 38,[58, 57, 20],⟨areaIndex (3,5,7),true,(17059/40000)⟩⟩, .support 39 ⟨areaIndex (2,6,8), areaIndex (1,2,8), areaIndex (1,6,8), (1023/1000)⟩ [2, 42] ⟨areaIndex (1,6,8),true,(76187/500000)⟩,
   .regular ⟨.polynomial 40,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[51, 72, 21, 28, 9, 5, 56],⟨areaIndex (4,6,8),true,(197701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[51, 63, 10, 102, 114, 44],⟨areaIndex (1,4,8),false,(666339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[52, 64, 11, 103, 109, 43],⟨areaIndex (2,4,8),false,(298879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[52, 64, 101, 104, 115, 45],⟨areaIndex (1,5,8),false,(47513/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[53, 65, 102, 105, 114, 89, 10],⟨areaIndex (1,7,8),true,(4681/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[45, 4, 100, 18, 108, 106],⟨areaIndex (0,3,6),true,(12447/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,2, false⟩,[46, 5, 101, 19, 121, 14, 95],⟨areaIndex (1,2,6),true,(42707/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(42707/250000)⟩, ⟨areaIndex (0,3,6),true,(12447/100000)⟩, ⟨areaIndex (1,7,8),true,(4681/40000)⟩,
   ⟨areaIndex (1,5,8),false,(47513/62500)⟩, ⟨areaIndex (2,4,8),false,(298879/500000)⟩, ⟨areaIndex (1,4,8),false,(666339/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(197701/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,6,8),true,(76187/500000)⟩,
   ⟨areaIndex (3,5,7),true,(17059/40000)⟩, ⟨areaIndex (3,4,7),true,(19089/50000)⟩, ⟨areaIndex (2,6,8),true,(289109/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[47, 6, 102, 20, 121, 94, 43],⟨areaIndex (1,3,6),true,(237951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[56, 19, 102, 18, 123, 16, 96],⟨areaIndex (1,2,7),true,(124013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[48, 29, 104, 30, 119, 15, 4],⟨areaIndex (1,6,7),true,(64121/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[57, 27, 95, 1, 121, 38, 4],⟨areaIndex (0,6,7),true,(54471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[58, 28, 96, 2, 120, 116, 112],⟨areaIndex (0,7,8),true,(160027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[58, 43, 94, 5, 59, 53],⟨areaIndex (2,3,6),false,(79293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[58, 85, 45, 6, 100, 91, 78],⟨areaIndex (3,4,6),true,(160759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,8, true⟩,[59, 86, 46, 7, 95, 19, 70],⟨areaIndex (4,6,8),true,(20753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[59, 83, 10, 6, 22, 90, 74],⟨areaIndex (3,7,9),true,(64723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[60, 84, 11, 7, 99, 49, 72],⟨areaIndex (4,5,7),true,(53029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,4, true⟩,[60, 3, 99, 9, 130, 120],⟨areaIndex (0,4,6),true,(112617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 6,0,5, true⟩,[61, 4, 100, 10, 130, 120, 118],⟨areaIndex (0,5,6),true,(155853/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(155853/1000000)⟩, ⟨areaIndex (0,4,6),true,(112617/1000000)⟩, ⟨areaIndex (4,5,7),true,(53029/500000)⟩,
   ⟨areaIndex (3,7,9),true,(64723/500000)⟩, ⟨areaIndex (4,6,8),true,(20753/100000)⟩, ⟨areaIndex (3,4,6),true,(160759/500000)⟩,
   ⟨areaIndex (2,3,6),false,(79293/125000)⟩, ⟨areaIndex (0,7,8),true,(160027/1000000)⟩, ⟨areaIndex (0,6,7),true,(54471/500000)⟩,
   ⟨areaIndex (1,6,7),true,(64121/500000)⟩, ⟨areaIndex (1,2,7),true,(124013/1000000)⟩, ⟨areaIndex (1,3,6),true,(237951/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[62, 81, 100, 55, 134, 72, 71],⟨areaIndex (0,2,8),false,(9564/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,7, true⟩,[16, 40, 21, 52, 105, 22, 80],⟨areaIndex (3,6,7),true,(999/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[62, 24, 95, 38, 93, 33, 79],⟨areaIndex (5,6,7),true,(58271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[9, 1, 92, 39, 137, 136, 133],⟨areaIndex (0,1,7),true,(110421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[20, 47, 91, 97, 130, 128],⟨areaIndex (0,2,7),true,(1939/15625)⟩⟩, .regular ⟨.polynomial 41,[0, 12, 92],⟨areaIndex (0,2,8),true,(377123/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[75, 19, 7],⟨areaIndex (3,4,6),false,(551081/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 121, 11],⟨areaIndex (0,4,8),true,(413147/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 112, 44],⟨areaIndex (1,2,3),true,(178279/500000)⟩⟩, .regular ⟨.polynomial 45,[21, 110, 59],⟨areaIndex (1,2,4),true,(202823/500000)⟩⟩,
   .regular ⟨.polynomial 46,[20, 24, 97],⟨areaIndex (1,2,8),true,(167019/500000)⟩⟩, .regular ⟨.polynomial 2,[133, 125, 131, 12, 70],⟨areaIndex (0,3,6),true,(4983/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(4983/40000)⟩, ⟨areaIndex (1,2,8),true,(167019/500000)⟩, ⟨areaIndex (1,2,4),true,(202823/500000)⟩,
   ⟨areaIndex (1,2,3),true,(178279/500000)⟩, ⟨areaIndex (0,4,8),true,(413147/1000000)⟩, ⟨areaIndex (3,4,6),false,(551081/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(377123/1000000)⟩, ⟨areaIndex (0,2,7),true,(1939/15625)⟩, ⟨areaIndex (0,1,7),true,(110421/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(58271/500000)⟩, ⟨areaIndex (3,6,7),true,(999/6250)⟩, ⟨areaIndex (0,2,8),false,(9564/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[145, 109, 134, 3, 74],⟨areaIndex (0,2,3),true,(6931/15625)⟩⟩, .regular ⟨.polynomial 3,[146, 35, 135, 117, 75],⟨areaIndex (0,3,7),true,(163523/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[111, 91, 64, 98, 7],⟨areaIndex (2,4,5),true,(141051/1000000)⟩⟩, .regular ⟨.polynomial 8,[117, 3, 92, 148, 116, 136, 84],⟨areaIndex (1,5,6),true,(62193/500000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 4, 93, 3, 107, 138, 84],⟨areaIndex (2,4,6),true,(9181/62500)⟩⟩, .regular ⟨.polynomial 10,[94, 3, 14, 139, 19, 5, 85],⟨areaIndex (4,6,7),true,(130147/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 19, 115, 148, 8, 6, 80],⟨areaIndex (0,2,6),true,(1091/6250)⟩⟩, .regular ⟨.polynomial 16,[112, 74, 106, 125, 43, 123, 85],⟨areaIndex (4,7,8),true,(53483/250000)⟩⟩,
   .regular ⟨.polynomial 17,[55, 75, 107, 125, 110, 124, 86],⟨areaIndex (5,7,8),true,(241231/1000000)⟩⟩, .regular ⟨.polynomial 49,[154, 114, 143, 31, 153, 57, 83],⟨areaIndex (0,2,7),true,(136313/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[106, 0, 141, 58, 143, 115, 91],⟨areaIndex (2,5,7),true,(57219/500000)⟩⟩, .regular ⟨.polynomial 23,[145, 110, 104, 1, 143, 116, 82],⟨areaIndex (2,3,7),true,(71299/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(71299/500000)⟩, ⟨areaIndex (2,5,7),true,(57219/500000)⟩, ⟨areaIndex (0,2,7),true,(136313/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(241231/1000000)⟩, ⟨areaIndex (4,7,8),true,(53483/250000)⟩, ⟨areaIndex (0,2,6),true,(1091/6250)⟩,
   ⟨areaIndex (4,6,7),true,(130147/1000000)⟩, ⟨areaIndex (2,4,6),true,(9181/62500)⟩, ⟨areaIndex (1,5,6),true,(62193/500000)⟩,
   ⟨areaIndex (2,4,5),true,(141051/1000000)⟩, ⟨areaIndex (0,3,7),true,(163523/1000000)⟩, ⟨areaIndex (0,2,3),true,(6931/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[115, 146, 24, 121, 5, 108, 94],⟨areaIndex (3,4,6),true,(13017/40000)⟩⟩, .regular ⟨.polynomial 27,[158, 102, 146, 126, 156, 0, 86],⟨areaIndex (0,4,6),true,(57849/500000)⟩⟩,
   .regular ⟨.polynomial 52,[50, 26, 18, 117, 20, 103, 97],⟨areaIndex (5,6,8),true,(212547/1000000)⟩⟩, .regular ⟨.polynomial 29,[149, 100, 111, 140, 146, 30, 95],⟨areaIndex (4,7,9),true,(20297/200000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 35, 115],⟨areaIndex (0,2,8),true,(19467/50000)⟩⟩, .regular ⟨.polynomial 54,[15, 142, 32],⟨areaIndex (0,3,9),true,(385969/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 38, 12],⟨areaIndex (0,4,7),true,(354787/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 145, 35],⟨areaIndex (0,4,8),true,(104057/250000)⟩⟩,
   .regular ⟨.polynomial 32,[44, 133, 15],⟨areaIndex (1,2,4),true,(102681/250000)⟩⟩, .regular ⟨.polynomial 55,[45, 17, 124],⟨areaIndex (1,2,5),true,(194107/500000)⟩⟩,
   .regular ⟨.polynomial 56,[135, 43, 16],⟨areaIndex (1,4,7),true,(351389/1000000)⟩⟩, .regular ⟨.polynomial 34,[19, 44, 32],⟨areaIndex (1,5,7),true,(36917/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(36917/100000)⟩, ⟨areaIndex (1,4,7),true,(351389/1000000)⟩, ⟨areaIndex (1,2,5),true,(194107/500000)⟩,
   ⟨areaIndex (1,2,4),true,(102681/250000)⟩, ⟨areaIndex (0,4,8),true,(104057/250000)⟩, ⟨areaIndex (0,4,7),true,(354787/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(385969/1000000)⟩, ⟨areaIndex (0,2,8),true,(19467/50000)⟩, ⟨areaIndex (4,7,9),true,(20297/200000)⟩,
   ⟨areaIndex (5,6,8),true,(212547/1000000)⟩, ⟨areaIndex (0,4,6),true,(57849/500000)⟩, ⟨areaIndex (3,4,6),true,(13017/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[129, 123, 16],⟨areaIndex (2,4,8),true,(99983/250000)⟩⟩, .regular ⟨.polynomial 57,[14, 124, 16],⟨areaIndex (2,5,8),true,(448669/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[119, 117, 18],⟨areaIndex (3,4,7),true,(99983/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,2,3, true⟩,[109, 130, 39, 20, 111, 58],⟨areaIndex (2,3,6),false,(315631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[110, 131, 40, 21, 162, 137, 124],⟨areaIndex (3,4,6),true,(175301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,7, true⟩,[111, 132, 41, 22, 10, 134, 43],⟨areaIndex (4,6,7),true,(138859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[112, 133, 42, 23, 10, 5, 117],⟨areaIndex (4,6,8),true,(7099/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[42, 130, 50, 21, 13, 137, 121],⟨areaIndex (3,7,9),true,(17189/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[113, 125, 12, 164, 40, 148, 9],⟨areaIndex (1,7,8),true,(15693/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[104, 2, 159, 19, 167, 165],⟨areaIndex (0,3,6),true,(125051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,3, false⟩,[105, 3, 160, 20, 179, 152, 101],⟨areaIndex (1,3,6),true,(60721/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[106, 4, 161, 21, 33, 8, 126],⟨areaIndex (3,6,7),true,(167007/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(167007/1000000)⟩, ⟨areaIndex (1,3,6),true,(60721/250000)⟩, ⟨areaIndex (0,3,6),true,(125051/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(15693/125000)⟩, ⟨areaIndex (3,7,9),true,(17189/125000)⟩, ⟨areaIndex (4,6,8),true,(7099/31250)⟩,
   ⟨areaIndex (4,6,7),true,(138859/1000000)⟩, ⟨areaIndex (3,4,6),true,(175301/500000)⟩, ⟨areaIndex (2,3,6),false,(315631/500000)⟩,
   ⟨areaIndex (3,4,7),true,(99983/250000)⟩, ⟨areaIndex (2,5,8),true,(448669/1000000)⟩, ⟨areaIndex (2,4,8),true,(99983/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[115, 20, 161, 17, 182, 15, 155],⟨areaIndex (1,2,7),true,(16023/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[107, 22, 163, 49, 183, 15, 38],⟨areaIndex (1,2,6),true,(3007/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,7, false⟩,[108, 23, 164, 50, 46, 14, 5],⟨areaIndex (1,6,7),true,(15083/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[117, 27, 155, 2, 181, 32, 5],⟨areaIndex (0,6,7),true,(23041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[118, 28, 156, 3, 180, 23, 172],⟨areaIndex (0,7,8),true,(82337/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[116, 140, 8, 4, 155, 38, 128],⟨areaIndex (4,5,7),true,(108877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 6,0,4, true⟩,[116, 13, 155, 7, 186, 176],⟨areaIndex (0,4,6),true,(116239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[15, 7, 144, 31, 189, 188, 185],⟨areaIndex (0,1,7),true,(55253/500000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 3, 143],⟨areaIndex (0,2,8),true,(393987/1000000)⟩⟩, .regular ⟨.polynomial 42,[126, 11, 2],⟨areaIndex (3,4,6),false,(273439/500000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 172, 15],⟨areaIndex (0,4,8),true,(436407/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 163, 35],⟨areaIndex (1,2,3),true,(181891/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(181891/500000)⟩, ⟨areaIndex (0,4,8),true,(436407/1000000)⟩, ⟨areaIndex (3,4,6),false,(273439/500000)⟩,
   ⟨areaIndex (0,2,8),true,(393987/1000000)⟩, ⟨areaIndex (0,1,7),true,(55253/500000)⟩, ⟨areaIndex (0,4,6),true,(116239/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(108877/1000000)⟩, ⟨areaIndex (0,7,8),true,(82337/500000)⟩, ⟨areaIndex (0,6,7),true,(23041/200000)⟩,
   ⟨areaIndex (1,6,7),true,(15083/100000)⟩, ⟨areaIndex (1,2,6),true,(3007/15625)⟩, ⟨areaIndex (1,2,7),true,(16023/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[10, 161, 43],⟨areaIndex (1,2,4),true,(54043/125000)⟩⟩, .regular ⟨.polynomial 46,[12, 16, 148],⟨areaIndex (1,2,8),true,(43341/125000)⟩⟩,
   .regular ⟨.polynomial 58,[163, 11, 20],⟨areaIndex (1,4,7),true,(382689/1000000)⟩⟩, .regular ⟨.polynomial 2,[185, 177, 183, 8, 122],⟨areaIndex (0,3,6),true,(62567/500000)⟩⟩,
   .regular ⟨.polynomial 47,[197, 161, 186, 4, 126],⟨areaIndex (0,2,3),true,(224611/500000)⟩⟩, .regular ⟨.polynomial 3,[198, 26, 187, 169, 127],⟨areaIndex (0,3,7),true,(167847/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[163, 143, 49, 150, 8],⟨areaIndex (2,4,5),true,(142999/1000000)⟩⟩, .regular ⟨.polynomial 8,[169, 3, 144, 200, 168, 188, 136],⟨areaIndex (1,5,6),true,(24893/200000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 4, 145, 3, 159, 190, 136],⟨areaIndex (2,4,6),true,(29581/200000)⟩⟩, .regular ⟨.polynomial 12,[9, 14, 166, 199, 8, 5, 131],⟨areaIndex (0,2,6),true,(22621/125000)⟩⟩,
   .regular ⟨.polynomial 16,[163, 125, 157, 176, 33, 174, 136],⟨areaIndex (4,7,8),true,(108569/500000)⟩⟩, .regular ⟨.polynomial 17,[48, 126, 158, 176, 33, 175, 137],⟨areaIndex (5,7,8),true,(1519/6250)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(1519/6250)⟩, ⟨areaIndex (4,7,8),true,(108569/500000)⟩, ⟨areaIndex (0,2,6),true,(22621/125000)⟩,
   ⟨areaIndex (2,4,6),true,(29581/200000)⟩, ⟨areaIndex (1,5,6),true,(24893/200000)⟩, ⟨areaIndex (2,4,5),true,(142999/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(167847/1000000)⟩, ⟨areaIndex (0,2,3),true,(224611/500000)⟩, ⟨areaIndex (0,3,6),true,(62567/500000)⟩,
   ⟨areaIndex (1,4,7),true,(382689/1000000)⟩, ⟨areaIndex (1,2,8),true,(43341/125000)⟩, ⟨areaIndex (1,2,4),true,(54043/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[205, 165, 194, 23, 204, 48, 134],⟨areaIndex (0,2,7),true,(34987/250000)⟩⟩, .regular ⟨.polynomial 50,[157, 0, 192, 49, 194, 166, 142],⟨areaIndex (2,5,7),true,(115227/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[196, 161, 155, 1, 194, 167, 133],⟨areaIndex (2,3,7),true,(143159/1000000)⟩⟩, .regular ⟨.polynomial 27,[208, 152, 196, 176, 206, 34, 136],⟨areaIndex (0,4,6),true,(7379/62500)⟩⟩,
   .regular ⟨.polynomial 52,[39, 76, 17, 167, 19, 153, 147],⟨areaIndex (5,6,8),true,(27879/125000)⟩⟩, .regular ⟨.polynomial 29,[199, 150, 161, 190, 196, 33, 145],⟨areaIndex (4,7,9),true,(51189/500000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 25, 165],⟨areaIndex (0,2,8),true,(198811/500000)⟩⟩, .regular ⟨.polynomial 54,[13, 192, 35],⟨areaIndex (0,3,9),true,(398359/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 28, 38],⟨areaIndex (0,4,7),true,(11629/31250)⟩⟩, .regular ⟨.polynomial 31,[5, 195, 38],⟨areaIndex (0,4,8),true,(54779/125000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 183, 13],⟨areaIndex (1,2,4),true,(433353/1000000)⟩⟩, .regular ⟨.polynomial 55,[33, 15, 174],⟨areaIndex (1,2,5),true,(409913/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(409913/1000000)⟩, ⟨areaIndex (1,2,4),true,(433353/1000000)⟩, ⟨areaIndex (0,4,8),true,(54779/125000)⟩,
   ⟨areaIndex (0,4,7),true,(11629/31250)⟩, ⟨areaIndex (0,3,9),true,(398359/1000000)⟩, ⟨areaIndex (0,2,8),true,(198811/500000)⟩,
   ⟨areaIndex (4,7,9),true,(51189/500000)⟩, ⟨areaIndex (5,6,8),true,(27879/125000)⟩, ⟨areaIndex (0,4,6),true,(7379/62500)⟩,
   ⟨areaIndex (2,3,7),true,(143159/1000000)⟩, ⟨areaIndex (2,5,7),true,(115227/1000000)⟩, ⟨areaIndex (0,2,7),true,(34987/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[177, 171, 13],⟨areaIndex (2,4,8),true,(201569/500000)⟩⟩, .regular ⟨.polynomial 57,[11, 172, 13],⟨areaIndex (2,5,8),true,(451267/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[167, 165, 15],⟨areaIndex (3,4,7),true,(201569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[157, 178, 87, 17, 5, 2, 162],⟨areaIndex (4,6,8),true,(231553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[87, 175, 35, 15, 8, 182, 166],⟨areaIndex (3,7,9),true,(27879/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[158, 170, 7, 209, 33, 193, 26],⟨areaIndex (1,7,8),true,(129247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,0,3, false⟩,[149, 2, 204, 14, 212, 210],⟨areaIndex (0,3,6),true,(15677/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[150, 3, 205, 15, 35, 28, 1],⟨areaIndex (1,6,7),true,(19527/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[151, 4, 206, 16, 26, 5, 171],⟨areaIndex (3,6,7),true,(169679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[160, 15, 206, 12, 227, 10, 200],⟨areaIndex (1,2,7),true,(13069/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[152, 17, 208, 94, 228, 10, 32],⟨areaIndex (1,2,6),true,(1241/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,6, true⟩,[161, 20, 199, 1, 225, 25, 4],⟨areaIndex (0,6,7),true,(5829/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(5829/50000)⟩, ⟨areaIndex (1,2,6),true,(1241/6250)⟩, ⟨areaIndex (1,2,7),true,(13069/100000)⟩,
   ⟨areaIndex (3,6,7),true,(169679/1000000)⟩, ⟨areaIndex (1,6,7),true,(19527/125000)⟩, ⟨areaIndex (0,3,6),true,(15677/125000)⟩,
   ⟨areaIndex (1,7,8),true,(129247/1000000)⟩, ⟨areaIndex (3,7,9),true,(27879/200000)⟩, ⟨areaIndex (4,6,8),true,(231553/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(201569/500000)⟩, ⟨areaIndex (2,5,8),true,(451267/1000000)⟩, ⟨areaIndex (2,4,8),true,(201569/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[162, 21, 200, 2, 224, 17, 216],⟨areaIndex (0,7,8),true,(166213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[162, 28, 198, 2, 163, 157],⟨areaIndex (2,3,6),false,(315481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[162, 189, 30, 3, 35, 191, 44],⟨areaIndex (4,6,7),true,(144833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[162, 186, 9, 5, 201, 32, 174],⟨areaIndex (4,5,7),true,(21953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[2, 7, 189, 25, 234, 233, 230],⟨areaIndex (0,1,7),true,(22103/200000)⟩⟩, .regular ⟨.polynomial 41,[28, 4, 188],⟨areaIndex (0,2,8),true,(399161/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[171, 11, 26],⟨areaIndex (3,4,6),false,(34043/62500)⟩⟩, .regular ⟨.polynomial 59,[27, 7, 4],⟨areaIndex (0,4,7),true,(379477/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[28, 218, 16],⟨areaIndex (0,4,8),true,(442617/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 209, 30],⟨areaIndex (1,2,3),true,(366849/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 207, 37],⟨areaIndex (1,2,4),true,(87893/200000)⟩⟩, .regular ⟨.polynomial 46,[13, 17, 194],⟨areaIndex (1,2,8),true,(352937/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(352937/1000000)⟩, ⟨areaIndex (1,2,4),true,(87893/200000)⟩, ⟨areaIndex (1,2,3),true,(366849/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(442617/1000000)⟩, ⟨areaIndex (0,4,7),true,(379477/1000000)⟩, ⟨areaIndex (3,4,6),false,(34043/62500)⟩,
   ⟨areaIndex (0,2,8),true,(399161/1000000)⟩, ⟨areaIndex (0,1,7),true,(22103/200000)⟩, ⟨areaIndex (4,5,7),true,(21953/200000)⟩,
   ⟨areaIndex (4,6,7),true,(144833/1000000)⟩, ⟨areaIndex (2,3,6),false,(315481/500000)⟩, ⟨areaIndex (0,7,8),true,(166213/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[209, 16, 9],⟨areaIndex (1,4,7),true,(394049/1000000)⟩⟩, .regular ⟨.polynomial 47,[242, 206, 231, 3, 171],⟨areaIndex (0,2,3),true,(14113/31250)⟩⟩,
   .regular ⟨.polynomial 3,[243, 23, 232, 214, 172],⟨areaIndex (0,3,7),true,(168611/1000000)⟩⟩, .regular ⟨.polynomial 48,[208, 188, 42, 195, 8],⟨areaIndex (2,4,5),true,(71873/500000)⟩⟩,
   .regular ⟨.polynomial 8,[214, 21, 189, 245, 213, 233, 181],⟨areaIndex (1,5,6),true,(24901/200000)⟩⟩, .regular ⟨.polynomial 9,[1, 22, 190, 3, 204, 235, 181],⟨areaIndex (2,4,6),true,(14833/100000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 38, 211, 244, 7, 23, 176],⟨areaIndex (0,2,6),true,(183263/1000000)⟩⟩, .regular ⟨.polynomial 16,[208, 170, 202, 221, 30, 219, 181],⟨areaIndex (4,7,8),true,(27213/125000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 171, 203, 221, 30, 220, 182],⟨areaIndex (5,7,8),true,(48733/200000)⟩⟩, .regular ⟨.polynomial 49,[250, 210, 239, 23, 249, 42, 179],⟨areaIndex (0,2,7),true,(70987/500000)⟩⟩,
   .regular ⟨.polynomial 50,[202, 0, 237, 43, 239, 211, 187],⟨areaIndex (2,5,7),true,(115533/1000000)⟩⟩, .regular ⟨.polynomial 23,[241, 206, 200, 1, 239, 212, 178],⟨areaIndex (2,3,7),true,(8967/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(8967/62500)⟩, ⟨areaIndex (2,5,7),true,(115533/1000000)⟩, ⟨areaIndex (0,2,7),true,(70987/500000)⟩,
   ⟨areaIndex (5,7,8),true,(48733/200000)⟩, ⟨areaIndex (4,7,8),true,(27213/125000)⟩, ⟨areaIndex (0,2,6),true,(183263/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(14833/100000)⟩, ⟨areaIndex (1,5,6),true,(24901/200000)⟩, ⟨areaIndex (2,4,5),true,(71873/500000)⟩,
   ⟨areaIndex (0,3,7),true,(168611/1000000)⟩, ⟨areaIndex (0,2,3),true,(14113/31250)⟩, ⟨areaIndex (1,4,7),true,(394049/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 52,[35, 120, 15, 211, 18, 197, 191],⟨areaIndex (5,6,8),true,(112761/500000)⟩⟩, .regular ⟨.polynomial 60,[218, 194, 205, 207, 9, 32, 140],⟨areaIndex (4,7,9),true,(102787/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 11, 2],⟨areaIndex (0,2,3),true,(454057/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 26, 210],⟨areaIndex (0,2,8),true,(401187/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[13, 237, 35],⟨areaIndex (0,3,9),true,(200503/500000)⟩⟩, .regular ⟨.polynomial 32,[30, 226, 11],⟨areaIndex (1,2,4),true,(43989/100000)⟩⟩,
   .regular ⟨.polynomial 55,[31, 13, 217],⟨areaIndex (1,2,5),true,(83213/200000)⟩⟩, .regular ⟨.polynomial 35,[220, 214, 11],⟨areaIndex (2,4,8),true,(50463/125000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 215, 11],⟨areaIndex (2,5,8),true,(226099/500000)⟩⟩, .regular ⟨.polynomial 37,[210, 208, 13],⟨areaIndex (3,4,7),true,(50463/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[200, 221, 130, 15, 25, 2, 205],⟨areaIndex (4,6,8),true,(232407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[130, 218, 34, 13, 6, 225, 209],⟨areaIndex (3,7,9),true,(139797/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(139797/1000000)⟩, ⟨areaIndex (4,6,8),true,(232407/1000000)⟩, ⟨areaIndex (3,4,7),true,(50463/125000)⟩,
   ⟨areaIndex (2,5,8),true,(226099/500000)⟩, ⟨areaIndex (2,4,8),true,(50463/125000)⟩, ⟨areaIndex (1,2,5),true,(83213/200000)⟩,
   ⟨areaIndex (1,2,4),true,(43989/100000)⟩, ⟨areaIndex (0,3,9),true,(200503/500000)⟩, ⟨areaIndex (0,2,8),true,(401187/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(454057/1000000)⟩, ⟨areaIndex (4,7,9),true,(102787/1000000)⟩, ⟨areaIndex (5,6,8),true,(112761/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[201, 213, 27, 252, 31, 236, 23],⟨areaIndex (1,7,8),true,(130589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[192, 2, 247, 57, 32, 24, 0],⟨areaIndex (1,6,7),true,(989/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,3,7, true⟩,[193, 3, 248, 58, 23, 4, 213],⟨areaIndex (3,6,7),true,(170167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[202, 13, 248, 31, 269, 9, 242],⟨areaIndex (1,2,7),true,(65707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[194, 15, 250, 136, 270, 9, 28],⟨areaIndex (1,2,6),true,(40183/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[203, 17, 241, 1, 265, 13, 257],⟨areaIndex (0,7,8),true,(33377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[203, 24, 239, 1, 204, 198],⟨areaIndex (2,3,6),false,(315363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[203, 230, 26, 2, 30, 232, 39],⟨areaIndex (4,6,7),true,(9189/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[203, 227, 7, 4, 270, 25, 254],⟨areaIndex (0,6,7),true,(58681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[204, 228, 8, 5, 243, 29, 216],⟨areaIndex (4,5,7),true,(55053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[3, 7, 231, 22, 276, 275, 272],⟨areaIndex (0,1,7),true,(110521/1000000)⟩⟩, .regular ⟨.polynomial 41,[25, 5, 230],⟨areaIndex (0,2,8),true,(401859/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(401859/1000000)⟩, ⟨areaIndex (0,1,7),true,(110521/1000000)⟩, ⟨areaIndex (4,5,7),true,(55053/500000)⟩,
   ⟨areaIndex (0,6,7),true,(58681/500000)⟩, ⟨areaIndex (4,6,7),true,(9189/62500)⟩, ⟨areaIndex (2,3,6),false,(315363/500000)⟩,
   ⟨areaIndex (0,7,8),true,(33377/200000)⟩, ⟨areaIndex (1,2,6),true,(40183/200000)⟩, ⟨areaIndex (1,2,7),true,(65707/500000)⟩,
   ⟨areaIndex (3,6,7),true,(170167/1000000)⟩, ⟨areaIndex (1,6,7),true,(989/6250)⟩, ⟨areaIndex (1,7,8),true,(130589/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 59,[68, 3, 4],⟨areaIndex (0,4,7),true,(7649/20000)⟩⟩, .regular ⟨.polynomial 43,[69, 259, 14],⟨areaIndex (0,4,8),true,(443471/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 250, 26],⟨areaIndex (1,2,3),true,(183943/500000)⟩⟩, .regular ⟨.polynomial 45,[10, 248, 33],⟨areaIndex (1,2,4),true,(88449/200000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 35, 239],⟨areaIndex (1,2,5),true,(20921/50000)⟩⟩, .regular ⟨.polynomial 46,[13, 16, 236],⟨areaIndex (1,2,8),true,(355003/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[251, 16, 10],⟨areaIndex (1,4,7),true,(49783/125000)⟩⟩, .regular ⟨.polynomial 3,[284, 21, 273, 255, 213],⟨areaIndex (0,3,7),true,(84373/500000)⟩⟩,
   .regular ⟨.polynomial 48,[249, 229, 38, 236, 49],⟨areaIndex (2,4,5),true,(143819/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 62, 230, 30, 244, 275, 221],⟨areaIndex (2,4,6),true,(148611/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 78, 251, 284, 6, 63, 216],⟨areaIndex (0,2,6),true,(183793/1000000)⟩⟩, .regular ⟨.polynomial 16,[248, 210, 242, 261, 27, 259, 221],⟨areaIndex (4,7,8),true,(54451/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(54451/250000)⟩, ⟨areaIndex (0,2,6),true,(183793/1000000)⟩, ⟨areaIndex (2,4,6),true,(148611/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(143819/1000000)⟩, ⟨areaIndex (0,3,7),true,(84373/500000)⟩, ⟨areaIndex (1,4,7),true,(49783/125000)⟩,
   ⟨areaIndex (1,2,8),true,(355003/1000000)⟩, ⟨areaIndex (1,2,5),true,(20921/50000)⟩, ⟨areaIndex (1,2,4),true,(88449/200000)⟩,
   ⟨areaIndex (1,2,3),true,(183943/500000)⟩, ⟨areaIndex (0,4,8),true,(443471/1000000)⟩, ⟨areaIndex (0,4,7),true,(7649/20000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[37, 211, 243, 261, 27, 260, 222],⟨areaIndex (5,7,8),true,(121947/500000)⟩⟩, .regular ⟨.polynomial 21,[287, 28, 271, 8, 285, 248, 227],⟨areaIndex (1,6,8),true,(82897/500000)⟩⟩,
   .regular ⟨.polynomial 49,[291, 251, 280, 22, 290, 38, 220],⟨areaIndex (0,2,7),true,(71289/500000)⟩⟩, .regular ⟨.polynomial 50,[243, 0, 278, 39, 280, 252, 228],⟨areaIndex (2,5,7),true,(115641/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[282, 247, 241, 1, 280, 253, 219],⟨areaIndex (2,3,7),true,(28713/200000)⟩⟩, .regular ⟨.polynomial 52,[33, 161, 15, 252, 17, 238, 232],⟨areaIndex (5,6,8),true,(226191/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[259, 235, 246, 248, 9, 30, 181],⟨areaIndex (4,7,9),true,(51431/500000)⟩⟩, .regular ⟨.polynomial 61,[4, 11, 2],⟨areaIndex (0,2,3),true,(454889/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 164, 255],⟨areaIndex (0,2,5),true,(216323/500000)⟩⟩, .regular ⟨.polynomial 53,[6, 27, 252],⟨areaIndex (0,2,8),true,(402463/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 279, 34],⟨areaIndex (0,3,9),true,(401543/1000000)⟩⟩, .regular ⟨.polynomial 64,[167, 281, 5],⟨areaIndex (0,5,8),true,(118761/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(118761/250000)⟩, ⟨areaIndex (0,3,9),true,(401543/1000000)⟩, ⟨areaIndex (0,2,8),true,(402463/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(216323/500000)⟩, ⟨areaIndex (0,2,3),true,(454889/1000000)⟩, ⟨areaIndex (4,7,9),true,(51431/500000)⟩,
   ⟨areaIndex (5,6,8),true,(226191/1000000)⟩, ⟨areaIndex (2,3,7),true,(28713/200000)⟩, ⟨areaIndex (2,5,7),true,(115641/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(71289/500000)⟩, ⟨areaIndex (1,6,8),true,(82897/500000)⟩, ⟨areaIndex (5,7,8),true,(121947/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[31, 269, 14],⟨areaIndex (1,2,4),true,(221263/500000)⟩⟩, .regular ⟨.polynomial 35,[262, 256, 13],⟨areaIndex (2,4,8),true,(100951/250000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 257, 13],⟨areaIndex (2,5,8),true,(90507/200000)⟩⟩, .regular ⟨.polynomial 37,[252, 250, 15],⟨areaIndex (3,4,7),true,(100951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[242, 263, 172, 17, 26, 2, 247],⟨areaIndex (4,6,8),true,(232571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[172, 260, 35, 14, 6, 267, 251],⟨areaIndex (3,7,9),true,(139879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[243, 255, 28, 294, 31, 278, 23],⟨areaIndex (1,7,8),true,(131087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[243, 255, 7, 295, 10, 194],⟨areaIndex (2,5,8),false,(658211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[235, 3, 290, 100, 33, 25, 1],⟨areaIndex (1,6,7),true,(9937/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[244, 14, 290, 32, 311, 8, 284],⟨areaIndex (1,2,7),true,(26341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[236, 16, 292, 178, 312, 29, 28],⟨areaIndex (1,2,6),true,(100871/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[245, 18, 283, 1, 307, 13, 299],⟨areaIndex (0,7,8),true,(167123/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(167123/1000000)⟩, ⟨areaIndex (1,2,6),true,(100871/500000)⟩, ⟨areaIndex (1,2,7),true,(26341/200000)⟩,
   ⟨areaIndex (1,6,7),true,(9937/62500)⟩, ⟨areaIndex (2,5,8),false,(658211/1000000)⟩, ⟨areaIndex (1,7,8),true,(131087/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(139879/1000000)⟩, ⟨areaIndex (4,6,8),true,(232571/1000000)⟩, ⟨areaIndex (3,4,7),true,(100951/250000)⟩,
   ⟨areaIndex (2,5,8),true,(90507/200000)⟩, ⟨areaIndex (2,4,8),true,(100951/250000)⟩, ⟨areaIndex (1,2,4),true,(221263/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[245, 26, 281, 1, 246, 240],⟨areaIndex (2,3,6),false,(63057/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[245, 272, 68, 2, 30, 274, 39],⟨areaIndex (4,6,7),true,(147841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[245, 269, 7, 4, 312, 27, 296],⟨areaIndex (0,6,7),true,(117599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[246, 270, 8, 5, 285, 30, 258],⟨areaIndex (4,5,7),true,(55089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[201, 11, 26, 285, 288, 12, 263],⟨areaIndex (3,6,7),true,(42583/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[4, 0, 274, 24, 319, 318, 315],⟨areaIndex (0,1,7),true,(55263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[10, 29, 273, 26, 257, 305, 245],⟨areaIndex (0,4,7),false,(260019/500000)⟩⟩, .regular ⟨.polynomial 41,[28, 7, 274],⟨areaIndex (0,2,8),true,(402701/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[112, 5, 6],⟨areaIndex (0,4,7),true,(23969/62500)⟩⟩, .regular ⟨.polynomial 43,[113, 303, 16],⟨areaIndex (0,4,8),true,(88727/200000)⟩⟩,
   .regular ⟨.polynomial 44,[12, 294, 29],⟨areaIndex (1,2,3),true,(36827/100000)⟩⟩, .regular ⟨.polynomial 45,[12, 292, 37],⟨areaIndex (1,2,4),true,(443353/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(443353/1000000)⟩, ⟨areaIndex (1,2,3),true,(36827/100000)⟩, ⟨areaIndex (0,4,8),true,(88727/200000)⟩,
   ⟨areaIndex (0,4,7),true,(23969/62500)⟩, ⟨areaIndex (0,2,8),true,(402701/1000000)⟩, ⟨areaIndex (0,4,7),false,(260019/500000)⟩,
   ⟨areaIndex (0,1,7),true,(55263/500000)⟩, ⟨areaIndex (3,6,7),true,(42583/250000)⟩, ⟨areaIndex (4,5,7),true,(55089/500000)⟩,
   ⟨areaIndex (0,6,7),true,(117599/1000000)⟩, ⟨areaIndex (4,6,7),true,(147841/1000000)⟩, ⟨areaIndex (2,3,6),false,(63057/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 62,[13, 79, 283],⟨areaIndex (1,2,5),true,(419247/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 18, 280],⟨areaIndex (1,2,8),true,(22237/62500)⟩⟩,
   .regular ⟨.polynomial 58,[295, 17, 12],⟨areaIndex (1,4,7),true,(399833/1000000)⟩⟩, .regular ⟨.polynomial 3,[328, 23, 317, 299, 257],⟨areaIndex (0,3,7),true,(16877/100000)⟩⟩,
   .regular ⟨.polynomial 48,[293, 273, 42, 280, 93],⟨areaIndex (2,4,5),true,(143867/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 106, 274, 33, 288, 319, 265],⟨areaIndex (2,4,6),true,(14871/100000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 122, 295, 328, 6, 107, 260],⟨areaIndex (0,2,6),true,(23/125)⟩⟩, .regular ⟨.polynomial 16,[292, 254, 286, 305, 29, 303, 265],⟨areaIndex (4,7,8),true,(217821/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[40, 255, 287, 305, 29, 304, 266],⟨areaIndex (5,7,8),true,(30497/125000)⟩⟩, .regular ⟨.polynomial 21,[331, 30, 315, 8, 329, 292, 271],⟨areaIndex (1,6,8),true,(8299/50000)⟩⟩,
   .regular ⟨.polynomial 49,[335, 295, 324, 24, 334, 41, 264],⟨areaIndex (0,2,7),true,(142817/1000000)⟩⟩, .regular ⟨.polynomial 50,[287, 0, 322, 42, 324, 296, 272],⟨areaIndex (2,5,7),true,(723/6250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(723/6250)⟩, ⟨areaIndex (0,2,7),true,(142817/1000000)⟩, ⟨areaIndex (1,6,8),true,(8299/50000)⟩,
   ⟨areaIndex (5,7,8),true,(30497/125000)⟩, ⟨areaIndex (4,7,8),true,(217821/1000000)⟩, ⟨areaIndex (0,2,6),true,(23/125)⟩,
   ⟨areaIndex (2,4,6),true,(14871/100000)⟩, ⟨areaIndex (2,4,5),true,(143867/1000000)⟩, ⟨areaIndex (0,3,7),true,(16877/100000)⟩,
   ⟨areaIndex (1,4,7),true,(399833/1000000)⟩, ⟨areaIndex (1,2,8),true,(22237/62500)⟩, ⟨areaIndex (1,2,5),true,(419247/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[326, 291, 285, 1, 324, 297, 263],⟨areaIndex (2,3,7),true,(71801/500000)⟩⟩, .regular ⟨.polynomial 65,[337, 284, 10, 325, 19, 286, 18],⟨areaIndex (1,3,8),true,(3471/31250)⟩⟩,
   .regular ⟨.polynomial 52,[36, 206, 16, 297, 18, 283, 277],⟨areaIndex (5,6,8),true,(45273/200000)⟩⟩, .regular ⟨.polynomial 60,[304, 280, 291, 293, 10, 33, 226],⟨areaIndex (4,7,9),true,(102883/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[5, 12, 3],⟨areaIndex (0,2,3),true,(455189/1000000)⟩⟩, .regular ⟨.polynomial 63,[10, 209, 300],⟨areaIndex (0,2,5),true,(432853/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 30, 297],⟨areaIndex (0,2,8),true,(20147/50000)⟩⟩, .regular ⟨.polynomial 54,[15, 324, 37],⟨areaIndex (0,3,9),true,(401649/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[212, 326, 5],⟨areaIndex (0,5,8),true,(237609/500000)⟩⟩, .regular ⟨.polynomial 32,[34, 314, 15],⟨areaIndex (1,2,4),true,(110863/250000)⟩⟩,
   .regular ⟨.polynomial 66,[315, 12, 41],⟨areaIndex (1,4,8),true,(491551/1000000)⟩⟩, .regular ⟨.polynomial 35,[308, 302, 15],⟨areaIndex (2,4,8),true,(403821/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(403821/1000000)⟩, ⟨areaIndex (1,4,8),true,(491551/1000000)⟩, ⟨areaIndex (1,2,4),true,(110863/250000)⟩,
   ⟨areaIndex (0,5,8),true,(237609/500000)⟩, ⟨areaIndex (0,3,9),true,(401649/1000000)⟩, ⟨areaIndex (0,2,8),true,(20147/50000)⟩,
   ⟨areaIndex (0,2,5),true,(432853/1000000)⟩, ⟨areaIndex (0,2,3),true,(455189/1000000)⟩, ⟨areaIndex (4,7,9),true,(102883/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(45273/200000)⟩, ⟨areaIndex (1,3,8),true,(3471/31250)⟩, ⟨areaIndex (2,3,7),true,(71801/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 57,[12, 303, 15],⟨areaIndex (2,5,8),true,(28291/62500)⟩⟩, .regular ⟨.polynomial 37,[298, 296, 17],⟨areaIndex (3,4,7),true,(403821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[288, 309, 218, 19, 28, 2, 293],⟨areaIndex (4,6,8),true,(116301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[218, 306, 39, 16, 7, 313, 297],⟨areaIndex (3,7,9),true,(27979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[289, 301, 30, 340, 34, 324, 25],⟨areaIndex (1,7,8),true,(16409/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[289, 301, 8, 341, 11, 240],⟨areaIndex (2,5,8),false,(164547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[281, 3, 336, 146, 36, 27, 1],⟨areaIndex (1,6,7),true,(79637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[290, 15, 336, 34, 357, 9, 330],⟨areaIndex (1,2,7),true,(4119/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[282, 17, 338, 224, 358, 31, 30],⟨areaIndex (1,2,6),true,(3157/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[291, 20, 329, 1, 353, 14, 345],⟨areaIndex (0,7,8),true,(41803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[291, 28, 327, 1, 292, 286],⟨areaIndex (2,3,6),false,(126103/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[291, 318, 114, 2, 32, 320, 43],⟨areaIndex (4,6,7),true,(148127/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(148127/1000000)⟩, ⟨areaIndex (2,3,6),false,(126103/200000)⟩, ⟨areaIndex (0,7,8),true,(41803/250000)⟩,
   ⟨areaIndex (1,2,6),true,(3157/15625)⟩, ⟨areaIndex (1,2,7),true,(4119/31250)⟩, ⟨areaIndex (1,6,7),true,(79637/500000)⟩,
   ⟨areaIndex (2,5,8),false,(164547/250000)⟩, ⟨areaIndex (1,7,8),true,(16409/125000)⟩, ⟨areaIndex (3,7,9),true,(27979/200000)⟩,
   ⟨areaIndex (4,6,8),true,(116301/500000)⟩, ⟨areaIndex (3,4,7),true,(403821/1000000)⟩, ⟨areaIndex (2,5,8),true,(28291/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[291, 315, 7, 4, 358, 29, 342],⟨areaIndex (0,6,7),true,(117689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[292, 316, 8, 5, 331, 32, 304],⟨areaIndex (4,5,7),true,(11021/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[292, 311, 15, 24, 364, 302, 301],⟨areaIndex (0,2,8),false,(153023/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[248, 12, 29, 332, 335, 13, 310],⟨areaIndex (3,6,7),true,(170423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[5, 0, 321, 27, 366, 365, 362],⟨areaIndex (0,1,7),true,(110527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[11, 32, 320, 29, 304, 352, 292],⟨areaIndex (0,4,7),false,(520033/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 8, 321],⟨areaIndex (0,2,8),true,(403029/1000000)⟩⟩, .regular ⟨.polynomial 59,[159, 6, 7],⟨areaIndex (0,4,7),true,(9597/25000)⟩⟩,
   .regular ⟨.polynomial 43,[160, 350, 17],⟨areaIndex (0,4,8),true,(221833/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 341, 32],⟨areaIndex (1,2,3),true,(36841/100000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 339, 40],⟨areaIndex (1,2,4),true,(221879/500000)⟩⟩, .regular ⟨.polynomial 62,[14, 126, 330],⟨areaIndex (1,2,5),true,(419553/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(419553/1000000)⟩, ⟨areaIndex (1,2,4),true,(221879/500000)⟩, ⟨areaIndex (1,2,3),true,(36841/100000)⟩,
   ⟨areaIndex (0,4,8),true,(221833/500000)⟩, ⟨areaIndex (0,4,7),true,(9597/25000)⟩, ⟨areaIndex (0,2,8),true,(403029/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(520033/1000000)⟩, ⟨areaIndex (0,1,7),true,(110527/1000000)⟩, ⟨areaIndex (3,6,7),true,(170423/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(153023/250000)⟩, ⟨areaIndex (4,5,7),true,(11021/100000)⟩, ⟨areaIndex (0,6,7),true,(117689/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[16, 19, 327],⟨areaIndex (1,2,8),true,(4451/12500)⟩⟩, .regular ⟨.polynomial 58,[342, 18, 13],⟨areaIndex (1,4,7),true,(400401/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[375, 24, 364, 346, 304],⟨areaIndex (0,3,7),true,(84387/500000)⟩⟩, .regular ⟨.polynomial 48,[340, 320, 45, 327, 140],⟨areaIndex (2,4,5),true,(35971/250000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 153, 321, 35, 335, 366, 312],⟨areaIndex (2,4,6),true,(74373/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 169, 342, 375, 6, 154, 307],⟨areaIndex (0,2,6),true,(46019/250000)⟩⟩,
   .regular ⟨.polynomial 16,[339, 40, 333, 352, 30, 350, 312],⟨areaIndex (4,7,8),true,(217831/1000000)⟩⟩, .regular ⟨.polynomial 17,[43, 41, 334, 352, 30, 351, 313],⟨areaIndex (5,7,8),true,(122007/500000)⟩⟩,
   .regular ⟨.polynomial 21,[378, 31, 362, 8, 376, 339, 318],⟨areaIndex (1,6,8),true,(166049/1000000)⟩⟩, .regular ⟨.polynomial 49,[382, 342, 371, 25, 381, 44, 311],⟨areaIndex (0,2,7),true,(71451/500000)⟩⟩,
   .regular ⟨.polynomial 50,[334, 0, 369, 45, 371, 343, 319],⟨areaIndex (2,5,7),true,(57847/500000)⟩⟩, .regular ⟨.polynomial 23,[373, 338, 332, 1, 371, 344, 310],⟨areaIndex (2,3,7),true,(28723/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(28723/200000)⟩, ⟨areaIndex (2,5,7),true,(57847/500000)⟩, ⟨areaIndex (0,2,7),true,(71451/500000)⟩,
   ⟨areaIndex (1,6,8),true,(166049/1000000)⟩, ⟨areaIndex (5,7,8),true,(122007/500000)⟩, ⟨areaIndex (4,7,8),true,(217831/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(46019/250000)⟩, ⟨areaIndex (2,4,6),true,(74373/500000)⟩, ⟨areaIndex (2,4,5),true,(35971/250000)⟩,
   ⟨areaIndex (0,3,7),true,(84387/500000)⟩, ⟨areaIndex (1,4,7),true,(400401/1000000)⟩, ⟨areaIndex (1,2,8),true,(4451/12500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 65,[384, 331, 10, 372, 19, 333, 18],⟨areaIndex (1,3,8),true,(4447/40000)⟩⟩, .regular ⟨.polynomial 52,[37, 253, 16, 344, 18, 330, 324],⟨areaIndex (5,6,8),true,(226423/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[351, 327, 338, 340, 10, 34, 273],⟨areaIndex (4,7,9),true,(12861/125000)⟩⟩, .regular ⟨.polynomial 61,[5, 12, 3],⟨areaIndex (0,2,3),true,(455291/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[10, 256, 347],⟨areaIndex (0,2,5),true,(432929/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 31, 344],⟨areaIndex (0,2,8),true,(201557/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 371, 38],⟨areaIndex (0,3,9),true,(401669/1000000)⟩⟩, .regular ⟨.polynomial 64,[259, 373, 5],⟨areaIndex (0,5,8),true,(118819/250000)⟩⟩,
   .regular ⟨.polynomial 32,[35, 361, 15],⟨areaIndex (1,2,4),true,(221897/500000)⟩⟩, .regular ⟨.polynomial 66,[362, 12, 42],⟨areaIndex (1,4,8),true,(491651/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[355, 349, 15],⟨areaIndex (2,4,8),true,(403831/1000000)⟩⟩, .regular ⟨.polynomial 37,[344, 342, 16],⟨areaIndex (3,4,7),true,(403831/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(403831/1000000)⟩, ⟨areaIndex (2,4,8),true,(403831/1000000)⟩, ⟨areaIndex (1,4,8),true,(491651/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(221897/500000)⟩, ⟨areaIndex (0,5,8),true,(118819/250000)⟩, ⟨areaIndex (0,3,9),true,(401669/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(201557/500000)⟩, ⟨areaIndex (0,2,5),true,(432929/1000000)⟩, ⟨areaIndex (0,2,3),true,(455291/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12861/125000)⟩, ⟨areaIndex (5,6,8),true,(226423/1000000)⟩, ⟨areaIndex (1,3,8),true,(4447/40000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[334, 355, 264, 18, 27, 1, 339],⟨areaIndex (4,6,8),true,(23261/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[34, 352, 39, 15, 6, 359, 343],⟨areaIndex (3,7,9),true,(69949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[335, 347, 29, 386, 33, 370, 24],⟨areaIndex (1,7,8),true,(131339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[335, 347, 7, 387, 10, 286],⟨areaIndex (2,5,8),false,(658179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[327, 3, 382, 192, 35, 26, 1],⟨areaIndex (1,6,7),true,(9961/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[336, 14, 382, 33, 403, 8, 376],⟨areaIndex (1,2,7),true,(65923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[328, 16, 384, 270, 404, 30, 29],⟨areaIndex (1,2,6),true,(2527/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[337, 19, 375, 1, 399, 13, 391],⟨areaIndex (0,7,8),true,(41811/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 6,2,3, true⟩,[337, 27, 373, 1, 338, 332],⟨areaIndex (2,3,6),false,(126099/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[337, 364, 160, 2, 31, 366, 43],⟨areaIndex (4,6,7),true,(18529/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[337, 361, 7, 4, 404, 28, 388],⟨areaIndex (0,6,7),true,(117723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[338, 362, 8, 5, 377, 31, 350],⟨areaIndex (4,5,7),true,(55111/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(55111/500000)⟩, ⟨areaIndex (0,6,7),true,(117723/1000000)⟩, ⟨areaIndex (4,6,7),true,(18529/125000)⟩,
   ⟨areaIndex (2,3,6),false,(126099/200000)⟩, ⟨areaIndex (0,7,8),true,(41811/250000)⟩, ⟨areaIndex (1,2,6),true,(2527/12500)⟩,
   ⟨areaIndex (1,2,7),true,(65923/500000)⟩, ⟨areaIndex (1,6,7),true,(9961/62500)⟩, ⟨areaIndex (2,5,8),false,(658179/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(131339/1000000)⟩, ⟨areaIndex (3,7,9),true,(69949/500000)⟩, ⟨areaIndex (4,6,8),true,(23261/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[338, 357, 14, 23, 410, 348, 347],⟨areaIndex (0,2,8),false,(612083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 6,3,7, true⟩,[294, 12, 28, 378, 381, 13, 356],⟨areaIndex (3,6,7),true,(170457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[5, 0, 367, 26, 412, 411, 408],⟨areaIndex (0,1,7),true,(1727/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[11, 31, 366, 28, 350, 398, 338],⟨areaIndex (0,4,7),false,(520031/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 8, 367],⟨areaIndex (0,2,8),true,(201573/500000)⟩⟩, .regular ⟨.polynomial 59,[205, 6, 7],⟨areaIndex (0,4,7),true,(384019/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[206, 396, 17],⟨areaIndex (0,4,8),true,(221837/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 387, 31],⟨areaIndex (1,2,3),true,(368461/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 385, 39],⟨areaIndex (1,2,4),true,(221953/500000)⟩⟩, .regular ⟨.polynomial 62,[14, 172, 376],⟨areaIndex (1,2,5),true,(83933/200000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 19, 373],⟨areaIndex (1,2,8),true,(71237/200000)⟩⟩, .regular ⟨.polynomial 58,[388, 18, 13],⟨areaIndex (1,4,7),true,(12519/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(12519/31250)⟩, ⟨areaIndex (1,2,8),true,(71237/200000)⟩, ⟨areaIndex (1,2,5),true,(83933/200000)⟩,
   ⟨areaIndex (1,2,4),true,(221953/500000)⟩, ⟨areaIndex (1,2,3),true,(368461/1000000)⟩, ⟨areaIndex (0,4,8),true,(221837/500000)⟩,
   ⟨areaIndex (0,4,7),true,(384019/1000000)⟩, ⟨areaIndex (0,2,8),true,(201573/500000)⟩, ⟨areaIndex (0,4,7),false,(520031/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1727/15625)⟩, ⟨areaIndex (3,6,7),true,(170457/1000000)⟩, ⟨areaIndex (0,2,8),false,(612083/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 3,[421, 24, 410, 392, 350],⟨areaIndex (0,3,7),true,(21097/125000)⟩⟩, .regular ⟨.polynomial 48,[386, 366, 44, 373, 186],⟨areaIndex (2,4,5),true,(14389/100000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 199, 367, 34, 381, 412, 358],⟨areaIndex (2,4,6),true,(74379/500000)⟩⟩, .regular ⟨.polynomial 12,[7, 215, 388, 421, 6, 200, 353],⟨areaIndex (0,2,6),true,(23013/125000)⟩⟩,
   .regular ⟨.polynomial 16,[385, 39, 379, 398, 29, 396, 358],⟨areaIndex (4,7,8),true,(217851/1000000)⟩⟩, .regular ⟨.polynomial 49,[426, 386, 415, 23, 425, 41, 355],⟨areaIndex (0,2,7),true,(142933/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[416, 381, 375, 0, 414, 387, 353],⟨areaIndex (2,3,7),true,(7181/50000)⟩⟩, .regular ⟨.polynomial 65,[427, 374, 7, 415, 16, 376, 15],⟨areaIndex (1,3,8),true,(111213/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[33, 296, 13, 387, 15, 373, 367],⟨areaIndex (5,6,8),true,(56611/250000)⟩⟩, .regular ⟨.polynomial 60,[394, 370, 381, 383, 7, 31, 316],⟨areaIndex (4,7,9),true,(102889/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 9, 3],⟨areaIndex (0,2,3),true,(455329/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 27, 386],⟨areaIndex (0,2,8),true,(403177/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(403177/1000000)⟩, ⟨areaIndex (0,2,3),true,(455329/1000000)⟩, ⟨areaIndex (4,7,9),true,(102889/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(56611/250000)⟩, ⟨areaIndex (1,3,8),true,(111213/1000000)⟩, ⟨areaIndex (2,3,7),true,(7181/50000)⟩,
   ⟨areaIndex (0,2,7),true,(142933/1000000)⟩, ⟨areaIndex (4,7,8),true,(217851/1000000)⟩, ⟨areaIndex (0,2,6),true,(23013/125000)⟩,
   ⟨areaIndex (2,4,6),true,(74379/500000)⟩, ⟨areaIndex (2,4,5),true,(14389/100000)⟩, ⟨areaIndex (0,3,7),true,(21097/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 54,[11, 413, 34],⟨areaIndex (0,3,9),true,(200837/500000)⟩⟩, .regular ⟨.polynomial 32,[30, 402, 10],⟨areaIndex (1,2,4),true,(221959/500000)⟩⟩,
   .regular ⟨.polynomial 35,[395, 389, 9],⟨areaIndex (2,4,8),true,(403851/1000000)⟩⟩, .regular ⟨.polynomial 37,[384, 382, 10],⟨areaIndex (3,4,7),true,(403851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[374, 395, 304, 12, 21, 1, 379],⟨areaIndex (4,6,8),true,(29077/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[28, 392, 33, 11, 4, 399, 383],⟨areaIndex (3,7,9),true,(139899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[375, 387, 23, 426, 27, 410, 18],⟨areaIndex (1,7,8),true,(32841/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[366, 2, 421, 231, 28, 19, 0],⟨areaIndex (1,6,7),true,(159413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[375, 10, 421, 26, 442, 6, 415],⟨areaIndex (1,2,7),true,(6593/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[367, 12, 423, 309, 443, 23, 22],⟨areaIndex (1,2,6),true,(202201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[376, 15, 414, 1, 438, 10, 430],⟨areaIndex (0,7,8),true,(20907/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[375, 402, 198, 1, 23, 404, 35],⟨areaIndex (4,6,7),true,(148271/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(148271/1000000)⟩, ⟨areaIndex (0,7,8),true,(20907/125000)⟩, ⟨areaIndex (1,2,6),true,(202201/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(6593/50000)⟩, ⟨areaIndex (1,6,7),true,(159413/1000000)⟩, ⟨areaIndex (1,7,8),true,(32841/250000)⟩,
   ⟨areaIndex (3,7,9),true,(139899/1000000)⟩, ⟨areaIndex (4,6,8),true,(29077/125000)⟩, ⟨areaIndex (3,4,7),true,(403851/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(403851/1000000)⟩, ⟨areaIndex (1,2,4),true,(221959/500000)⟩, ⟨areaIndex (0,3,9),true,(200837/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[375, 399, 5, 3, 442, 20, 426],⟨areaIndex (0,6,7),true,(23547/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[376, 400, 6, 4, 415, 23, 388],⟨areaIndex (4,5,7),true,(55113/500000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 3, 401],⟨areaIndex (0,2,8),true,(403189/1000000)⟩⟩, .regular ⟨.polynomial 59,[239, 2, 3],⟨areaIndex (0,4,7),true,(38407/100000)⟩⟩,
   .regular ⟨.polynomial 43,[240, 430, 11],⟨areaIndex (0,4,8),true,(2773/6250)⟩⟩, .regular ⟨.polynomial 44,[8, 421, 22],⟨areaIndex (1,2,3),true,(2303/6250)⟩⟩,
   .regular ⟨.polynomial 45,[8, 419, 27],⟨areaIndex (1,2,4),true,(443959/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 206, 410],⟨areaIndex (1,2,5),true,(209853/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 13, 407],⟨areaIndex (1,2,8),true,(5566/15625)⟩⟩, .regular ⟨.polynomial 58,[422, 13, 9],⟨areaIndex (1,4,7),true,(100171/250000)⟩⟩,
   .regular ⟨.polynomial 3,[455, 18, 444, 426, 384],⟨areaIndex (0,3,7),true,(168781/1000000)⟩⟩, .regular ⟨.polynomial 48,[420, 400, 32, 407, 220],⟨areaIndex (2,4,5),true,(35973/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(35973/250000)⟩, ⟨areaIndex (0,3,7),true,(168781/1000000)⟩, ⟨areaIndex (1,4,7),true,(100171/250000)⟩,
   ⟨areaIndex (1,2,8),true,(5566/15625)⟩, ⟨areaIndex (1,2,5),true,(209853/500000)⟩, ⟨areaIndex (1,2,4),true,(443959/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2303/6250)⟩, ⟨areaIndex (0,4,8),true,(2773/6250)⟩, ⟨areaIndex (0,4,7),true,(38407/100000)⟩,
   ⟨areaIndex (0,2,8),true,(403189/1000000)⟩, ⟨areaIndex (4,5,7),true,(55113/500000)⟩, ⟨areaIndex (0,6,7),true,(23547/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 9,[0, 233, 401, 25, 415, 446, 392],⟨areaIndex (2,4,6),true,(148763/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 249, 422, 455, 6, 234, 387],⟨areaIndex (0,2,6),true,(92057/500000)⟩⟩,
   .regular ⟨.polynomial 16,[419, 30, 413, 432, 23, 430, 392],⟨areaIndex (4,7,8),true,(217861/1000000)⟩⟩, .regular ⟨.polynomial 49,[460, 420, 449, 18, 459, 32, 389],⟨areaIndex (0,2,7),true,(4467/31250)⟩⟩,
   .regular ⟨.polynomial 23,[450, 415, 409, 0, 448, 421, 387],⟨areaIndex (2,3,7),true,(71811/500000)⟩⟩, .regular ⟨.polynomial 67,[30, 406, 426, 329, 451, 420, 400],⟨areaIndex (3,5,6),true,(343679/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 330, 13, 421, 15, 407, 401],⟨areaIndex (5,6,8),true,(28307/125000)⟩⟩, .regular ⟨.polynomial 60,[428, 404, 415, 417, 7, 25, 350],⟨areaIndex (4,7,9),true,(10289/100000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 9, 3],⟨areaIndex (0,2,3),true,(455347/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 22, 420],⟨areaIndex (0,2,8),true,(252/625)⟩⟩,
   .regular ⟨.polynomial 32,[24, 435, 9],⟨areaIndex (1,2,4),true,(110991/250000)⟩⟩, .regular ⟨.polynomial 35,[428, 422, 8],⟨areaIndex (2,4,8),true,(403861/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(403861/1000000)⟩, ⟨areaIndex (1,2,4),true,(110991/250000)⟩, ⟨areaIndex (0,2,8),true,(252/625)⟩,
   ⟨areaIndex (0,2,3),true,(455347/1000000)⟩, ⟨areaIndex (4,7,9),true,(10289/100000)⟩, ⟨areaIndex (5,6,8),true,(28307/125000)⟩,
   ⟨areaIndex (3,5,6),true,(343679/1000000)⟩, ⟨areaIndex (2,3,7),true,(71811/500000)⟩, ⟨areaIndex (0,2,7),true,(4467/31250)⟩,
   ⟨areaIndex (4,7,8),true,(217861/1000000)⟩, ⟨areaIndex (0,2,6),true,(92057/500000)⟩, ⟨areaIndex (2,4,6),true,(148763/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 37,[417, 415, 9],⟨areaIndex (3,4,7),true,(403861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,4,8, true⟩,[407, 428, 337, 11, 20, 1, 412],⟨areaIndex (4,6,8),true,(11631/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[407, 419, 21, 458, 59, 442, 16],⟨areaIndex (1,7,8),true,(131373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,4), 6,1,7, false⟩,[398, 1, 453, 263, 60, 17, 0],⟨areaIndex (1,6,7),true,(159427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[407, 8, 453, 24, 474, 5, 447],⟨areaIndex (1,2,7),true,(26373/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[399, 10, 455, 341, 475, 21, 20],⟨areaIndex (1,2,6),true,(25277/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[408, 13, 446, 1, 470, 8, 462],⟨areaIndex (0,7,8),true,(167261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[407, 434, 230, 1, 21, 436, 29],⟨areaIndex (4,6,7),true,(29657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[407, 431, 5, 3, 474, 18, 458],⟨areaIndex (0,6,7),true,(117739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[405, 8, 438, 16, 436, 15, 422],⟨areaIndex (5,6,7),true,(60227/500000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 3, 433],⟨areaIndex (0,2,8),true,(80641/200000)⟩⟩, .regular ⟨.polynomial 59,[271, 2, 3],⟨areaIndex (0,4,7),true,(48011/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(48011/125000)⟩, ⟨areaIndex (0,2,8),true,(80641/200000)⟩, ⟨areaIndex (5,6,7),true,(60227/500000)⟩,
   ⟨areaIndex (0,6,7),true,(117739/1000000)⟩, ⟨areaIndex (4,6,7),true,(29657/200000)⟩, ⟨areaIndex (0,7,8),true,(167261/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(25277/125000)⟩, ⟨areaIndex (1,2,7),true,(26373/200000)⟩, ⟨areaIndex (1,6,7),true,(159427/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(131373/1000000)⟩, ⟨areaIndex (4,6,8),true,(11631/50000)⟩, ⟨areaIndex (3,4,7),true,(403861/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 43,[272, 462, 10],⟨areaIndex (0,4,8),true,(110921/250000)⟩⟩, .regular ⟨.polynomial 68,[349, 4, 3],⟨areaIndex (0,5,7),true,(197023/500000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 454, 21],⟨areaIndex (1,2,3),true,(368487/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 452, 26],⟨areaIndex (1,2,4),true,(443979/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[10, 239, 443],⟨areaIndex (1,2,5),true,(419721/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 14, 440],⟨areaIndex (1,2,8),true,(178119/500000)⟩⟩,
   .regular ⟨.polynomial 58,[455, 14, 10],⟨areaIndex (1,4,7),true,(50089/125000)⟩⟩, .regular ⟨.polynomial 48,[452, 432, 30, 439, 252],⟨areaIndex (2,4,5),true,(143893/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 265, 433, 23, 447, 478, 424],⟨areaIndex (2,4,6),true,(29753/200000)⟩⟩, .regular ⟨.polynomial 12,[6, 281, 454, 487, 5, 266, 419],⟨areaIndex (0,2,6),true,(184117/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[491, 451, 480, 17, 490, 29, 420],⟨areaIndex (0,2,7),true,(142949/1000000)⟩⟩, .regular ⟨.polynomial 23,[481, 446, 440, 0, 479, 452, 418],⟨areaIndex (2,3,7),true,(143623/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(143623/1000000)⟩, ⟨areaIndex (0,2,7),true,(142949/1000000)⟩, ⟨areaIndex (0,2,6),true,(184117/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(29753/200000)⟩, ⟨areaIndex (2,4,5),true,(143893/1000000)⟩, ⟨areaIndex (1,4,7),true,(50089/125000)⟩,
   ⟨areaIndex (1,2,8),true,(178119/500000)⟩, ⟨areaIndex (1,2,5),true,(419721/1000000)⟩, ⟨areaIndex (1,2,4),true,(443979/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(368487/1000000)⟩, ⟨areaIndex (0,5,7),true,(197023/500000)⟩, ⟨areaIndex (0,4,8),true,(110921/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 52,[24, 360, 11, 451, 13, 437, 431],⟨areaIndex (5,6,8),true,(113231/500000)⟩⟩, .regular ⟨.polynomial 69,[20, 465, 1],⟨areaIndex (1,2,3),true,(46061/125000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 463, 5],⟨areaIndex (1,2,4),true,(443981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[432, 444, 14, 483, 84, 467, 8],⟨areaIndex (1,7,8),true,(8211/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[431, 32, 477, 16, 498, 1, 471],⟨areaIndex (1,2,7),true,(131867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,2, false⟩,[423, 4, 479, 365, 499, 12, 11],⟨areaIndex (1,2,6),true,(101111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,6, true⟩,[429, 453, 2, 1, 496, 8, 480],⟨areaIndex (0,6,7),true,(117741/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(117741/1000000)⟩, ⟨areaIndex (1,2,6),true,(101111/500000)⟩, ⟨areaIndex (1,2,7),true,(131867/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(8211/62500)⟩, ⟨areaIndex (1,2,4),true,(443981/1000000)⟩, ⟨areaIndex (1,2,3),true,(46061/125000)⟩,
   ⟨areaIndex (5,6,8),true,(113231/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(15677/125000)⟩, ⟨areaIndex (0,5,6),true,(155853/1000000)⟩, ⟨areaIndex (0,5,7),true,(197023/500000)⟩,
   ⟨areaIndex (0,6,7),true,(117741/1000000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(46061/125000)⟩,
   ⟨areaIndex (1,2,4),true,(443981/1000000)⟩, ⟨areaIndex (1,2,4),false,(46447/80000)⟩, ⟨areaIndex (1,2,6),true,(101111/500000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(50089/125000)⟩, ⟨areaIndex (1,7,8),true,(8211/62500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(175301/500000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhhllmStage0
