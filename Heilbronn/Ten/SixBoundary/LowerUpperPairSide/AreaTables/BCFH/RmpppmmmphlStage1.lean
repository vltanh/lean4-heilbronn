module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((131259/1000000),(170833/500000)), ((146337/1000000),(464911/1000000)), ((659669/1000000),(853637/1000000)), ((453281/1000000),(30671/40000)), ((659669/1000000),(853637/1000000)), ((556367/1000000),(1533549/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((356141/1000000),(136511/200000)), ((112149/500000),(538827/1000000)), ((437631/1000000),(18697/31250)), ((342587/500000),(84857/100000)), ((82789/100000),(1)), ((13137/100000),(221071/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(622267243183/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(265815511891/500000000000)⟩, ⟨areaIndex (2,5,8),false,(582311893879/1000000000000)⟩,
   ⟨areaIndex (2,4,8),false,(208003/500000)⟩, ⟨areaIndex (2,4,5),false,(853637/1000000)⟩, ⟨areaIndex (2,3,5),false,(1533549853637/2000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(340331/1000000)⟩, ⟨areaIndex (1,5,9),false,(287707501539/400000000000)⟩, ⟨areaIndex (1,3,5),false,(1533549464911/2000000000000)⟩,
   ⟨areaIndex (1,3,4),false,(155244839427/250000000000)⟩, ⟨areaIndex (1,2,4),false,(7073/10000)⟩, ⟨areaIndex (0,5,9),false,(1271031/2000000)⟩,
   ⟨areaIndex (0,4,9),false,(868667776741/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(1084999089747/2000000000000)⟩, ⟨areaIndex (0,3,5),false,(1271031/2000000)⟩,
   ⟨areaIndex (0,2,5),false,(1084999089747/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(853637/1000000)⟩, ⟨areaIndex (0,2,3),false,(704554771433/1000000000000)⟩,
   ⟨areaIndex (0,1,7),false,(324868154301/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(539303850299/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(32578804467/80000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(43204343947/200000000000)⟩, ⟨areaIndex (2,3,5),true,(234184488109/500000000000)⟩,
   ⟨areaIndex (2,3,4),true,(146363/1000000)⟩, ⟨areaIndex (1,5,8),true,(32791584567/125000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(254220592327/500000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(453840755019/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(295445228567/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(188062606049/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(659669/1000000)⟩, ⟨areaIndex (0,2,3),true,(171843465359/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(4328164587/31250000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(53429111247/250000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (622267243183/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (265815511891/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (582311893879/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (208003/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (853637/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (1533549853637/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (340331/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (287707501539/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1533549464911/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (155244839427/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (7073/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (1271031/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (868667776741/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (1084999089747/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1271031/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1084999089747/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (853637/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (704554771433/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (324868154301/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (539303850299/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (32578804467/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (43204343947/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (234184488109/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (146363/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (32791584567/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (254220592327/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (453840755019/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (295445228567/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (188062606049/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (659669/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (171843465359/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (4328164587/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (53429111247/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,3,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 0 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (4,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 4) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,5,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (3,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 7 0 2 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 7 2 3 4 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 0 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 3 7 0 2 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 8 2 3 4 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,4,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 9 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,2,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 5 0 1 3 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 46, 24],⟨areaIndex (0,5,8),false,(713/2000)⟩⟩, .regular ⟨.polynomial 1,[39, 38, 25],⟨areaIndex (1,4,5),true,(112083/250000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 31, 35, 34, 7],⟨areaIndex (2,4,9),true,(137429/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 31, 37, 34, 5],⟨areaIndex (2,3,7),true,(54651/500000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 30, 37, 31, 10],⟨areaIndex (3,5,9),true,(51057/250000)⟩⟩, .regular ⟨.polynomial 5,[62, 29, 51, 3, 18],⟨areaIndex (1,4,8),true,(56747/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 30, 52, 38, 9],⟨areaIndex (0,4,5),true,(151309/500000)⟩⟩, .regular ⟨.polynomial 6,[59, 31, 53, 39, 20],⟨areaIndex (2,4,8),true,(232057/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 32, 54, 35, 21],⟨areaIndex (3,4,8),true,(24619/250000)⟩⟩, .regular ⟨.polynomial 8,[55, 32, 54, 33, 22],⟨areaIndex (4,8,9),true,(147613/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 34, 56, 40, 13],⟨areaIndex (0,5,8),true,(18307/125000)⟩⟩, .regular ⟨.polynomial 10,[42, 5, 39, 9, 41, 50, 21],⟨areaIndex (5,7,8),true,(27639/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(27639/250000)⟩, ⟨areaIndex (0,5,8),true,(18307/125000)⟩, ⟨areaIndex (4,8,9),true,(147613/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(24619/250000)⟩, ⟨areaIndex (2,4,8),true,(232057/1000000)⟩, ⟨areaIndex (0,4,5),true,(151309/500000)⟩,
   ⟨areaIndex (1,4,8),true,(56747/500000)⟩, ⟨areaIndex (3,5,9),true,(51057/250000)⟩, ⟨areaIndex (2,3,7),true,(54651/500000)⟩,
   ⟨areaIndex (2,4,9),true,(137429/1000000)⟩, ⟨areaIndex (1,4,5),true,(112083/250000)⟩, ⟨areaIndex (0,5,8),false,(713/2000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[5, 40, 36, 63, 58, 43, 11],⟨areaIndex (2,4,7),true,(25493/200000)⟩⟩, .regular ⟨.polynomial 12,[71, 37, 54, 59, 69, 4, 27],⟨areaIndex (1,4,8),true,(129643/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[60, 3, 38],⟨areaIndex (0,4,5),true,(41557/125000)⟩⟩, .regular ⟨.polynomial 14,[1, 52, 39],⟨areaIndex (1,4,5),true,(19399/40000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 44, 4],⟨areaIndex (2,5,8),true,(74139/250000)⟩⟩, .regular ⟨.polynomial 16,[8, 42, 41],⟨areaIndex (3,4,5),true,(71119/250000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 40, 6],⟨areaIndex (4,5,7),true,(74139/250000)⟩⟩, .regular ⟨.polynomial 18,[48],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩,
   .support 19 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [5, 20] ⟨areaIndex (0,5,7),true,(13023/100000)⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [75, 39] ⟨areaIndex (0,7,8),true,(47259/500000)⟩,
   .support 21 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [3, 23] ⟨areaIndex (3,5,7),true,(71221/500000)⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(41557/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(41557/125000)⟩, ⟨areaIndex (3,5,7),true,(71221/500000)⟩, ⟨areaIndex (0,7,8),true,(47259/500000)⟩,
   ⟨areaIndex (0,5,7),true,(13023/100000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(74139/250000)⟩,
   ⟨areaIndex (3,4,5),true,(71119/250000)⟩, ⟨areaIndex (2,5,8),true,(74139/250000)⟩, ⟨areaIndex (1,4,5),true,(19399/40000)⟩,
   ⟨areaIndex (0,4,5),true,(41557/125000)⟩, ⟨areaIndex (1,4,8),true,(129643/1000000)⟩, ⟨areaIndex (2,4,7),true,(25493/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (2,3,5),false,(178881/250000)⟩⟩, .regular ⟨.polynomial 24,[57],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[45, 66, 74, 81, 15, 63, 51],⟨areaIndex (5,7,8),true,(65709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[44, 23, 75, 78, 73, 19, 18],⟨areaIndex (4,7,8),true,(56039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[41, 52, 17, 74, 44, 43],⟨areaIndex (0,2,8),false,(326981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[42, 53, 18, 75, 41, 40],⟨areaIndex (0,8,9),false,(135957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[43, 54, 19, 76, 83, 66, 65],⟨areaIndex (2,3,8),true,(235391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[44, 55, 20, 77, 7, 35],⟨areaIndex (2,5,8),false,(503969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[45, 56, 21, 78, 81, 14],⟨areaIndex (3,4,8),true,(19883/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[46, 57, 22, 79, 80, 59, 28],⟨areaIndex (3,8,9),true,(143953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[45, 55, 78, 13, 83, 16, 60],⟨areaIndex (3,4,7),true,(30129/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 55, 79, 13, 94, 78, 77],⟨areaIndex (1,2,7),true,(59223/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(59223/500000)⟩, ⟨areaIndex (3,4,7),true,(30129/200000)⟩, ⟨areaIndex (3,8,9),true,(143953/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(19883/200000)⟩, ⟨areaIndex (2,5,8),false,(503969/1000000)⟩, ⟨areaIndex (2,3,8),true,(235391/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(135957/200000)⟩, ⟨areaIndex (0,2,8),false,(326981/500000)⟩, ⟨areaIndex (4,7,8),true,(56039/500000)⟩,
   ⟨areaIndex (5,7,8),true,(65709/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(178881/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[46, 23, 75, 0, 90, 86, 82],⟨areaIndex (0,7,8),true,(69213/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[46, 2, 76, 77, 78, 21],⟨areaIndex (1,5,7),true,(148777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 15, 0, 78, 80, 71, 67],⟨areaIndex (2,7,9),true,(115559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 16, 70, 35, 98, 97, 95],⟨areaIndex (0,1,7),true,(4687/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[44, 64, 23, 32, 16, 25],⟨areaIndex (0,5,8),true,(30343/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[9, 14, 69, 72, 76, 10],⟨areaIndex (2,3,7),true,(32467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 15, 70, 73, 74, 34],⟨areaIndex (2,4,7),true,(17089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 16, 71, 74, 76, 38, 9],⟨areaIndex (3,7,9),true,(7683/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[12, 17, 72, 75, 41, 67, 34],⟨areaIndex (4,7,9),true,(189097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[46, 69, 70, 12, 103, 102, 101],⟨areaIndex (0,1,8),true,(73327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[47, 70, 71, 13, 99, 98, 22],⟨areaIndex (0,2,8),true,(391661/1000000)⟩⟩, .regular ⟨.polynomial 25,[75, 19],⟨areaIndex (2,4,5),true,(88991/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(88991/125000)⟩, ⟨areaIndex (0,2,8),true,(391661/1000000)⟩, ⟨areaIndex (0,1,8),true,(73327/500000)⟩,
   ⟨areaIndex (4,7,9),true,(189097/1000000)⟩, ⟨areaIndex (3,7,9),true,(7683/62500)⟩, ⟨areaIndex (2,4,7),true,(17089/100000)⟩,
   ⟨areaIndex (2,3,7),true,(32467/250000)⟩, ⟨areaIndex (0,5,8),true,(30343/200000)⟩, ⟨areaIndex (0,1,7),true,(4687/40000)⟩,
   ⟨areaIndex (2,7,9),true,(115559/1000000)⟩, ⟨areaIndex (1,5,7),true,(148777/1000000)⟩, ⟨areaIndex (0,7,8),true,(69213/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[8, 96, 88],⟨areaIndex (0,1,3),true,(12127/40000)⟩⟩, .regular ⟨.polynomial 27,[97, 93, 5],⟨areaIndex (0,3,9),true,(4827/15625)⟩⟩,
   .regular ⟨.polynomial 0,[96, 9, 74],⟨areaIndex (0,4,5),true,(67543/200000)⟩⟩, .regular ⟨.polynomial 28,[91, 90, 16],⟨areaIndex (1,3,4),true,(67329/200000)⟩⟩,
   .regular ⟨.polynomial 29,[83, 80, 25],⟨areaIndex (2,5,8),true,(158709/500000)⟩⟩, .regular ⟨.polynomial 30,[84, 14, 74],⟨areaIndex (2,5,9),true,(301559/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 79, 78],⟨areaIndex (3,4,5),true,(57083/200000)⟩⟩, .regular ⟨.polynomial 32,[6, 39, 111, 3, 63],⟨areaIndex (0,1,4),true,(29073/125000)⟩⟩,
   .regular ⟨.polynomial 33,[108, 87, 32, 13, 60],⟨areaIndex (0,2,7),true,(69211/500000)⟩⟩, .regular ⟨.polynomial 2,[93, 3, 90, 9, 32],⟨areaIndex (2,4,9),true,(154217/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 86, 50, 89, 26],⟨areaIndex (2,4,7),true,(87099/500000)⟩⟩, .regular ⟨.polynomial 6,[111, 83, 105, 11, 72],⟨areaIndex (2,4,8),true,(235131/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(235131/1000000)⟩, ⟨areaIndex (2,4,7),true,(87099/500000)⟩, ⟨areaIndex (2,4,9),true,(154217/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(69211/500000)⟩, ⟨areaIndex (0,1,4),true,(29073/125000)⟩, ⟨areaIndex (3,4,5),true,(57083/200000)⟩,
   ⟨areaIndex (2,5,9),true,(301559/1000000)⟩, ⟨areaIndex (2,5,8),true,(158709/500000)⟩, ⟨areaIndex (1,3,4),true,(67329/200000)⟩,
   ⟨areaIndex (0,4,5),true,(67543/200000)⟩, ⟨areaIndex (0,3,9),true,(4827/15625)⟩, ⟨areaIndex (0,1,3),true,(12127/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[109, 84, 106, 5, 73],⟨areaIndex (3,4,8),true,(12447/125000)⟩⟩, .regular ⟨.polynomial 35,[13, 87, 3, 6, 41],⟨areaIndex (2,3,4),true,(76439/500000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 86, 11, 9, 66],⟨areaIndex (0,5,8),true,(40449/250000)⟩⟩, .regular ⟨.polynomial 37,[15, 23, 12, 27, 39, 102, 79],⟨areaIndex (1,5,7),true,(90401/500000)⟩⟩,
   .regular ⟨.polynomial 38,[90, 28, 6, 104, 97, 103, 38],⟨areaIndex (1,7,9),true,(27783/250000)⟩⟩, .regular ⟨.polynomial 39,[114, 96, 30, 41, 113, 17, 40],⟨areaIndex (0,4,7),true,(200927/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 114, 15, 24, 42, 31, 82],⟨areaIndex (3,5,7),true,(187609/1000000)⟩⟩, .regular ⟨.polynomial 12,[18, 91, 108, 113, 123, 6, 81],⟨areaIndex (1,4,8),true,(133341/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[94, 15, 10, 93, 101, 92, 42],⟨areaIndex (5,8,9),true,(42901/250000)⟩⟩, .regular ⟨.polynomial 42,[12, 117, 27],⟨areaIndex (0,2,3),true,(36129/100000)⟩⟩,
   .regular ⟨.polynomial 13,[116, 7, 94],⟨areaIndex (0,4,5),true,(86949/250000)⟩⟩, .regular ⟨.polynomial 43,[5, 115, 26],⟨areaIndex (0,4,9),true,(30189/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(30189/62500)⟩, ⟨areaIndex (0,4,5),true,(86949/250000)⟩, ⟨areaIndex (0,2,3),true,(36129/100000)⟩,
   ⟨areaIndex (5,8,9),true,(42901/250000)⟩, ⟨areaIndex (1,4,8),true,(133341/1000000)⟩, ⟨areaIndex (3,5,7),true,(187609/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(200927/1000000)⟩, ⟨areaIndex (1,7,9),true,(27783/250000)⟩, ⟨areaIndex (1,5,7),true,(90401/500000)⟩,
   ⟨areaIndex (0,5,8),true,(40449/250000)⟩, ⟨areaIndex (2,3,4),true,(76439/500000)⟩, ⟨areaIndex (3,4,8),true,(12447/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[36, 111, 13],⟨areaIndex (1,2,4),true,(96411/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 110, 97],⟨areaIndex (1,4,5),true,(488673/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 99, 98],⟨areaIndex (3,4,5),true,(35697/125000)⟩⟩, .regular ⟨.polynomial 45,[99, 65, 6],⟨areaIndex (4,5,9),true,(412217/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[18],⟨areaIndex (2,4,5),false,(845783/1000000)⟩⟩, .regular ⟨.polynomial 18,[23],⟨areaIndex (4,5,9),false,(698441/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(86949/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,5),false,(89303/125000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (2,3,4),false,(36009/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[98, 39, 129, 24, 127, 21, 20],⟨areaIndex (4,7,8),true,(113053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[99, 40, 130, 25, 19, 29, 107],⟨areaIndex (5,7,8),true,(135303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[99, 24, 17, 26, 33, 116, 109],⟨areaIndex (3,7,9),true,(137063/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(137063/1000000)⟩, ⟨areaIndex (5,7,8),true,(135303/1000000)⟩, ⟨areaIndex (4,7,8),true,(113053/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(36009/125000)⟩, ⟨areaIndex (2,3,5),false,(89303/125000)⟩, ⟨areaIndex (0,2,5),true,(86949/250000)⟩,
   ⟨areaIndex (4,5,9),false,(698441/1000000)⟩, ⟨areaIndex (2,4,5),false,(845783/1000000)⟩, ⟨areaIndex (4,5,9),true,(412217/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(35697/125000)⟩, ⟨areaIndex (1,4,5),true,(488673/1000000)⟩, ⟨areaIndex (1,2,4),true,(96411/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[55, 112, 47, 27, 12, 26, 74],⟨areaIndex (4,7,9),true,(196709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[98, 109, 22, 131, 45, 124, 21],⟨areaIndex (1,7,8),true,(28049/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[99, 110, 23, 132, 16, 24, 121],⟨areaIndex (2,3,8),true,(24269/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[100, 111, 24, 133, 8, 10],⟨areaIndex (2,5,8),false,(248089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[101, 112, 25, 134, 137, 13],⟨areaIndex (3,4,8),true,(99603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[102, 113, 26, 135, 17, 13],⟨areaIndex (4,8,9),true,(15347/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[102, 5, 134, 24, 149, 17, 132],⟨areaIndex (1,2,7),true,(12433/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[101, 32, 130, 0, 45, 44, 137],⟨areaIndex (0,7,8),true,(145483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[100, 25, 28, 132, 134, 125, 38],⟨areaIndex (2,7,9),true,(23659/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[100, 114, 28, 29, 41, 18, 119],⟨areaIndex (3,4,7),true,(154257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 27, 125, 52, 153, 45, 150],⟨areaIndex (0,1,7),true,(120359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[18, 119, 42, 35, 16, 24],⟨areaIndex (0,5,8),true,(2637/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2637/15625)⟩, ⟨areaIndex (0,1,7),true,(120359/1000000)⟩, ⟨areaIndex (3,4,7),true,(154257/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(23659/200000)⟩, ⟨areaIndex (0,7,8),true,(145483/1000000)⟩, ⟨areaIndex (1,2,7),true,(12433/100000)⟩,
   ⟨areaIndex (4,8,9),true,(15347/100000)⟩, ⟨areaIndex (3,4,8),true,(99603/1000000)⟩, ⟨areaIndex (2,5,8),false,(248089/500000)⟩,
   ⟨areaIndex (2,3,8),true,(24269/100000)⟩, ⟨areaIndex (1,7,8),true,(28049/250000)⟩, ⟨areaIndex (4,7,9),true,(196709/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 13, 124, 127, 131, 9],⟨areaIndex (2,3,7),true,(5331/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 14, 125, 128, 49, 37],⟨areaIndex (2,4,7),true,(177509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 15, 126, 129, 40, 22, 8],⟨areaIndex (4,7,9),true,(202171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[100, 123, 124, 10, 50, 43, 155],⟨areaIndex (0,1,8),true,(19273/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[101, 124, 125, 11, 30, 152, 21],⟨areaIndex (0,2,8),true,(404713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[102, 125, 126, 12, 17, 2, 122],⟨areaIndex (7,8,9),true,(23961/200000)⟩⟩,
   .regular ⟨.polynomial 25,[130, 20],⟨areaIndex (2,4,5),true,(712903/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 151, 143],⟨areaIndex (0,1,3),true,(306359/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[152, 148, 20],⟨areaIndex (0,3,9),true,(323063/1000000)⟩⟩, .regular ⟨.polynomial 0,[151, 9, 129],⟨areaIndex (0,4,5),true,(22173/62500)⟩⟩,
   .regular ⟨.polynomial 47,[40, 150, 7],⟨areaIndex (0,4,9),true,(248049/500000)⟩⟩, .regular ⟨.polynomial 48,[16, 21, 135],⟨areaIndex (1,2,8),true,(164763/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(164763/500000)⟩, ⟨areaIndex (0,4,9),true,(248049/500000)⟩, ⟨areaIndex (0,4,5),true,(22173/62500)⟩,
   ⟨areaIndex (0,3,9),true,(323063/1000000)⟩, ⟨areaIndex (0,1,3),true,(306359/1000000)⟩, ⟨areaIndex (2,4,5),true,(712903/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(23961/200000)⟩, ⟨areaIndex (0,2,8),true,(404713/1000000)⟩, ⟨areaIndex (0,1,8),true,(19273/125000)⟩,
   ⟨areaIndex (4,7,9),true,(202171/1000000)⟩, ⟨areaIndex (2,4,7),true,(177509/1000000)⟩, ⟨areaIndex (2,3,7),true,(5331/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[148, 147, 14],⟨areaIndex (1,3,4),true,(340257/1000000)⟩⟩, .regular ⟨.polynomial 29,[140, 137, 26],⟨areaIndex (2,5,8),true,(321303/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[141, 17, 131],⟨areaIndex (2,5,9),true,(60859/200000)⟩⟩, .regular ⟨.polynomial 31,[22, 136, 135],⟨areaIndex (3,4,5),true,(285603/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[136, 22, 43],⟨areaIndex (4,5,9),true,(209037/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 39, 169, 4, 121],⟨areaIndex (0,1,4),true,(118257/500000)⟩⟩,
   .regular ⟨.polynomial 33,[166, 145, 35, 16, 37],⟨areaIndex (0,2,7),true,(145529/1000000)⟩⟩, .regular ⟨.polynomial 2,[53, 4, 148, 12, 35],⟨areaIndex (2,4,9),true,(157917/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 144, 56, 147, 28],⟨areaIndex (2,4,7),true,(44423/250000)⟩⟩, .regular ⟨.polynomial 6,[169, 141, 163, 14, 130],⟨areaIndex (2,4,8),true,(117649/500000)⟩⟩,
   .regular ⟨.polynomial 7,[167, 142, 164, 6, 131],⟨areaIndex (3,4,8),true,(12451/125000)⟩⟩, .regular ⟨.polynomial 8,[165, 6, 12, 143, 132],⟨areaIndex (4,8,9),true,(31343/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(31343/200000)⟩, ⟨areaIndex (3,4,8),true,(12451/125000)⟩, ⟨areaIndex (2,4,8),true,(117649/500000)⟩,
   ⟨areaIndex (2,4,7),true,(44423/250000)⟩, ⟨areaIndex (2,4,9),true,(157917/1000000)⟩, ⟨areaIndex (0,2,7),true,(145529/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(118257/500000)⟩, ⟨areaIndex (4,5,9),true,(209037/500000)⟩, ⟨areaIndex (3,4,5),true,(285603/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(60859/200000)⟩, ⟨areaIndex (2,5,8),true,(321303/1000000)⟩, ⟨areaIndex (1,3,4),true,(340257/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[17, 146, 4, 8, 42],⟨areaIndex (2,3,4),true,(319/2000)⟩⟩, .regular ⟨.polynomial 36,[42, 145, 15, 11, 44],⟨areaIndex (0,5,8),true,(86507/500000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 27, 16, 31, 43, 161, 138],⟨areaIndex (1,5,7),true,(95039/500000)⟩⟩, .regular ⟨.polynomial 38,[149, 32, 7, 163, 156, 162, 42],⟨areaIndex (1,7,9),true,(121143/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[173, 155, 30, 45, 172, 21, 44],⟨areaIndex (0,4,7),true,(51589/250000)⟩⟩, .regular ⟨.polynomial 40,[22, 173, 19, 28, 46, 31, 141],⟨areaIndex (3,5,7),true,(3061/15625)⟩⟩,
   .regular ⟨.polynomial 12,[22, 150, 167, 172, 182, 7, 140],⟨areaIndex (1,4,8),true,(33453/250000)⟩⟩, .regular ⟨.polynomial 41,[153, 17, 11, 152, 160, 151, 46],⟨areaIndex (5,8,9),true,(184733/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 149, 16, 35, 25, 44, 48],⟨areaIndex (4,7,9),true,(25603/125000)⟩⟩, .regular ⟨.polynomial 42,[14, 177, 32],⟨areaIndex (0,2,3),true,(92951/250000)⟩⟩,
   .regular ⟨.polynomial 13,[176, 8, 154],⟨areaIndex (0,4,5),true,(179507/500000)⟩⟩, .regular ⟨.polynomial 43,[6, 175, 2],⟨areaIndex (0,4,9),true,(25209/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(25209/50000)⟩, ⟨areaIndex (0,4,5),true,(179507/500000)⟩, ⟨areaIndex (0,2,3),true,(92951/250000)⟩,
   ⟨areaIndex (4,7,9),true,(25603/125000)⟩, ⟨areaIndex (5,8,9),true,(184733/1000000)⟩, ⟨areaIndex (1,4,8),true,(33453/250000)⟩,
   ⟨areaIndex (3,5,7),true,(3061/15625)⟩, ⟨areaIndex (0,4,7),true,(51589/250000)⟩, ⟨areaIndex (1,7,9),true,(121143/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(95039/500000)⟩, ⟨areaIndex (0,5,8),true,(86507/500000)⟩, ⟨areaIndex (2,3,4),true,(319/2000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 14,[5, 169, 156],⟨areaIndex (1,4,5),true,(61143/125000)⟩⟩, .regular ⟨.polynomial 16,[14, 158, 157],⟨areaIndex (3,4,5),true,(35701/125000)⟩⟩,
   .regular ⟨.polynomial 45,[158, 14, 6],⟨areaIndex (4,5,9),true,(27153/62500)⟩⟩, .regular ⟨.polynomial 18,[24],⟨areaIndex (4,5,9),false,(139141/200000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (0,2,5),true,(179507/500000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,5),false,(89299/125000)⟩⟩,
   .regular ⟨.polynomial 24,[17],⟨areaIndex (2,4,5),false,(1681/2000)⟩⟩, .regular ⟨.polynomial 24,[36],⟨areaIndex (2,3,4),false,(287097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[157, 43, 188, 25, 186, 22, 21],⟨areaIndex (4,7,8),true,(28287/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[158, 44, 189, 26, 19, 31, 166],⟨areaIndex (5,7,8),true,(138271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[158, 25, 17, 27, 37, 175, 168],⟨areaIndex (3,7,9),true,(140889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[156, 167, 21, 189, 48, 182, 20],⟨areaIndex (1,7,8),true,(28583/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28583/250000)⟩, ⟨areaIndex (3,7,9),true,(140889/1000000)⟩, ⟨areaIndex (5,7,8),true,(138271/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(28287/250000)⟩, ⟨areaIndex (2,3,4),false,(287097/1000000)⟩, ⟨areaIndex (2,4,5),false,(1681/2000)⟩,
   ⟨areaIndex (2,3,5),false,(89299/125000)⟩, ⟨areaIndex (0,2,5),true,(179507/500000)⟩, ⟨areaIndex (4,5,9),false,(139141/200000)⟩,
   ⟨areaIndex (4,5,9),true,(27153/62500)⟩, ⟨areaIndex (3,4,5),true,(35701/125000)⟩, ⟨areaIndex (1,4,5),true,(61143/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[157, 168, 22, 190, 14, 23, 179],⟨areaIndex (2,3,8),true,(62211/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[158, 169, 23, 191, 8, 6],⟨areaIndex (2,5,8),false,(15337/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[159, 170, 24, 192, 195, 12],⟨areaIndex (3,4,8),true,(99609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[160, 171, 25, 193, 15, 12],⟨areaIndex (4,8,9),true,(160907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[118, 46, 192, 56, 207, 40, 190],⟨areaIndex (1,2,7),true,(62679/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[159, 32, 188, 0, 49, 48, 195],⟨areaIndex (0,7,8),true,(37339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[158, 24, 27, 190, 192, 183, 39],⟨areaIndex (2,7,9),true,(118627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[158, 172, 27, 28, 42, 17, 177],⟨areaIndex (3,4,7),true,(157409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 26, 183, 55, 211, 48, 208],⟨areaIndex (0,1,7),true,(4831/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 177, 43, 35, 16, 22],⟨areaIndex (0,5,8),true,(88483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 12, 182, 185, 189, 9],⟨areaIndex (2,3,7),true,(67953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 183, 186, 52, 37],⟨areaIndex (2,4,7),true,(179677/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(179677/1000000)⟩, ⟨areaIndex (2,3,7),true,(67953/500000)⟩, ⟨areaIndex (0,5,8),true,(88483/500000)⟩,
   ⟨areaIndex (0,1,7),true,(4831/40000)⟩, ⟨areaIndex (3,4,7),true,(157409/1000000)⟩, ⟨areaIndex (2,7,9),true,(118627/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(37339/250000)⟩, ⟨areaIndex (1,2,7),true,(62679/500000)⟩, ⟨areaIndex (4,8,9),true,(160907/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(99609/1000000)⟩, ⟨areaIndex (2,5,8),false,(15337/31250)⟩, ⟨areaIndex (2,3,8),true,(62211/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 14, 184, 187, 40, 21, 8],⟨areaIndex (4,7,9),true,(52721/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[158, 181, 182, 10, 53, 43, 213],⟨areaIndex (0,1,8),true,(38857/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[159, 182, 183, 11, 28, 210, 21],⟨areaIndex (0,2,8),true,(82769/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[160, 183, 184, 12, 16, 2, 180],⟨areaIndex (7,8,9),true,(121999/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[188, 19],⟨areaIndex (2,4,5),true,(356499/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 209, 201],⟨areaIndex (0,1,3),true,(12271/40000)⟩⟩,
   .regular ⟨.polynomial 27,[210, 206, 19],⟨areaIndex (0,3,9),true,(326889/1000000)⟩⟩, .regular ⟨.polynomial 0,[209, 9, 187],⟨areaIndex (0,4,5),true,(181483/500000)⟩⟩,
   .regular ⟨.polynomial 47,[39, 208, 7],⟨areaIndex (0,4,9),true,(3189/6250)⟩⟩, .regular ⟨.polynomial 48,[16, 21, 193],⟨areaIndex (1,2,8),true,(33269/100000)⟩⟩,
   .regular ⟨.polynomial 28,[206, 205, 14],⟨areaIndex (1,3,4),true,(343409/1000000)⟩⟩, .regular ⟨.polynomial 29,[198, 195, 25],⟨areaIndex (2,5,8),true,(324271/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(324271/1000000)⟩, ⟨areaIndex (1,3,4),true,(343409/1000000)⟩, ⟨areaIndex (1,2,8),true,(33269/100000)⟩,
   ⟨areaIndex (0,4,9),true,(3189/6250)⟩, ⟨areaIndex (0,4,5),true,(181483/500000)⟩, ⟨areaIndex (0,3,9),true,(326889/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(12271/40000)⟩, ⟨areaIndex (2,4,5),true,(356499/500000)⟩, ⟨areaIndex (7,8,9),true,(121999/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(82769/200000)⟩, ⟨areaIndex (0,1,8),true,(38857/250000)⟩, ⟨areaIndex (4,7,9),true,(52721/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[199, 17, 189],⟨areaIndex (2,5,9),true,(304627/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 194, 193],⟨areaIndex (3,4,5),true,(285609/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[194, 22, 42],⟨areaIndex (4,5,9),true,(5483/12500)⟩⟩, .regular ⟨.polynomial 32,[9, 38, 227, 4, 179],⟨areaIndex (0,1,4),true,(4747/20000)⟩⟩,
   .regular ⟨.polynomial 33,[224, 203, 35, 16, 33],⟨areaIndex (0,2,7),true,(149739/1000000)⟩⟩, .regular ⟨.polynomial 2,[52, 4, 206, 12, 35],⟨areaIndex (2,4,9),true,(160831/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 202, 56, 205, 28],⟨areaIndex (2,4,7),true,(35939/200000)⟩⟩, .regular ⟨.polynomial 6,[227, 199, 221, 14, 188],⟨areaIndex (2,4,8),true,(117657/500000)⟩⟩,
   .regular ⟨.polynomial 8,[222, 5, 11, 200, 189],⟨areaIndex (4,8,9),true,(32533/200000)⟩⟩, .regular ⟨.polynomial 35,[16, 203, 3, 7, 41],⟨areaIndex (2,3,4),true,(161337/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[41, 202, 14, 10, 39],⟨areaIndex (0,5,8),true,(179759/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 26, 15, 30, 42, 218, 195],⟨areaIndex (1,5,7),true,(48323/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(48323/250000)⟩, ⟨areaIndex (0,5,8),true,(179759/1000000)⟩, ⟨areaIndex (2,3,4),true,(161337/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(32533/200000)⟩, ⟨areaIndex (2,4,8),true,(117657/500000)⟩, ⟨areaIndex (2,4,7),true,(35939/200000)⟩,
   ⟨areaIndex (2,4,9),true,(160831/1000000)⟩, ⟨areaIndex (0,2,7),true,(149739/1000000)⟩, ⟨areaIndex (0,1,4),true,(4747/20000)⟩,
   ⟨areaIndex (4,5,9),true,(5483/12500)⟩, ⟨areaIndex (3,4,5),true,(285609/1000000)⟩, ⟨areaIndex (2,5,9),true,(304627/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[206, 31, 6, 220, 213, 219, 40],⟨areaIndex (1,7,9),true,(122831/1000000)⟩⟩, .regular ⟨.polynomial 39,[230, 212, 29, 44, 229, 20, 43],⟨areaIndex (0,4,7),true,(13149/62500)⟩⟩,
   .regular ⟨.polynomial 40,[21, 230, 18, 27, 45, 30, 198],⟨areaIndex (3,5,7),true,(100833/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 207, 224, 229, 239, 36, 197],⟨areaIndex (1,4,8),true,(133873/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[210, 16, 10, 209, 217, 208, 44],⟨areaIndex (5,8,9),true,(37453/200000)⟩⟩, .regular ⟨.polynomial 42,[12, 233, 30],⟨areaIndex (0,2,3),true,(75729/200000)⟩⟩,
   .regular ⟨.polynomial 13,[232, 7, 210],⟨areaIndex (0,4,5),true,(365759/1000000)⟩⟩, .regular ⟨.polynomial 43,[5, 231, 30],⟨areaIndex (0,4,9),true,(128567/250000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 225, 212],⟨areaIndex (1,4,5),true,(97841/200000)⟩⟩, .regular ⟨.polynomial 45,[213, 12, 4],⟨areaIndex (4,5,9),true,(44293/100000)⟩⟩,
   .regular ⟨.polynomial 18,[21],⟨areaIndex (4,5,9),false,(695373/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (0,2,5),true,(365759/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(365759/1000000)⟩, ⟨areaIndex (4,5,9),false,(695373/1000000)⟩, ⟨areaIndex (4,5,9),true,(44293/100000)⟩,
   ⟨areaIndex (1,4,5),true,(97841/200000)⟩, ⟨areaIndex (0,4,9),true,(128567/250000)⟩, ⟨areaIndex (0,4,5),true,(365759/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(75729/200000)⟩, ⟨areaIndex (5,8,9),true,(37453/200000)⟩, ⟨areaIndex (1,4,8),true,(133873/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(100833/500000)⟩, ⟨areaIndex (0,4,7),true,(13149/62500)⟩, ⟨areaIndex (1,7,9),true,(122831/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[22],⟨areaIndex (2,3,5),false,(714391/1000000)⟩⟩, .regular ⟨.polynomial 24,[15],⟨areaIndex (2,4,5),false,(838663/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(143501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[212, 40, 243, 22, 241, 19, 48],⟨areaIndex (4,7,8),true,(113189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[213, 41, 244, 23, 17, 28, 221],⟨areaIndex (5,7,8),true,(70131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[213, 22, 15, 24, 34, 230, 223],⟨areaIndex (3,7,9),true,(71117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[211, 222, 19, 244, 45, 237, 18],⟨areaIndex (1,7,8),true,(57477/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[212, 223, 20, 245, 13, 21, 234],⟨areaIndex (2,3,8),true,(251223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[213, 224, 21, 246, 8, 6],⟨areaIndex (2,5,8),false,(24421/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[214, 225, 22, 247, 13, 11],⟨areaIndex (4,8,9),true,(164091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[172, 42, 246, 52, 261, 36, 244],⟨areaIndex (1,2,7),true,(125791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[213, 28, 242, 0, 45, 44, 249],⟨areaIndex (0,7,8),true,(75523/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(75523/500000)⟩, ⟨areaIndex (1,2,7),true,(125791/1000000)⟩, ⟨areaIndex (4,8,9),true,(164091/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(24421/50000)⟩, ⟨areaIndex (2,3,8),true,(251223/1000000)⟩, ⟨areaIndex (1,7,8),true,(57477/500000)⟩,
   ⟨areaIndex (3,7,9),true,(71117/500000)⟩, ⟨areaIndex (5,7,8),true,(70131/500000)⟩, ⟨areaIndex (4,7,8),true,(113189/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(143501/500000)⟩, ⟨areaIndex (2,4,5),false,(838663/1000000)⟩, ⟨areaIndex (2,3,5),false,(714391/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[212, 21, 24, 244, 246, 237, 35],⟨areaIndex (2,7,9),true,(118667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[212, 226, 24, 25, 38, 35, 231],⟨areaIndex (3,4,7),true,(158269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 23, 237, 51, 265, 44, 262],⟨areaIndex (0,1,7),true,(120829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 231, 39, 31, 15, 20],⟨areaIndex (0,5,8),true,(9099/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 236, 239, 243, 8],⟨areaIndex (2,3,7),true,(137017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 237, 240, 48, 33],⟨areaIndex (2,4,7),true,(180567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 13, 238, 241, 36, 20, 8],⟨areaIndex (4,7,9),true,(107583/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[212, 235, 236, 64, 49, 39, 267],⟨areaIndex (0,1,8),true,(2432/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[213, 236, 237, 65, 26, 264, 20],⟨areaIndex (0,2,8),true,(419427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[214, 237, 238, 66, 15, 2, 234],⟨areaIndex (7,8,9),true,(122983/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[242, 18],⟨areaIndex (2,4,5),true,(713039/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 263, 255],⟨areaIndex (0,1,3),true,(306829/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(306829/1000000)⟩, ⟨areaIndex (2,4,5),true,(713039/1000000)⟩, ⟨areaIndex (7,8,9),true,(122983/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(419427/1000000)⟩, ⟨areaIndex (0,1,8),true,(2432/15625)⟩, ⟨areaIndex (4,7,9),true,(107583/500000)⟩,
   ⟨areaIndex (2,4,7),true,(180567/1000000)⟩, ⟨areaIndex (2,3,7),true,(137017/1000000)⟩, ⟨areaIndex (0,5,8),true,(9099/50000)⟩,
   ⟨areaIndex (0,1,7),true,(120829/1000000)⟩, ⟨areaIndex (3,4,7),true,(158269/1000000)⟩, ⟨areaIndex (2,7,9),true,(118667/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 27,[264, 260, 18],⟨areaIndex (0,3,9),true,(164117/500000)⟩⟩, .regular ⟨.polynomial 0,[263, 9, 241],⟨areaIndex (0,4,5),true,(18399/50000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 262, 7],⟨areaIndex (0,4,9),true,(10371/20000)⟩⟩, .regular ⟨.polynomial 48,[16, 20, 247],⟨areaIndex (1,2,8),true,(66749/200000)⟩⟩,
   .regular ⟨.polynomial 28,[260, 259, 14],⟨areaIndex (1,3,4),true,(344269/1000000)⟩⟩, .regular ⟨.polynomial 29,[252, 249, 24],⟨areaIndex (2,5,8),true,(163131/500000)⟩⟩,
   .regular ⟨.polynomial 30,[253, 17, 243],⟨areaIndex (2,5,9),true,(304667/1000000)⟩⟩, .regular ⟨.polynomial 49,[247, 21, 38],⟨areaIndex (4,5,9),true,(111089/250000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 35, 280, 3, 232],⟨areaIndex (0,1,4),true,(237513/1000000)⟩⟩, .regular ⟨.polynomial 33,[277, 256, 33, 15, 31],⟨areaIndex (0,2,7),true,(1519/10000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 3, 259, 11, 33],⟨areaIndex (2,4,9),true,(161629/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 255, 51, 258, 26],⟨areaIndex (2,4,7),true,(7223/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(7223/40000)⟩, ⟨areaIndex (2,4,9),true,(161629/1000000)⟩, ⟨areaIndex (0,2,7),true,(1519/10000)⟩,
   ⟨areaIndex (0,1,4),true,(237513/1000000)⟩, ⟨areaIndex (4,5,9),true,(111089/250000)⟩, ⟨areaIndex (2,5,9),true,(304667/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(163131/500000)⟩, ⟨areaIndex (1,3,4),true,(344269/1000000)⟩, ⟨areaIndex (1,2,8),true,(66749/200000)⟩,
   ⟨areaIndex (0,4,9),true,(10371/20000)⟩, ⟨areaIndex (0,4,5),true,(18399/50000)⟩, ⟨areaIndex (0,3,9),true,(164117/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 6,[280, 252, 274, 13, 241],⟨areaIndex (2,4,8),true,(235321/1000000)⟩⟩, .regular ⟨.polynomial 8,[275, 5, 10, 253, 242],⟨areaIndex (4,8,9),true,(165069/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 256, 3, 60, 39],⟨areaIndex (2,3,4),true,(40437/250000)⟩⟩, .regular ⟨.polynomial 36,[39, 255, 13, 9, 37],⟨areaIndex (0,5,8),true,(183713/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 25, 14, 29, 40, 271, 248],⟨areaIndex (1,5,7),true,(39/200)⟩⟩, .regular ⟨.polynomial 38,[259, 30, 6, 273, 266, 272, 38],⟨areaIndex (1,7,9),true,(123271/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[283, 265, 28, 42, 282, 19, 41],⟨areaIndex (0,4,7),true,(53079/250000)⟩⟩, .regular ⟨.polynomial 40,[20, 283, 17, 26, 43, 29, 251],⟨areaIndex (3,5,7),true,(2557/12500)⟩⟩,
   .regular ⟨.polynomial 12,[20, 260, 277, 282, 292, 89, 250],⟨areaIndex (1,4,8),true,(133881/1000000)⟩⟩, .regular ⟨.polynomial 41,[263, 15, 10, 262, 270, 261, 42],⟨areaIndex (5,8,9),true,(188231/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 286, 29],⟨areaIndex (0,2,3),true,(381917/1000000)⟩⟩, .regular ⟨.polynomial 13,[285, 7, 263],⟨areaIndex (0,4,5),true,(369713/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(369713/1000000)⟩, ⟨areaIndex (0,2,3),true,(381917/1000000)⟩, ⟨areaIndex (5,8,9),true,(188231/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(133881/1000000)⟩, ⟨areaIndex (3,5,7),true,(2557/12500)⟩, ⟨areaIndex (0,4,7),true,(53079/250000)⟩,
   ⟨areaIndex (1,7,9),true,(123271/1000000)⟩, ⟨areaIndex (1,5,7),true,(39/200)⟩, ⟨areaIndex (0,5,8),true,(183713/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(40437/250000)⟩, ⟨areaIndex (4,8,9),true,(165069/1000000)⟩, ⟨areaIndex (2,4,8),true,(235321/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[5, 284, 29],⟨areaIndex (0,4,9),true,(260241/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 278, 265],⟨areaIndex (1,4,5),true,(489213/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[266, 12, 4],⟨areaIndex (4,5,9),true,(4463/10000)⟩⟩, .regular ⟨.polynomial 18,[20],⟨areaIndex (4,5,9),false,(695333/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,2,5),true,(369713/1000000)⟩⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (2,4,5),false,(209563/250000)⟩⟩,
   .regular ⟨.polynomial 24,[31],⟨areaIndex (2,3,4),false,(286961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[264, 38, 295, 21, 293, 18, 100],⟨areaIndex (4,7,8),true,(113211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[265, 39, 296, 22, 16, 26, 273],⟨areaIndex (5,7,8),true,(141431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[265, 21, 14, 23, 32, 282, 275],⟨areaIndex (3,7,9),true,(3569/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[263, 274, 18, 296, 43, 289, 17],⟨areaIndex (1,7,8),true,(14407/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[264, 275, 19, 297, 12, 20, 286],⟨areaIndex (2,3,8),true,(126027/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(126027/500000)⟩, ⟨areaIndex (1,7,8),true,(14407/125000)⟩, ⟨areaIndex (3,7,9),true,(3569/25000)⟩,
   ⟨areaIndex (5,7,8),true,(141431/1000000)⟩, ⟨areaIndex (4,7,8),true,(113211/1000000)⟩, ⟨areaIndex (2,3,4),false,(286961/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(209563/250000)⟩, ⟨areaIndex (0,2,5),true,(369713/1000000)⟩, ⟨areaIndex (4,5,9),false,(695333/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(4463/10000)⟩, ⟨areaIndex (1,4,5),true,(489213/1000000)⟩, ⟨areaIndex (0,4,9),true,(260241/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[265, 276, 20, 298, 7, 6],⟨areaIndex (2,5,8),false,(30467/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[266, 277, 21, 299, 12, 10],⟨areaIndex (4,8,9),true,(82867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[224, 40, 298, 50, 313, 34, 296],⟨areaIndex (1,2,7),true,(25187/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[265, 27, 294, 0, 43, 42, 301],⟨areaIndex (0,7,8),true,(75957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[264, 20, 23, 296, 298, 289, 33],⟨areaIndex (2,7,9),true,(7417/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[264, 278, 23, 24, 36, 87, 283],⟨areaIndex (3,4,7),true,(79249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[65, 22, 289, 49, 317, 42, 314],⟨areaIndex (0,1,7),true,(30209/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[13, 283, 37, 30, 14, 19],⟨areaIndex (0,5,8),true,(46229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 11, 288, 291, 295, 8],⟨areaIndex (2,3,7),true,(68721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 12, 289, 292, 46, 32],⟨areaIndex (2,4,7),true,(2827/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 13, 290, 293, 35, 19, 8],⟨areaIndex (4,7,9),true,(216721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[264, 287, 288, 116, 47, 38, 319],⟨areaIndex (0,1,8),true,(31137/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(31137/200000)⟩, ⟨areaIndex (4,7,9),true,(216721/1000000)⟩, ⟨areaIndex (2,4,7),true,(2827/15625)⟩,
   ⟨areaIndex (2,3,7),true,(68721/500000)⟩, ⟨areaIndex (0,5,8),true,(46229/250000)⟩, ⟨areaIndex (0,1,7),true,(30209/250000)⟩,
   ⟨areaIndex (3,4,7),true,(79249/500000)⟩, ⟨areaIndex (2,7,9),true,(7417/62500)⟩, ⟨areaIndex (0,7,8),true,(75957/500000)⟩,
   ⟨areaIndex (1,2,7),true,(25187/200000)⟩, ⟨areaIndex (4,8,9),true,(82867/500000)⟩, ⟨areaIndex (2,5,8),false,(30467/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[265, 288, 289, 117, 25, 316, 19],⟨areaIndex (0,2,8),true,(42257/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[266, 289, 290, 118, 15, 2, 286],⟨areaIndex (7,8,9),true,(123347/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[294, 18],⟨areaIndex (2,4,5),true,(713061/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 315, 307],⟨areaIndex (0,1,3),true,(76709/250000)⟩⟩,
   .regular ⟨.polynomial 27,[316, 312, 18],⟨areaIndex (0,3,9),true,(8219/25000)⟩⟩, .regular ⟨.polynomial 0,[315, 9, 293],⟨areaIndex (0,4,5),true,(92729/250000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 314, 7],⟨areaIndex (0,4,9),true,(522037/1000000)⟩⟩, .regular ⟨.polynomial 48,[16, 20, 299],⟨areaIndex (1,2,8),true,(334191/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[312, 311, 14],⟨areaIndex (1,3,4),true,(172249/500000)⟩⟩, .regular ⟨.polynomial 29,[304, 301, 24],⟨areaIndex (2,5,8),true,(327431/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[305, 17, 295],⟨areaIndex (2,5,9),true,(9521/31250)⟩⟩, .regular ⟨.polynomial 49,[299, 21, 37],⟨areaIndex (4,5,9),true,(89393/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(89393/200000)⟩, ⟨areaIndex (2,5,9),true,(9521/31250)⟩, ⟨areaIndex (2,5,8),true,(327431/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(172249/500000)⟩, ⟨areaIndex (1,2,8),true,(334191/1000000)⟩, ⟨areaIndex (0,4,9),true,(522037/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(92729/250000)⟩, ⟨areaIndex (0,3,9),true,(8219/25000)⟩, ⟨areaIndex (0,1,3),true,(76709/250000)⟩,
   ⟨areaIndex (2,4,5),true,(713061/1000000)⟩, ⟨areaIndex (7,8,9),true,(123347/1000000)⟩, ⟨areaIndex (0,2,8),true,(42257/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[8, 34, 332, 3, 284],⟨areaIndex (0,1,4),true,(59387/250000)⟩⟩, .regular ⟨.polynomial 33,[329, 308, 32, 15, 31],⟨areaIndex (0,2,7),true,(30597/200000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 3, 311, 11, 85],⟨areaIndex (2,4,9),true,(10113/62500)⟩⟩, .regular ⟨.polynomial 34,[12, 307, 50, 310, 26],⟨areaIndex (2,4,7),true,(45233/250000)⟩⟩,
   .regular ⟨.polynomial 51,[332, 110, 10, 49, 34],⟨areaIndex (0,3,4),true,(296333/1000000)⟩⟩, .regular ⟨.polynomial 6,[333, 305, 327, 14, 294],⟨areaIndex (2,4,8),true,(9413/40000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 306, 328, 112, 295],⟨areaIndex (3,4,8),true,(99761/1000000)⟩⟩, .regular ⟨.polynomial 8,[329, 7, 12, 307, 296],⟨areaIndex (4,8,9),true,(83057/500000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 310, 5, 114, 40],⟨areaIndex (2,3,4),true,(161833/1000000)⟩⟩, .regular ⟨.polynomial 36,[40, 309, 15, 11, 39],⟨areaIndex (0,5,8),true,(185901/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 27, 16, 31, 41, 325, 302],⟨areaIndex (1,5,7),true,(39187/200000)⟩⟩, .regular ⟨.polynomial 38,[313, 32, 8, 327, 320, 326, 40],⟨areaIndex (1,7,9),true,(123393/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(123393/1000000)⟩, ⟨areaIndex (1,5,7),true,(39187/200000)⟩, ⟨areaIndex (0,5,8),true,(185901/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(161833/1000000)⟩, ⟨areaIndex (4,8,9),true,(83057/500000)⟩, ⟨areaIndex (3,4,8),true,(99761/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(9413/40000)⟩, ⟨areaIndex (0,3,4),true,(296333/1000000)⟩, ⟨areaIndex (2,4,7),true,(45233/250000)⟩,
   ⟨areaIndex (2,4,9),true,(10113/62500)⟩, ⟨areaIndex (0,2,7),true,(30597/200000)⟩, ⟨areaIndex (0,1,4),true,(59387/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[7, 319, 30, 43, 336, 21, 95],⟨areaIndex (0,4,7),true,(213429/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 337, 19, 28, 44, 31, 305],⟨areaIndex (3,5,7),true,(206051/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 314, 331, 336, 346, 7, 304],⟨areaIndex (1,4,8),true,(8369/62500)⟩⟩, .regular ⟨.polynomial 41,[317, 17, 12, 316, 324, 315, 44],⟨areaIndex (5,8,9),true,(37739/200000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 340, 31],⟨areaIndex (0,2,3),true,(383427/1000000)⟩⟩, .regular ⟨.polynomial 13,[339, 7, 317],⟨areaIndex (0,4,5),true,(371901/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 338, 31],⟨areaIndex (0,4,9),true,(10463/20000)⟩⟩, .regular ⟨.polynomial 14,[4, 332, 319],⟨areaIndex (1,4,5),true,(122309/250000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 321, 320],⟨areaIndex (3,4,5),true,(285761/1000000)⟩⟩, .regular ⟨.polynomial 45,[321, 13, 5],⟨areaIndex (4,5,9),true,(447809/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[23],⟨areaIndex (4,5,9),false,(21729/31250)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (0,2,5),true,(371901/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(371901/1000000)⟩, ⟨areaIndex (4,5,9),false,(21729/31250)⟩, ⟨areaIndex (4,5,9),true,(447809/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(285761/1000000)⟩, ⟨areaIndex (1,4,5),true,(122309/250000)⟩, ⟨areaIndex (0,4,9),true,(10463/20000)⟩,
   ⟨areaIndex (0,4,5),true,(371901/1000000)⟩, ⟨areaIndex (0,2,3),true,(383427/1000000)⟩, ⟨areaIndex (5,8,9),true,(37739/200000)⟩,
   ⟨areaIndex (1,4,8),true,(8369/62500)⟩, ⟨areaIndex (3,5,7),true,(206051/1000000)⟩, ⟨areaIndex (0,4,7),true,(213429/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,5),false,(714239/1000000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (2,4,5),false,(838167/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[35],⟨areaIndex (2,3,4),false,(286939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[320, 42, 351, 25, 349, 21, 20],⟨areaIndex (4,7,8),true,(56627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[321, 43, 352, 26, 18, 30, 329],⟨areaIndex (5,7,8),true,(142067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[321, 25, 16, 27, 36, 338, 331],⟨areaIndex (3,7,9),true,(14297/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[319, 330, 20, 352, 47, 345, 19],⟨areaIndex (1,7,8),true,(115417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[320, 331, 21, 353, 14, 22, 342],⟨areaIndex (2,3,8),true,(252369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[321, 332, 22, 354, 8, 6],⟨areaIndex (2,5,8),false,(487041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[322, 333, 23, 355, 28, 12],⟨areaIndex (3,4,8),true,(99787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[323, 334, 24, 356, 15, 12],⟨areaIndex (4,8,9),true,(3329/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[281, 45, 355, 55, 370, 39, 353],⟨areaIndex (1,2,7),true,(31499/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(31499/250000)⟩, ⟨areaIndex (4,8,9),true,(3329/20000)⟩, ⟨areaIndex (3,4,8),true,(99787/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(487041/1000000)⟩, ⟨areaIndex (2,3,8),true,(252369/1000000)⟩, ⟨areaIndex (1,7,8),true,(115417/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(14297/100000)⟩, ⟨areaIndex (5,7,8),true,(142067/1000000)⟩, ⟨areaIndex (4,7,8),true,(56627/500000)⟩,
   ⟨areaIndex (2,3,4),false,(286939/1000000)⟩, ⟨areaIndex (2,4,5),false,(838167/1000000)⟩, ⟨areaIndex (2,3,5),false,(714239/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[322, 32, 351, 0, 48, 47, 358],⟨areaIndex (0,7,8),true,(152369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[321, 23, 26, 353, 355, 346, 38],⟨areaIndex (2,7,9),true,(118673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[321, 335, 26, 27, 41, 17, 340],⟨areaIndex (3,4,7),true,(79293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 25, 346, 54, 374, 47, 371],⟨areaIndex (0,1,7),true,(120843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 340, 42, 34, 16, 22],⟨areaIndex (0,5,8),true,(46637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 12, 345, 348, 352, 9],⟨areaIndex (2,3,7),true,(17203/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 13, 346, 349, 51, 36],⟨areaIndex (2,4,7),true,(181093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 14, 347, 350, 40, 21, 8],⟨areaIndex (4,7,9),true,(43461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[321, 344, 345, 10, 52, 43, 376],⟨areaIndex (0,1,8),true,(155693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[322, 345, 346, 11, 28, 373, 21],⟨areaIndex (0,2,8),true,(424257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[323, 346, 347, 12, 16, 2, 343],⟨areaIndex (7,8,9),true,(61743/500000)⟩⟩, .regular ⟨.polynomial 25,[351, 19],⟨areaIndex (2,4,5),true,(44569/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(44569/62500)⟩, ⟨areaIndex (7,8,9),true,(61743/500000)⟩, ⟨areaIndex (0,2,8),true,(424257/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(155693/1000000)⟩, ⟨areaIndex (4,7,9),true,(43461/200000)⟩, ⟨areaIndex (2,4,7),true,(181093/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(17203/125000)⟩, ⟨areaIndex (0,5,8),true,(46637/250000)⟩, ⟨areaIndex (0,1,7),true,(120843/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(79293/500000)⟩, ⟨areaIndex (2,7,9),true,(118673/1000000)⟩, ⟨areaIndex (0,7,8),true,(152369/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[8, 372, 364],⟨areaIndex (0,1,3),true,(306843/1000000)⟩⟩, .regular ⟨.polynomial 27,[373, 369, 19],⟨areaIndex (0,3,9),true,(32897/100000)⟩⟩,
   .regular ⟨.polynomial 0,[372, 9, 350],⟨areaIndex (0,4,5),true,(93137/250000)⟩⟩, .regular ⟨.polynomial 47,[38, 371, 7],⟨areaIndex (0,4,9),true,(261867/500000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 367, 9],⟨areaIndex (1,2,4),true,(400089/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 22, 357],⟨areaIndex (1,2,8),true,(334413/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[370, 369, 15],⟨areaIndex (1,3,4),true,(172293/500000)⟩⟩, .regular ⟨.polynomial 29,[362, 359, 26],⟨areaIndex (2,5,8),true,(328067/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[363, 18, 353],⟨areaIndex (2,5,9),true,(304673/1000000)⟩⟩, .regular ⟨.polynomial 31,[23, 358, 357],⟨areaIndex (3,4,5),true,(285787/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[358, 23, 42],⟨areaIndex (4,5,9),true,(89629/200000)⟩⟩, .regular ⟨.polynomial 32,[10, 39, 391, 4, 343],⟨areaIndex (0,1,4),true,(237573/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(237573/1000000)⟩, ⟨areaIndex (4,5,9),true,(89629/200000)⟩, ⟨areaIndex (3,4,5),true,(285787/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(304673/1000000)⟩, ⟨areaIndex (2,5,8),true,(328067/1000000)⟩, ⟨areaIndex (1,3,4),true,(172293/500000)⟩,
   ⟨areaIndex (1,2,8),true,(334413/1000000)⟩, ⟨areaIndex (1,2,4),true,(400089/1000000)⟩, ⟨areaIndex (0,4,9),true,(261867/500000)⟩,
   ⟨areaIndex (0,4,5),true,(93137/250000)⟩, ⟨areaIndex (0,3,9),true,(32897/100000)⟩, ⟨areaIndex (0,1,3),true,(306843/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 53,[395, 12, 36, 7, 352],⟨areaIndex (1,2,5),true,(125997/500000)⟩⟩, .regular ⟨.polynomial 33,[389, 368, 37, 18, 35],⟨areaIndex (0,2,7),true,(76773/500000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 5, 371, 14, 37],⟨areaIndex (2,4,9),true,(32377/200000)⟩⟩, .regular ⟨.polynomial 34,[15, 367, 57, 370, 30],⟨areaIndex (2,4,7),true,(181101/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[392, 6, 13, 55, 38],⟨areaIndex (0,3,4),true,(37107/125000)⟩⟩, .regular ⟨.polynomial 6,[393, 365, 387, 17, 354],⟨areaIndex (2,4,8),true,(58833/250000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 366, 388, 8, 355],⟨areaIndex (3,4,8),true,(99881/1000000)⟩⟩, .regular ⟨.polynomial 8,[389, 8, 15, 367, 356],⟨areaIndex (4,8,9),true,(166607/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 370, 5, 10, 45],⟨areaIndex (2,3,4),true,(161913/1000000)⟩⟩, .regular ⟨.polynomial 36,[45, 369, 18, 13, 43],⟨areaIndex (0,5,8),true,(187083/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 30, 19, 34, 46, 385, 362],⟨areaIndex (1,5,7),true,(196453/1000000)⟩⟩, .regular ⟨.polynomial 38,[373, 35, 8, 387, 380, 386, 44],⟨areaIndex (1,7,9),true,(123447/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(123447/1000000)⟩, ⟨areaIndex (1,5,7),true,(196453/1000000)⟩, ⟨areaIndex (0,5,8),true,(187083/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(161913/1000000)⟩, ⟨areaIndex (4,8,9),true,(166607/1000000)⟩, ⟨areaIndex (3,4,8),true,(99881/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(58833/250000)⟩, ⟨areaIndex (0,3,4),true,(37107/125000)⟩, ⟨areaIndex (2,4,7),true,(181101/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(32377/200000)⟩, ⟨areaIndex (0,2,7),true,(76773/500000)⟩, ⟨areaIndex (1,2,5),true,(125997/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 54,[23, 379, 388, 48, 396, 11, 47],⟨areaIndex (0,1,7),true,(12119/100000)⟩⟩, .regular ⟨.polynomial 39,[8, 380, 34, 49, 397, 25, 48],⟨areaIndex (0,4,7),true,(669/3125)⟩⟩,
   .regular ⟨.polynomial 41,[376, 18, 11, 375, 383, 374, 47],⟨areaIndex (5,8,9),true,(9447/50000)⟩⟩, .regular ⟨.polynomial 55,[2, 399, 391],⟨areaIndex (0,1,3),true,(30719/100000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 400, 34],⟨areaIndex (0,2,3),true,(38417/100000)⟩⟩, .regular ⟨.polynomial 13,[399, 7, 377],⟨areaIndex (0,4,5),true,(373083/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 398, 34],⟨areaIndex (0,4,9),true,(104877/200000)⟩⟩, .regular ⟨.polynomial 16,[12, 380, 379],⟨areaIndex (3,4,5),true,(285881/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[380, 12, 5],⟨areaIndex (4,5,9),true,(448547/1000000)⟩⟩, .regular ⟨.polynomial 18,[24],⟨areaIndex (4,5,9),false,(695327/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (0,2,5),true,(373083/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,5),false,(714119/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(714119/1000000)⟩, ⟨areaIndex (0,2,5),true,(373083/1000000)⟩, ⟨areaIndex (4,5,9),false,(695327/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(448547/1000000)⟩, ⟨areaIndex (3,4,5),true,(285881/1000000)⟩, ⟨areaIndex (0,4,9),true,(104877/200000)⟩,
   ⟨areaIndex (0,4,5),true,(373083/1000000)⟩, ⟨areaIndex (0,2,3),true,(38417/100000)⟩, ⟨areaIndex (0,1,3),true,(30719/100000)⟩,
   ⟨areaIndex (5,8,9),true,(9447/50000)⟩, ⟨areaIndex (0,4,7),true,(669/3125)⟩, ⟨areaIndex (0,1,7),true,(12119/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 24,[15],⟨areaIndex (2,4,5),false,(838087/1000000)⟩⟩, .regular ⟨.polynomial 24,[37],⟨areaIndex (2,3,4),false,(17931/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[379, 44, 410, 24, 408, 20, 19],⟨areaIndex (4,7,8),true,(113287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[380, 45, 411, 25, 17, 31, 388],⟨areaIndex (5,7,8),true,(71203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[380, 24, 14, 26, 38, 397, 390],⟨areaIndex (3,7,9),true,(143061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[378, 389, 19, 411, 16, 404, 18],⟨areaIndex (1,7,8),true,(115567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[379, 390, 20, 412, 13, 21, 401],⟨areaIndex (2,3,8),true,(252549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[380, 391, 21, 413, 8, 6],⟨areaIndex (2,5,8),false,(243393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[381, 392, 22, 414, 27, 12],⟨areaIndex (3,4,8),true,(99897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[382, 393, 23, 415, 14, 12],⟨areaIndex (4,8,9),true,(41697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[340, 47, 414, 57, 429, 40, 412],⟨areaIndex (1,2,7),true,(126027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[381, 31, 410, 0, 50, 49, 417],⟨areaIndex (0,7,8),true,(152607/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(152607/1000000)⟩, ⟨areaIndex (1,2,7),true,(126027/1000000)⟩, ⟨areaIndex (4,8,9),true,(41697/250000)⟩,
   ⟨areaIndex (3,4,8),true,(99897/1000000)⟩, ⟨areaIndex (2,5,8),false,(243393/500000)⟩, ⟨areaIndex (2,3,8),true,(252549/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(115567/1000000)⟩, ⟨areaIndex (3,7,9),true,(143061/1000000)⟩, ⟨areaIndex (5,7,8),true,(71203/500000)⟩,
   ⟨areaIndex (4,7,8),true,(113287/1000000)⟩, ⟨areaIndex (2,3,4),false,(17931/62500)⟩, ⟨areaIndex (2,4,5),false,(838087/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[379, 393, 24, 25, 41, 16, 398],⟨areaIndex (3,4,7),true,(158633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 397, 41, 31, 14, 19],⟨areaIndex (0,5,8),true,(93721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 10, 402, 405, 409, 7],⟨areaIndex (2,3,7),true,(13773/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 403, 406, 51, 33],⟨areaIndex (2,4,7),true,(181197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 12, 404, 407, 37, 19, 6],⟨areaIndex (4,7,9),true,(54397/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[378, 401, 402, 8, 25, 41, 433],⟨areaIndex (0,1,8),true,(155759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[379, 402, 403, 9, 25, 430, 19],⟨areaIndex (0,2,8),true,(85031/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[380, 403, 404, 10, 14, 2, 400],⟨areaIndex (7,8,9),true,(123551/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[408, 17],⟨areaIndex (2,4,5),true,(713137/1000000)⟩⟩, .regular ⟨.polynomial 27,[429, 425, 16],⟨areaIndex (0,3,9),true,(329061/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[428, 8, 406],⟨areaIndex (0,4,5),true,(186721/500000)⟩⟩, .regular ⟨.polynomial 47,[33, 427, 6],⟨areaIndex (0,4,9),true,(131167/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(131167/250000)⟩, ⟨areaIndex (0,4,5),true,(186721/500000)⟩, ⟨areaIndex (0,3,9),true,(329061/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(713137/1000000)⟩, ⟨areaIndex (7,8,9),true,(123551/1000000)⟩, ⟨areaIndex (0,2,8),true,(85031/200000)⟩,
   ⟨areaIndex (0,1,8),true,(155759/1000000)⟩, ⟨areaIndex (4,7,9),true,(54397/250000)⟩, ⟨areaIndex (2,4,7),true,(181197/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13773/100000)⟩, ⟨areaIndex (0,5,8),true,(93721/500000)⟩, ⟨areaIndex (3,4,7),true,(158633/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 52,[13, 423, 8],⟨areaIndex (1,2,4),true,(12507/31250)⟩⟩, .regular ⟨.polynomial 48,[14, 19, 413],⟨areaIndex (1,2,8),true,(167297/500000)⟩⟩,
   .regular ⟨.polynomial 28,[426, 425, 13],⟨areaIndex (1,3,4),true,(344633/1000000)⟩⟩, .regular ⟨.polynomial 29,[418, 415, 23],⟨areaIndex (2,5,8),true,(164203/500000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 413, 412],⟨areaIndex (3,4,5),true,(285897/1000000)⟩⟩, .regular ⟨.polynomial 49,[413, 19, 38],⟨areaIndex (4,5,9),true,(56091/125000)⟩⟩,
   .regular ⟨.polynomial 53,[449, 9, 31, 5, 406],⟨areaIndex (1,2,5),true,(252611/1000000)⟩⟩, .regular ⟨.polynomial 33,[443, 422, 32, 15, 30],⟨areaIndex (0,2,7),true,(153863/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 59, 425, 11, 32],⟨areaIndex (2,4,9),true,(3239/20000)⟩⟩, .regular ⟨.polynomial 34,[12, 421, 51, 424, 25],⟨areaIndex (2,4,7),true,(45301/250000)⟩⟩,
   .regular ⟨.polynomial 51,[446, 5, 11, 49, 33],⟨areaIndex (0,3,4),true,(297179/1000000)⟩⟩, .regular ⟨.polynomial 6,[447, 419, 441, 14, 408],⟨areaIndex (2,4,8),true,(117669/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(117669/500000)⟩, ⟨areaIndex (0,3,4),true,(297179/1000000)⟩, ⟨areaIndex (2,4,7),true,(45301/250000)⟩,
   ⟨areaIndex (2,4,9),true,(3239/20000)⟩, ⟨areaIndex (0,2,7),true,(153863/1000000)⟩, ⟨areaIndex (1,2,5),true,(252611/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(56091/125000)⟩, ⟨areaIndex (3,4,5),true,(285897/1000000)⟩, ⟨areaIndex (2,5,8),true,(164203/500000)⟩,
   ⟨areaIndex (1,3,4),true,(344633/1000000)⟩, ⟨areaIndex (1,2,8),true,(167297/500000)⟩, ⟨areaIndex (1,2,4),true,(12507/31250)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 7,[1, 420, 442, 7, 409],⟨areaIndex (3,4,8),true,(19991/200000)⟩⟩, .regular ⟨.polynomial 8,[443, 7, 13, 421, 410],⟨areaIndex (4,8,9),true,(41717/250000)⟩⟩,
   .regular ⟨.polynomial 35,[17, 424, 5, 9, 40],⟨areaIndex (2,3,4),true,(16197/100000)⟩⟩, .regular ⟨.polynomial 36,[40, 423, 16, 11, 38],⟨areaIndex (0,5,8),true,(187733/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 51, 17, 29, 41, 439, 416],⟨areaIndex (1,5,7),true,(98511/500000)⟩⟩, .regular ⟨.polynomial 38,[427, 30, 8, 441, 434, 440, 39],⟨areaIndex (1,7,9),true,(123497/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[50, 433, 442, 43, 450, 11, 42],⟨areaIndex (0,1,7),true,(121489/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 434, 30, 44, 451, 22, 43],⟨areaIndex (0,4,7),true,(214449/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[430, 16, 11, 429, 437, 428, 42],⟨areaIndex (5,8,9),true,(1891/10000)⟩⟩, .regular ⟨.polynomial 55,[2, 453, 445],⟨areaIndex (0,1,3),true,(307489/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 454, 31],⟨areaIndex (0,2,3),true,(384593/1000000)⟩⟩, .regular ⟨.polynomial 13,[453, 7, 431],⟨areaIndex (0,4,5),true,(373733/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(373733/1000000)⟩, ⟨areaIndex (0,2,3),true,(384593/1000000)⟩, ⟨areaIndex (0,1,3),true,(307489/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(1891/10000)⟩, ⟨areaIndex (0,4,7),true,(214449/1000000)⟩, ⟨areaIndex (0,1,7),true,(121489/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(123497/1000000)⟩, ⟨areaIndex (1,5,7),true,(98511/500000)⟩, ⟨areaIndex (0,5,8),true,(187733/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(16197/100000)⟩, ⟨areaIndex (4,8,9),true,(41717/250000)⟩, ⟨areaIndex (3,4,8),true,(19991/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 43,[4, 452, 31],⟨areaIndex (0,4,9),true,(525037/1000000)⟩⟩, .regular ⟨.polynomial 16,[12, 434, 433],⟨areaIndex (3,4,5),true,(57191/200000)⟩⟩,
   .regular ⟨.polynomial 45,[434, 12, 5],⟨areaIndex (4,5,9),true,(56121/125000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (0,2,5),true,(373733/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,3,5),false,(142809/200000)⟩⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (2,4,5),false,(83803/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[431, 39, 462, 22, 460, 18, 17],⟨areaIndex (4,7,8),true,(113307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[432, 40, 463, 23, 15, 27, 440],⟨areaIndex (5,7,8),true,(2228/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[432, 22, 12, 24, 34, 449, 442],⟨areaIndex (3,7,9),true,(143109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[430, 441, 17, 463, 14, 456, 16],⟨areaIndex (1,7,8),true,(28929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[431, 442, 18, 464, 11, 19, 453],⟨areaIndex (2,3,8),true,(252659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[432, 443, 19, 465, 7, 5],⟨areaIndex (2,5,8),false,(486637/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(486637/1000000)⟩, ⟨areaIndex (2,3,8),true,(252659/1000000)⟩, ⟨areaIndex (1,7,8),true,(28929/250000)⟩,
   ⟨areaIndex (3,7,9),true,(143109/1000000)⟩, ⟨areaIndex (5,7,8),true,(2228/15625)⟩, ⟨areaIndex (4,7,8),true,(113307/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(83803/100000)⟩, ⟨areaIndex (2,3,5),false,(142809/200000)⟩, ⟨areaIndex (0,2,5),true,(373733/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(56121/125000)⟩, ⟨areaIndex (3,4,5),true,(57191/200000)⟩, ⟨areaIndex (0,4,9),true,(525037/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[433, 444, 20, 466, 25, 10],⟨areaIndex (3,4,8),true,(19993/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,4,9, true⟩,[434, 445, 21, 467, 12, 10],⟨areaIndex (4,8,9),true,(41743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[392, 42, 466, 50, 481, 36, 464],⟨areaIndex (1,2,7),true,(126051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[433, 29, 462, 0, 45, 44, 469],⟨areaIndex (0,7,8),true,(9547/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[431, 445, 22, 23, 37, 14, 450],⟨areaIndex (3,4,7),true,(31733/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 449, 37, 29, 13, 17],⟨areaIndex (0,5,8),true,(46983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 10, 454, 457, 461, 7],⟨areaIndex (2,3,7),true,(137793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 11, 455, 458, 46, 31],⟨areaIndex (2,4,7),true,(9063/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 12, 456, 459, 35, 17, 6],⟨areaIndex (4,7,9),true,(217761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[430, 453, 454, 8, 12, 0, 450],⟨areaIndex (7,8,9),true,(12359/100000)⟩⟩,
   .regular ⟨.polynomial 25,[458, 15],⟨areaIndex (2,4,5),true,(713157/1000000)⟩⟩, .regular ⟨.polynomial 27,[479, 475, 14],⟨areaIndex (0,3,9),true,(329109/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(329109/1000000)⟩, ⟨areaIndex (2,4,5),true,(713157/1000000)⟩, ⟨areaIndex (7,8,9),true,(12359/100000)⟩,
   ⟨areaIndex (4,7,9),true,(217761/1000000)⟩, ⟨areaIndex (2,4,7),true,(9063/50000)⟩, ⟨areaIndex (2,3,7),true,(137793/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46983/250000)⟩, ⟨areaIndex (3,4,7),true,(31733/200000)⟩, ⟨areaIndex (0,7,8),true,(9547/62500)⟩,
   ⟨areaIndex (1,2,7),true,(126051/1000000)⟩, ⟨areaIndex (4,8,9),true,(41743/250000)⟩, ⟨areaIndex (3,4,8),true,(19993/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 0,[478, 6, 456],⟨areaIndex (0,4,5),true,(93483/250000)⟩⟩, .regular ⟨.polynomial 52,[10, 472, 5],⟨areaIndex (1,2,4),true,(400311/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 16, 462],⟨areaIndex (1,2,8),true,(334767/1000000)⟩⟩, .regular ⟨.polynomial 29,[466, 463, 19],⟨areaIndex (2,5,8),true,(20537/62500)⟩⟩,
   .regular ⟨.polynomial 31,[15, 461, 460],⟨areaIndex (3,4,5),true,(57193/200000)⟩⟩, .regular ⟨.polynomial 53,[496, 6, 25, 3, 453],⟨areaIndex (1,2,5),true,(63239/250000)⟩⟩,
   .regular ⟨.polynomial 33,[490, 469, 26, 10, 24],⟨areaIndex (0,2,7),true,(77021/500000)⟩⟩, .regular ⟨.polynomial 2,[40, 106, 472, 8, 26],⟨areaIndex (2,4,9),true,(80997/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 468, 44, 471, 20],⟨areaIndex (2,4,7),true,(11329/62500)⟩⟩, .regular ⟨.polynomial 51,[493, 4, 8, 42, 27],⟨areaIndex (0,3,4),true,(297373/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[494, 466, 488, 11, 455],⟨areaIndex (2,4,8),true,(235341/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 467, 489, 6, 456],⟨areaIndex (3,4,8),true,(1/10)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(1/10)⟩, ⟨areaIndex (2,4,8),true,(235341/1000000)⟩, ⟨areaIndex (0,3,4),true,(297373/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(11329/62500)⟩, ⟨areaIndex (2,4,9),true,(80997/500000)⟩, ⟨areaIndex (0,2,7),true,(77021/500000)⟩,
   ⟨areaIndex (1,2,5),true,(63239/250000)⟩, ⟨areaIndex (3,4,5),true,(57193/200000)⟩, ⟨areaIndex (2,5,8),true,(20537/62500)⟩,
   ⟨areaIndex (1,2,8),true,(334767/1000000)⟩, ⟨areaIndex (1,2,4),true,(400311/1000000)⟩, ⟨areaIndex (0,4,5),true,(93483/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 35,[13, 470, 4, 7, 86],⟨areaIndex (2,3,4),true,(162007/1000000)⟩⟩, .regular ⟨.polynomial 36,[33, 469, 12, 9, 31],⟨areaIndex (0,5,8),true,(188093/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 43, 13, 23, 34, 485, 462],⟨areaIndex (1,5,7),true,(49357/250000)⟩⟩, .regular ⟨.polynomial 54,[41, 478, 487, 35, 495, 9, 34],⟨areaIndex (0,1,7),true,(12167/100000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 479, 23, 36, 496, 17, 35],⟨areaIndex (0,4,7),true,(214661/1000000)⟩⟩, .regular ⟨.polynomial 55,[1, 497, 489],⟨areaIndex (0,1,3),true,(30767/100000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 498, 23],⟨areaIndex (0,2,3),true,(76967/200000)⟩⟩, .regular ⟨.polynomial 13,[497, 5, 475],⟨areaIndex (0,4,5),true,(374093/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 477, 476],⟨areaIndex (3,4,5),true,(143/500)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (0,2,5),true,(374093/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,3,5),false,(357/500)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (2,4,5),false,(837993/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(837993/1000000)⟩, ⟨areaIndex (2,3,5),false,(357/500)⟩, ⟨areaIndex (0,2,5),true,(374093/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(143/500)⟩, ⟨areaIndex (0,4,5),true,(374093/1000000)⟩, ⟨areaIndex (0,2,3),true,(76967/200000)⟩,
   ⟨areaIndex (0,1,3),true,(30767/100000)⟩, ⟨areaIndex (0,4,7),true,(214661/1000000)⟩, ⟨areaIndex (0,1,7),true,(12167/100000)⟩,
   ⟨areaIndex (1,5,7),true,(49357/250000)⟩, ⟨areaIndex (0,5,8),true,(188093/1000000)⟩, ⟨areaIndex (2,3,4),true,(162007/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[473, 29, 504, 17, 502, 13, 12],⟨areaIndex (4,7,8),true,(113319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[474, 30, 505, 18, 11, 21, 482],⟨areaIndex (5,7,8),true,(28539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[474, 17, 9, 19, 26, 491, 484],⟨areaIndex (3,7,9),true,(4473/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[472, 483, 13, 505, 11, 498, 12],⟨areaIndex (1,7,8),true,(14477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[473, 484, 14, 506, 9, 15, 495],⟨areaIndex (2,3,8),true,(10109/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[474, 485, 15, 507, 7, 5],⟨areaIndex (2,5,8),false,(486551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,4, false⟩,[475, 486, 16, 508, 20, 9],⟨areaIndex (3,4,8),true,(50003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[433, 33, 507, 39, 522, 28, 505],⟨areaIndex (1,2,7),true,(5043/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[8, 488, 28, 21, 10, 12],⟨areaIndex (0,5,8),true,(37641/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 7, 493, 496, 500, 4],⟨areaIndex (2,3,7),true,(13783/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 8, 494, 497, 35, 23],⟨areaIndex (2,4,7),true,(181297/1000000)⟩⟩, .regular ⟨.polynomial 25,[495, 10],⟨areaIndex (2,4,5),true,(713169/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(713169/1000000)⟩, ⟨areaIndex (2,4,7),true,(181297/1000000)⟩, ⟨areaIndex (2,3,7),true,(13783/100000)⟩,
   ⟨areaIndex (0,5,8),true,(37641/200000)⟩, ⟨areaIndex (1,2,7),true,(5043/40000)⟩, ⟨areaIndex (3,4,8),true,(50003/500000)⟩,
   ⟨areaIndex (2,5,8),false,(486551/1000000)⟩, ⟨areaIndex (2,3,8),true,(10109/40000)⟩, ⟨areaIndex (1,7,8),true,(14477/125000)⟩,
   ⟨areaIndex (3,7,9),true,(4473/31250)⟩, ⟨areaIndex (5,7,8),true,(28539/200000)⟩, ⟨areaIndex (4,7,8),true,(113319/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 27,[516, 512, 9],⟨areaIndex (0,3,9),true,(20571/62500)⟩⟩, .regular ⟨.polynomial 0,[515, 4, 493],⟨areaIndex (0,4,5),true,(74841/200000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 509, 3],⟨areaIndex (1,2,4),true,(100093/250000)⟩⟩, .regular ⟨.polynomial 48,[7, 11, 499],⟨areaIndex (1,2,8),true,(334891/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[503, 500, 14],⟨areaIndex (2,5,8),true,(65739/200000)⟩⟩, .regular ⟨.polynomial 31,[10, 498, 497],⟨areaIndex (3,4,5),true,(143003/500000)⟩⟩,
   .regular ⟨.polynomial 53,[533, 6, 20, 3, 490],⟨areaIndex (1,2,5),true,(253153/1000000)⟩⟩, .regular ⟨.polynomial 33,[527, 506, 21, 8, 19],⟨areaIndex (0,2,7),true,(154143/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 143, 509, 8, 21],⟨areaIndex (2,4,9),true,(81011/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 505, 34, 508, 15],⟨areaIndex (2,4,7),true,(181299/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[530, 4, 8, 33, 22],⟨areaIndex (0,3,4),true,(18593/62500)⟩⟩, .regular ⟨.polynomial 6,[531, 503, 525, 11, 492],⟨areaIndex (2,4,8),true,(235343/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(235343/1000000)⟩, ⟨areaIndex (0,3,4),true,(18593/62500)⟩, ⟨areaIndex (2,4,7),true,(181299/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(81011/500000)⟩, ⟨areaIndex (0,2,7),true,(154143/1000000)⟩, ⟨areaIndex (1,2,5),true,(253153/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(143003/500000)⟩, ⟨areaIndex (2,5,8),true,(65739/200000)⟩, ⟨areaIndex (1,2,8),true,(334891/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(100093/250000)⟩, ⟨areaIndex (0,4,5),true,(74841/200000)⟩, ⟨areaIndex (0,3,9),true,(20571/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 7,[1, 504, 526, 6, 493],⟨areaIndex (3,4,8),true,(100027/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 507, 4, 7, 123],⟨areaIndex (2,3,4),true,(16203/100000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 506, 12, 9, 26],⟨areaIndex (0,5,8),true,(37659/200000)⟩⟩, .regular ⟨.polynomial 37,[15, 35, 13, 19, 29, 522, 499],⟨areaIndex (1,5,7),true,(197671/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[34, 515, 524, 30, 532, 9, 29],⟨areaIndex (0,1,7),true,(60887/500000)⟩⟩, .regular ⟨.polynomial 13,[531, 2, 509],⟨areaIndex (0,4,5),true,(74859/200000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 525, 8],⟨areaIndex (1,2,4),true,(200187/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 512, 511],⟨areaIndex (3,4,5),true,(286027/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (0,2,5),true,(74859/200000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(83797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[507, 24, 538, 14, 4, 22, 2],⟨areaIndex (4,5,7),true,(89919/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[508, 25, 539, 15, 8, 18, 516],⟨areaIndex (5,7,8),true,(142753/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(142753/1000000)⟩, ⟨areaIndex (4,5,7),true,(89919/250000)⟩, ⟨areaIndex (2,4,5),false,(83797/100000)⟩,
   ⟨areaIndex (0,2,5),true,(74859/200000)⟩, ⟨areaIndex (3,4,5),true,(286027/1000000)⟩, ⟨areaIndex (1,2,4),true,(200187/500000)⟩,
   ⟨areaIndex (0,4,5),true,(74859/200000)⟩, ⟨areaIndex (0,1,7),true,(60887/500000)⟩, ⟨areaIndex (1,5,7),true,(197671/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(37659/200000)⟩, ⟨areaIndex (2,3,4),true,(16203/100000)⟩, ⟨areaIndex (3,4,8),true,(100027/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[505, 516, 9, 538, 7, 531, 8],⟨areaIndex (1,7,8),true,(28969/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[506, 517, 10, 539, 4, 3],⟨areaIndex (2,5,8),false,(486501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 2, 522, 525, 26, 14],⟨areaIndex (2,4,7),true,(90659/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(90659/500000)⟩, ⟨areaIndex (2,5,8),false,(486501/1000000)⟩, ⟨areaIndex (1,7,8),true,(28969/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(74859/200000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(20571/62500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(200187/500000)⟩, ⟨areaIndex (1,2,8),true,(334891/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(28969/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(90659/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(286027/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(89919/250000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmphlStage1
