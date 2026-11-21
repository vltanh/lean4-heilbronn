module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((41733/250000),(1031407/4000000)), ((14637/125000),(123193/500000)), ((544653/1000000),(673943/1000000)), ((196113/250000),(907/1000)), ((14637/125000),(56319/200000)), ((196113/250000),(956287/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((568563/1000000),(647801/1000000)), ((179271/500000),(87971/200000)), ((6853/10000),(830989/1000000)), ((46601/62500),(829511/1000000)), ((819861/1000000),(1)), ((680741/2000000),(96677/200000))]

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(569722235419/1000000000000)⟩, ⟨areaIndex (1,5,7),false,(111802310683/200000000000)⟩, ⟨areaIndex (1,2,8),false,(461910711817/1000000000000)⟩,
   ⟨areaIndex (1,2,4),false,(556847/1000000)⟩, ⟨areaIndex (1,2,3),false,(505060229/1000000000)⟩, ⟨areaIndex (0,8,9),false,(10874431919/20000000000)⟩,
   ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,5),false,(157871/200000)⟩, ⟨areaIndex (0,3,4),false,(1188685747/1562500000)⟩,
   ⟨areaIndex (0,2,8),false,(1199075435607/2000000000000)⟩, ⟨areaIndex (0,2,5),false,(106396055353/200000000000)⟩, ⟨areaIndex (0,2,3),false,(2781362676199/4000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(13187145279/62500000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(137542393127/400000000000)⟩,
   ⟨areaIndex (2,5,8),true,(127852926313/250000000000)⟩, ⟨areaIndex (2,5,7),true,(70431673523/500000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(196113/250000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,5,7),true,(2664625947/7812500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(196113/250000)⟩,
   ⟨areaIndex (1,2,9),true,(203042575847/2000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(14435166053/40000000000)⟩,
   ⟨areaIndex (0,5,7),true,(1197621671763/4000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(447481078833/800000000000)⟩, ⟨areaIndex (0,2,9),true,(92529934317/400000000000)⟩, ⟨areaIndex (0,2,8),true,(107395119063/250000000000)⟩,
   ⟨areaIndex (0,2,7),true,(99636160023/500000000000)⟩, ⟨areaIndex (0,2,5),true,(1147257623853/4000000000000)⟩, ⟨areaIndex (0,2,3),true,(6290826507/12500000000)⟩,
   ⟨areaIndex (0,1,9),true,(19646248881/125000000000)⟩, ⟨areaIndex (0,1,8),true,(11385005079/62500000000)⟩, ⟨areaIndex (0,1,7),true,(29337030819/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(373814253/1562500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (569722235419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (111802310683/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (461910711817/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (556847/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (505060229/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (10874431919/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (157871/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1188685747/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1199075435607/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (106396055353/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2781362676199/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (5,7,8) true true
      [((-1),[8, 11]), ((1),[5, 8]), ((1),[9, 10]), ((-1),[5, 10])] (13187145279/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (137542393127/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (127852926313/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false true
      [((-1),[2, 9]), ((-1),[5, 8]), ((1),[2, 5])] (70431673523/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (196113/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (2664625947/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (196113/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (203042575847/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (14435166053/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (1197621671763/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (447481078833/800000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (92529934317/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (107395119063/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (99636160023/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1147257623853/4000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6290826507/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (19646248881/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (11385005079/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (29337030819/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (373814253/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,7) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 9 1 3 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 2 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 7 0 3 4 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 8 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 9 0 2 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,3,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,7,8)

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,2,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (1,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 9 1 2 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 8 0 1 7 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 35, 17],⟨areaIndex (0,4,8),false,(574759/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 32, 13],⟨areaIndex (0,5,9),true,(97081/200000)⟩⟩,
   .regular ⟨.polynomial 2,[18, 17, 15],⟨areaIndex (3,5,7),true,(198497/500000)⟩⟩, .regular ⟨.polynomial 2,[3, 19, 18],⟨areaIndex (5,7,8),false,(383723/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[50, 20, 39, 33, 11],⟨areaIndex (1,3,8),true,(120609/1000000)⟩⟩, .regular ⟨.polynomial 4,[46, 21, 40, 30, 12],⟨areaIndex (2,3,8),true,(37929/250000)⟩⟩,
   .regular ⟨.polynomial 5,[35, 37, 3, 48, 34, 4, 7],⟨areaIndex (0,3,9),true,(322877/1000000)⟩⟩, .regular ⟨.polynomial 6,[46, 2, 26, 53, 45, 35, 11],⟨areaIndex (0,7,8),true,(8537/50000)⟩⟩,
   .regular ⟨.polynomial 7,[30, 3, 27, 37, 29, 36, 12],⟨areaIndex (5,7,8),true,(136127/500000)⟩⟩, .regular ⟨.polynomial 7,[31, 4, 28, 38, 30, 37, 5],⟨areaIndex (1,2,3),true,(358343/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 29, 27, 49, 45, 33, 9],⟨areaIndex (2,3,7),true,(68899/500000)⟩⟩, .regular ⟨.polynomial 9,[57, 30, 39, 49, 55, 5, 13],⟨areaIndex (0,3,7),true,(86601/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(86601/500000)⟩, ⟨areaIndex (2,3,7),true,(68899/500000)⟩, ⟨areaIndex (1,2,3),true,(358343/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(136127/500000)⟩, ⟨areaIndex (0,7,8),true,(8537/50000)⟩, ⟨areaIndex (0,3,9),true,(322877/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(37929/250000)⟩, ⟨areaIndex (1,3,8),true,(120609/1000000)⟩, ⟨areaIndex (5,7,8),false,(383723/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(198497/500000)⟩, ⟨areaIndex (0,5,9),true,(97081/200000)⟩, ⟨areaIndex (0,4,8),false,(574759/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[51, 26, 31, 5, 4, 36, 21],⟨areaIndex (3,7,9),true,(2687/25000)⟩⟩, .regular ⟨.polynomial 11,[52, 1, 2],⟨areaIndex (0,2,3),true,(7973/15625)⟩⟩,
   .regular ⟨.polynomial 12,[53, 6, 33],⟨areaIndex (0,2,8),true,(115753/250000)⟩⟩, .regular ⟨.polynomial 13,[3, 46, 2],⟨areaIndex (0,3,9),true,(186841/500000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 31, 7],⟨areaIndex (3,5,7),true,(229127/500000)⟩⟩, .regular ⟨.polynomial 15,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[27, 37, 10, 57, 2, 42, 32],⟨areaIndex (3,7,9),true,(136539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[26, 35, 51, 54, 30, 29],⟨areaIndex (0,2,8),false,(594171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[27, 36, 52, 55, 64, 48, 47],⟨areaIndex (1,7,8),true,(25019/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[28, 37, 53, 56, 7, 46],⟨areaIndex (2,3,8),true,(152541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[29, 38, 54, 57, 62, 4],⟨areaIndex (2,5,8),false,(659487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[30, 39, 55, 58, 60, 47, 43],⟨areaIndex (2,8,9),true,(34713/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(34713/250000)⟩, ⟨areaIndex (2,5,8),false,(659487/1000000)⟩, ⟨areaIndex (2,3,8),true,(152541/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25019/200000)⟩, ⟨areaIndex (0,2,8),false,(594171/1000000)⟩, ⟨areaIndex (3,7,9),true,(136539/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(229127/500000)⟩, ⟨areaIndex (0,3,9),true,(186841/500000)⟩,
   ⟨areaIndex (0,2,8),true,(115753/250000)⟩, ⟨areaIndex (0,2,3),true,(7973/15625)⟩, ⟨areaIndex (3,7,9),true,(2687/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[30, 5, 55, 12, 71, 14, 54],⟨areaIndex (1,2,7),true,(27831/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[29, 14, 53, 0, 68, 10, 60],⟨areaIndex (0,7,8),true,(92729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[3, 17, 45, 48, 51, 4],⟨areaIndex (2,3,7),true,(35801/250000)⟩⟩, .regular ⟨.polynomial 16,[66, 15, 0],⟨areaIndex (0,2,3),true,(257839/500000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 2, 47],⟨areaIndex (0,2,8),true,(47773/100000)⟩⟩, .regular ⟨.polynomial 18,[4, 8, 48],⟨areaIndex (1,2,8),true,(1429/4000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 46, 65, 55, 37],⟨areaIndex (2,3,8),true,(76589/500000)⟩⟩, .regular ⟨.polynomial 19,[53, 46, 50, 14, 27],⟨areaIndex (2,3,7),true,(145203/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 74, 11, 69, 2, 63, 37],⟨areaIndex (1,2,7),true,(141209/1000000)⟩⟩, .regular ⟨.polynomial 9,[79, 52, 61, 4, 77, 2, 35],⟨areaIndex (0,3,7),true,(45817/250000)⟩⟩,
   .regular ⟨.polynomial 11,[73, 0, 2],⟨areaIndex (0,2,3),true,(527743/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 66, 16],⟨areaIndex (0,3,9),true,(412807/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(412807/1000000)⟩, ⟨areaIndex (0,2,3),true,(527743/1000000)⟩, ⟨areaIndex (0,3,7),true,(45817/250000)⟩,
   ⟨areaIndex (1,2,7),true,(141209/1000000)⟩, ⟨areaIndex (2,3,7),true,(145203/1000000)⟩, ⟨areaIndex (2,3,8),true,(76589/500000)⟩,
   ⟨areaIndex (1,2,8),true,(1429/4000)⟩, ⟨areaIndex (0,2,8),true,(47773/100000)⟩, ⟨areaIndex (0,2,3),true,(257839/500000)⟩,
   ⟨areaIndex (2,3,7),true,(35801/250000)⟩, ⟨areaIndex (0,7,8),true,(92729/500000)⟩, ⟨areaIndex (1,2,7),true,(27831/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 21,[3, 64, 4],⟨areaIndex (1,2,3),true,(94853/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[17, 56, 11, 76, 1, 61, 51],⟨areaIndex (3,7,9),true,(8941/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[45, 54, 70, 73, 3, 63],⟨areaIndex (2,3,8),true,(154599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 1, 70, 5, 86, 2, 69],⟨areaIndex (1,2,7),true,(35691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[44, 8, 68, 0, 83, 11, 75],⟨areaIndex (0,7,8),true,(47369/250000)⟩⟩, .regular ⟨.polynomial 17,[80, 0, 60],⟨areaIndex (0,2,8),true,(120437/250000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 70, 10],⟨areaIndex (1,2,3),true,(380967/1000000)⟩⟩, .regular ⟨.polynomial 9,[89, 62, 71, 1, 87, 4, 45],⟨areaIndex (0,3,7),true,(92219/500000)⟩⟩,
   .regular ⟨.polynomial 11,[83, 0, 12],⟨areaIndex (0,2,3),true,(528913/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 76, 7],⟨areaIndex (0,3,9),true,(210247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[26, 65, 5, 85, 0, 70, 60],⟨areaIndex (3,7,9),true,(144259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[54, 63, 79, 82, 2, 72],⟨areaIndex (2,3,8),true,(154737/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(154737/1000000)⟩, ⟨areaIndex (3,7,9),true,(144259/1000000)⟩, ⟨areaIndex (0,3,9),true,(210247/500000)⟩,
   ⟨areaIndex (0,2,3),true,(528913/1000000)⟩, ⟨areaIndex (0,3,7),true,(92219/500000)⟩, ⟨areaIndex (1,2,3),true,(380967/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(120437/250000)⟩, ⟨areaIndex (0,7,8),true,(47369/250000)⟩, ⟨areaIndex (1,2,7),true,(35691/250000)⟩,
   ⟨areaIndex (2,3,8),true,(154599/1000000)⟩, ⟨areaIndex (3,7,9),true,(8941/62500)⟩, ⟨areaIndex (1,2,3),true,(94853/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[54, 1, 79, 4, 95, 5, 78],⟨areaIndex (1,2,7),true,(143037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[53, 17, 77, 0, 92, 7, 84],⟨areaIndex (0,7,8),true,(38043/200000)⟩⟩,
   .regular ⟨.polynomial 17,[89, 0, 69],⟨areaIndex (0,2,8),true,(482487/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 79, 19],⟨areaIndex (1,2,3),true,(9531/25000)⟩⟩,
   .regular ⟨.polynomial 9,[98, 71, 80, 1, 96, 4, 54],⟨areaIndex (0,3,7),true,(184621/1000000)⟩⟩, .regular ⟨.polynomial 11,[92, 0, 21],⟨areaIndex (0,2,3),true,(66137/125000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 85, 7],⟨areaIndex (0,3,9),true,(10547/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[35, 74, 5, 94, 0, 79, 69],⟨areaIndex (3,7,9),true,(36119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[63, 72, 88, 91, 2, 81],⟨areaIndex (2,3,8),true,(154759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[63, 1, 88, 4, 104, 5, 87],⟨areaIndex (1,2,7),true,(35771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[62, 26, 86, 0, 101, 7, 93],⟨areaIndex (0,7,8),true,(190351/1000000)⟩⟩, .regular ⟨.polynomial 17,[98, 0, 78],⟨areaIndex (0,2,8),true,(482623/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(482623/1000000)⟩, ⟨areaIndex (0,7,8),true,(190351/1000000)⟩, ⟨areaIndex (1,2,7),true,(35771/250000)⟩,
   ⟨areaIndex (2,3,8),true,(154759/1000000)⟩, ⟨areaIndex (3,7,9),true,(36119/250000)⟩, ⟨areaIndex (0,3,9),true,(10547/25000)⟩,
   ⟨areaIndex (0,2,3),true,(66137/125000)⟩, ⟨areaIndex (0,3,7),true,(184621/1000000)⟩, ⟨areaIndex (1,2,3),true,(9531/25000)⟩,
   ⟨areaIndex (0,2,8),true,(482487/1000000)⟩, ⟨areaIndex (0,7,8),true,(38043/200000)⟩, ⟨areaIndex (1,2,7),true,(143037/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[2, 88, 28],⟨areaIndex (1,2,3),true,(381287/1000000)⟩⟩, .regular ⟨.polynomial 9,[107, 80, 89, 1, 105, 4, 63],⟨areaIndex (0,3,7),true,(92327/500000)⟩⟩,
   .regular ⟨.polynomial 11,[101, 0, 30],⟨areaIndex (0,2,3),true,(529129/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 94, 7],⟨areaIndex (0,3,9),true,(42213/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[44, 83, 5, 103, 0, 88, 78],⟨areaIndex (3,7,9),true,(28903/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[72, 81, 97, 100, 2, 90],⟨areaIndex (2,3,8),true,(154763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[72, 1, 97, 4, 113, 5, 96],⟨areaIndex (1,2,7),true,(143093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[71, 35, 95, 0, 110, 7, 102],⟨areaIndex (0,7,8),true,(190377/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[107, 0, 87],⟨areaIndex (0,2,8),true,(482649/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 97, 37],⟨areaIndex (1,2,3),true,(23831/62500)⟩⟩,
   .regular ⟨.polynomial 18,[3, 49, 89],⟨areaIndex (1,2,8),true,(90297/250000)⟩⟩, .regular ⟨.polynomial 9,[117, 90, 99, 2, 115, 5, 73],⟨areaIndex (0,3,7),true,(184661/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(184661/1000000)⟩, ⟨areaIndex (1,2,8),true,(90297/250000)⟩, ⟨areaIndex (1,2,3),true,(23831/62500)⟩,
   ⟨areaIndex (0,2,8),true,(482649/1000000)⟩, ⟨areaIndex (0,7,8),true,(190377/1000000)⟩, ⟨areaIndex (1,2,7),true,(143093/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(154763/1000000)⟩, ⟨areaIndex (3,7,9),true,(28903/200000)⟩, ⟨areaIndex (0,3,9),true,(42213/100000)⟩,
   ⟨areaIndex (0,2,3),true,(529129/1000000)⟩, ⟨areaIndex (0,3,7),true,(92327/500000)⟩, ⟨areaIndex (1,2,3),true,(381287/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[116, 48, 103, 1, 114, 91, 52],⟨areaIndex (1,7,9),true,(27139/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 104, 8],⟨areaIndex (0,3,9),true,(13193/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[54, 93, 6, 113, 0, 98, 88],⟨areaIndex (3,7,9),true,(72261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[81, 0, 106, 3, 122, 5, 105],⟨areaIndex (1,2,7),true,(71547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[80, 44, 104, 0, 119, 7, 111],⟨areaIndex (0,7,8),true,(190381/1000000)⟩⟩, .regular ⟨.polynomial 17,[116, 0, 96],⟨areaIndex (0,2,8),true,(482653/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 109, 3],⟨areaIndex (0,3,9),true,(422183/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 58, 98],⟨areaIndex (1,2,8),true,(361189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[60, 99, 3, 119, 1, 104, 94],⟨areaIndex (3,7,9),true,(144523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[85, 49, 109, 5, 124, 3, 116],⟨areaIndex (0,7,8),true,(95191/500000)⟩⟩,
   .regular ⟨.polynomial 17,[121, 0, 101],⟨areaIndex (0,2,8),true,(241327/500000)⟩⟩, .regular ⟨.polynomial 9,[129, 102, 111, 0, 127, 17, 85],⟨areaIndex (0,3,7),true,(92331/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(92331/500000)⟩, ⟨areaIndex (0,2,8),true,(241327/500000)⟩, ⟨areaIndex (0,7,8),true,(95191/500000)⟩,
   ⟨areaIndex (3,7,9),true,(144523/1000000)⟩, ⟨areaIndex (1,2,8),true,(361189/1000000)⟩, ⟨areaIndex (0,3,9),true,(422183/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(482653/1000000)⟩, ⟨areaIndex (0,7,8),true,(190381/1000000)⟩, ⟨areaIndex (1,2,7),true,(71547/500000)⟩,
   ⟨areaIndex (3,7,9),true,(72261/500000)⟩, ⟨areaIndex (0,3,9),true,(13193/31250)⟩, ⟨areaIndex (1,7,9),true,(27139/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[123, 0, 52],⟨areaIndex (0,2,3),true,(529137/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 116, 4],⟨areaIndex (0,3,9),true,(84437/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[66, 105, 4, 125, 0, 110, 100],⟨areaIndex (3,7,9),true,(36131/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[94, 103, 119, 122, 2, 112],⟨areaIndex (2,3,8),true,(38691/250000)⟩⟩,
   .regular ⟨.polynomial 25,[116, 15, 1],⟨areaIndex (1,3,9),true,(2163/6250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(2163/6250)⟩, ⟨areaIndex (2,3,8),true,(38691/250000)⟩, ⟨areaIndex (3,7,9),true,(36131/250000)⟩,
   ⟨areaIndex (0,3,9),true,(84437/200000)⟩, ⟨areaIndex (0,2,3),true,(529137/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(556847/1000000)⟩, ⟨areaIndex (1,2,8),true,(361189/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(203042575847/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(2163/6250)⟩,
   ⟨areaIndex (1,7,8),true,(25019/200000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(38691/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhllStage0
