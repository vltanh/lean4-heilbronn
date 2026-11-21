module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmpp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60303/500000),(462611/1000000)), ((52877/500000),(340669/1000000)), ((707897/1000000),(109523/125000)), ((652603/1000000),(54483/62500)), ((705863/1000000),(109523/125000)), ((131599/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((29637/50000),(783529/1000000)), ((14829/40000),(277867/500000)), ((6681/25000),(518799/1000000)), ((197493/500000),(645801/1000000)), ((854997/1000000),(1)), ((24123/200000),(29467/100000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(239529949297/1000000000000)⟩, ⟨areaIndex (2,5,7),false,(234517215699/500000000000)⟩, ⟨areaIndex (2,4,8),false,(38059/62500)⟩,
   ⟨areaIndex (2,4,5),false,(109523/125000)⟩, ⟨areaIndex (2,3,5),false,(56824789751/62500000000)⟩, ⟨areaIndex (2,3,4),false,(9183627961/31250000000)⟩,
   ⟨areaIndex (1,4,5),false,(109523/125000)⟩, ⟨areaIndex (1,3,9),false,(335839897899/500000000000)⟩, ⟨areaIndex (1,3,5),false,(30826085091/31250000000)⟩,
   ⟨areaIndex (1,2,4),false,(77043/100000)⟩, ⟨areaIndex (1,2,3),false,(4197533769/6250000000)⟩, ⟨areaIndex (0,5,7),false,(344515350713/500000000000)⟩,
   ⟨areaIndex (0,4,9),false,(879387647233/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(48156934531/62500000000)⟩, ⟨areaIndex (0,3,9),false,(751113/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(439697/500000)⟩, ⟨areaIndex (0,3,4),false,(503877001589/1000000000000)⟩, ⟨areaIndex (0,2,7),false,(237875245063/500000000000)⟩,
   ⟨areaIndex (0,2,5),false,(48156934531/62500000000)⟩, ⟨areaIndex (0,2,4),false,(109523/125000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(274902299943/1000000000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(357933/1000000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(705863/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(15477/125000)⟩, ⟨areaIndex (1,5,7),true,(29215597267/100000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(100124544291/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(41009882047/62500000000)⟩, ⟨areaIndex (1,3,4),true,(2406344751/12500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(12081709393/50000000000)⟩, ⟨areaIndex (1,2,4),true,(91807/250000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(17239292049/125000000000)⟩, ⟨areaIndex (0,3,9),true,(280791839009/1000000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(17288968431/125000000000)⟩, ⟨areaIndex (0,2,4),true,(353478024613/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(497205080309/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (239529949297/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (234517215699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (38059/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (109523/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (56824789751/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (9183627961/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (109523/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (335839897899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (30826085091/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (77043/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (4197533769/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (344515350713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (879387647233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (48156934531/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (751113/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (439697/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (503877001589/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (237875245063/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (48156934531/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (109523/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (274902299943/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (357933/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (705863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (15477/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (29215597267/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (100124544291/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (41009882047/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (2406344751/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (12081709393/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (91807/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (17239292049/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false true
      [((1),[13]), ((-1),[0]), ((-1),[3, 12]), ((1),[0, 12])] (280791839009/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (17288968431/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (353478024613/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (497205080309/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 1 2 4 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 1 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 7 0 1 2 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 9 2 4 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 7 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 0 2 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 2 4 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 2 3 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (3,7,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,8,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,8,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 8 2 4 5 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 3 4 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,2,3,7)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,5,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (4,7,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,4,7) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,4,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,4,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,2,3,4)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,2,4,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,5,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,3,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 1 7 0 2 3 4

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 7 0 3 4 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,3,4,7)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (2,4,5,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨0,1,4,7,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 4 0 3 5 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 7 9 1 2 4 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,4,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,2,3,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 5 8 0 2 3 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 7 9 0 1 2 4

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,3,5,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (0,4,9) 7

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨7,0,2,8,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,5,7,8)

def clause88 : Clause := [(relation88.index facts false).getD []]

def terms89 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause89 : Clause := [(terms89.index facts).getD []]

theorem clause89_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause89).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms89 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms89,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation90 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   clause89_holds S hs,
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 53, 49],⟨areaIndex (3,4,8),false,(158939/500000)⟩⟩, .regular ⟨.polynomial 1,[4, 34, 32],⟨areaIndex (4,5,7),false,(63023/125000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 51, 58, 55, 18],⟨areaIndex (0,2,8),true,(889/4000)⟩⟩, .regular ⟨.polynomial 3,[56, 51, 55, 52, 19],⟨areaIndex (0,8,9),true,(44979/250000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 36, 60, 48, 13],⟨areaIndex (0,2,9),true,(24141/250000)⟩⟩, .regular ⟨.polynomial 5,[61, 36, 60, 38, 8],⟨areaIndex (0,2,7),true,(119897/500000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 37, 51, 39, 9],⟨areaIndex (1,2,7),true,(71291/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 38, 43, 40, 10],⟨areaIndex (2,3,7),true,(1767/15625)⟩⟩,
   .regular ⟨.polynomial 8,[50, 0, 49, 44, 18],⟨areaIndex (3,5,7),true,(206587/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 30, 47, 39, 10],⟨areaIndex (1,5,8),true,(105839/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 31, 40, 1, 11],⟨areaIndex (3,5,8),true,(22321/125000)⟩⟩, .regular ⟨.polynomial 11,[45, 32, 41, 34, 12],⟨areaIndex (4,5,8),true,(38893/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(38893/200000)⟩, ⟨areaIndex (3,5,8),true,(22321/125000)⟩, ⟨areaIndex (1,5,8),true,(105839/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(206587/1000000)⟩, ⟨areaIndex (2,3,7),true,(1767/15625)⟩, ⟨areaIndex (1,2,7),true,(71291/500000)⟩,
   ⟨areaIndex (0,2,7),true,(119897/500000)⟩, ⟨areaIndex (0,2,9),true,(24141/250000)⟩, ⟨areaIndex (0,8,9),true,(44979/250000)⟩,
   ⟨areaIndex (0,2,8),true,(889/4000)⟩, ⟨areaIndex (4,5,7),false,(63023/125000)⟩, ⟨areaIndex (3,4,8),false,(158939/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 0, 61, 1, 11],⟨areaIndex (0,5,8),true,(6821/62500)⟩⟩, .regular ⟨.polynomial 13,[8, 39, 61, 48, 27],⟨areaIndex (2,4,9),true,(24471/250000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 75, 45, 74, 47, 73, 17],⟨areaIndex (0,1,7),true,(12789/100000)⟩⟩, .regular ⟨.polynomial 15,[49, 56, 46, 58, 48, 57, 13],⟨areaIndex (1,2,3),true,(357761/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 2, 36, 72, 12, 49, 18],⟨areaIndex (0,7,9),true,(30079/200000)⟩⟩, .regular ⟨.polynomial 17,[59, 50, 55, 54, 58, 51, 26],⟨areaIndex (3,5,7),true,(52841/250000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 49, 45, 63, 59, 52, 22],⟨areaIndex (1,4,7),true,(155991/1000000)⟩⟩, .regular ⟨.polynomial 19,[80, 46, 75, 60, 79, 11, 28],⟨areaIndex (0,3,7),true,(137517/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 55, 51, 46, 53, 45, 23],⟨areaIndex (3,7,9),true,(6049/62500)⟩⟩, .regular ⟨.polynomial 21,[75, 42, 70, 3, 74, 44, 32],⟨areaIndex (3,4,8),true,(103289/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[78, 43, 55, 9, 72, 52, 39],⟨areaIndex (4,5,8),true,(214069/1000000)⟩⟩, .regular ⟨.polynomial 23,[79, 43, 9, 70, 18, 45, 35],⟨areaIndex (2,7,8),true,(2979/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(2979/31250)⟩, ⟨areaIndex (4,5,8),true,(214069/1000000)⟩, ⟨areaIndex (3,4,8),true,(103289/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6049/62500)⟩, ⟨areaIndex (0,3,7),true,(137517/1000000)⟩, ⟨areaIndex (1,4,7),true,(155991/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(52841/250000)⟩, ⟨areaIndex (0,7,9),true,(30079/200000)⟩, ⟨areaIndex (1,2,3),true,(357761/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(12789/100000)⟩, ⟨areaIndex (2,4,9),true,(24471/250000)⟩, ⟨areaIndex (0,5,8),true,(6821/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[61, 45, 52, 0, 58, 48, 28],⟨areaIndex (4,7,8),true,(94617/1000000)⟩⟩, .regular ⟨.polynomial 25,[78, 74, 3],⟨areaIndex (0,3,4),true,(289289/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 9, 5],⟨areaIndex (0,3,9),true,(48087/125000)⟩⟩, .regular ⟨.polynomial 27,[76, 74, 2],⟨areaIndex (0,4,7),true,(280617/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 9, 61],⟨areaIndex (1,2,4),true,(391573/1000000)⟩⟩, .regular ⟨.polynomial 29,[62, 5, 4],⟨areaIndex (2,4,8),true,(56589/200000)⟩⟩,
   .regular ⟨.polynomial 30,[60, 6, 51],⟨areaIndex (2,5,7),true,(17583/62500)⟩⟩, .regular ⟨.polynomial 31,[55, 10, 51],⟨areaIndex (3,8,9),true,(8837/31250)⟩⟩,
   .regular ⟨.polynomial 32,[16],⟨areaIndex (1,2,5),true,(357761/1000000)⟩⟩, .regular ⟨.polynomial 33,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[70],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,0,5, false⟩,[54, 68, 7, 29, 53, 48],⟨areaIndex (0,5,7),false,(86091/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(86091/125000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(357761/1000000)⟩, ⟨areaIndex (3,8,9),true,(8837/31250)⟩, ⟨areaIndex (2,5,7),true,(17583/62500)⟩,
   ⟨areaIndex (2,4,8),true,(56589/200000)⟩, ⟨areaIndex (1,2,4),true,(391573/1000000)⟩, ⟨areaIndex (0,4,7),true,(280617/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(48087/125000)⟩, ⟨areaIndex (0,3,4),true,(289289/1000000)⟩, ⟨areaIndex (4,7,8),true,(94617/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[55, 69, 8, 30, 9, 71, 62],⟨areaIndex (3,7,9),true,(123961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[56, 70, 9, 31, 85, 23],⟨areaIndex (4,7,9),true,(26253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[57, 8, 87, 35, 33, 50],⟨areaIndex (0,8,9),false,(491819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[58, 9, 88, 36, 13, 76],⟨areaIndex (3,4,8),true,(106561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[56, 0, 89, 93, 101, 24, 11],⟨areaIndex (1,2,8),true,(196973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[57, 1, 90, 94, 60, 78],⟨areaIndex (2,4,8),false,(529899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[58, 2, 91, 95, 56, 42],⟨areaIndex (3,8,9),false,(518059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[58, 32, 30, 96, 28, 84, 81],⟨areaIndex (1,7,8),true,(60573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[58, 7, 27, 24, 105, 28, 88],⟨areaIndex (1,2,7),true,(36503/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 66, 92, 32, 19, 73, 72],⟨areaIndex (3,4,8),true,(23901/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[56, 38, 87, 1, 106, 102, 20],⟨areaIndex (0,4,7),true,(340497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[57, 39, 88, 2, 105, 44, 100],⟨areaIndex (0,7,8),true,(110897/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(110897/1000000)⟩, ⟨areaIndex (0,4,7),true,(340497/1000000)⟩, ⟨areaIndex (3,4,8),true,(23901/200000)⟩,
   ⟨areaIndex (1,2,7),true,(36503/250000)⟩, ⟨areaIndex (1,7,8),true,(60573/500000)⟩, ⟨areaIndex (3,8,9),false,(518059/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(529899/1000000)⟩, ⟨areaIndex (1,2,8),true,(196973/1000000)⟩, ⟨areaIndex (3,4,8),true,(106561/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(491819/1000000)⟩, ⟨areaIndex (4,7,9),true,(26253/250000)⟩, ⟨areaIndex (3,7,9),true,(123961/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[58, 40, 89, 3, 87, 18, 2],⟨areaIndex (4,7,8),true,(15633/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[55, 26, 39, 88, 90, 76, 31],⟨areaIndex (3,7,8),true,(105563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[53, 73, 19, 83, 111, 110, 109],⟨areaIndex (0,1,7),true,(152721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[54, 74, 20, 84, 54],⟨areaIndex (4,5,7),false,(15683/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[55, 29, 82, 22, 113, 112, 111],⟨areaIndex (0,1,8),true,(56371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[56, 30, 83, 23, 20, 93],⟨areaIndex (1,5,8),true,(28109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[57, 31, 84, 24, 59, 19],⟨areaIndex (3,4,8),false,(270559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[13, 6, 31, 88, 90, 81, 23],⟨areaIndex (3,7,9),true,(31577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[57, 77, 32, 86, 92, 38],⟨areaIndex (3,5,8),true,(35903/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[14, 77, 1, 7, 41, 16, 101],⟨areaIndex (1,2,7),true,(82939/500000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 34],⟨areaIndex (0,2,4),true,(28523/40000)⟩⟩, .regular ⟨.polynomial 35,[11, 79],⟨areaIndex (0,4,9),true,(710747/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(710747/1000000)⟩, ⟨areaIndex (0,2,4),true,(28523/40000)⟩, ⟨areaIndex (1,2,7),true,(82939/500000)⟩,
   ⟨areaIndex (3,5,8),true,(35903/200000)⟩, ⟨areaIndex (3,7,9),true,(31577/250000)⟩, ⟨areaIndex (3,4,8),false,(270559/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(28109/200000)⟩, ⟨areaIndex (0,1,8),true,(56371/500000)⟩, ⟨areaIndex (4,5,7),false,(15683/31250)⟩,
   ⟨areaIndex (0,1,7),true,(152721/1000000)⟩, ⟨areaIndex (3,7,8),true,(105563/1000000)⟩, ⟨areaIndex (4,7,8),true,(15633/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[10, 81],⟨areaIndex (2,3,5),true,(705413/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 82],⟨areaIndex (2,4,5),true,(362457/500000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 111, 101],⟨areaIndex (0,1,4),true,(149371/500000)⟩⟩, .regular ⟨.polynomial 39,[82, 16, 96],⟨areaIndex (0,2,7),false,(442687/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[117, 113, 18],⟨areaIndex (0,3,4),true,(61101/200000)⟩⟩, .regular ⟨.polynomial 40,[118, 52, 8],⟨areaIndex (0,3,5),true,(381651/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[53, 18, 87],⟨areaIndex (0,5,7),true,(313033/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 48, 100],⟨areaIndex (1,2,4),true,(414869/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 24, 89],⟨areaIndex (1,5,7),true,(354691/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 13, 89],⟨areaIndex (3,8,9),true,(324871/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 32, 90],⟨areaIndex (4,8,9),true,(80769/250000)⟩⟩, .regular ⟨.polynomial 4,[132, 57, 12, 115, 80],⟨areaIndex (0,2,9),true,(24473/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(24473/250000)⟩, ⟨areaIndex (4,8,9),true,(80769/250000)⟩, ⟨areaIndex (3,8,9),true,(324871/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(354691/1000000)⟩, ⟨areaIndex (1,2,4),true,(414869/1000000)⟩, ⟨areaIndex (0,5,7),true,(313033/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(381651/1000000)⟩, ⟨areaIndex (0,3,4),true,(61101/200000)⟩, ⟨areaIndex (0,2,7),false,(442687/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(149371/500000)⟩, ⟨areaIndex (2,4,5),true,(362457/500000)⟩, ⟨areaIndex (2,3,5),true,(705413/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[4, 41, 39, 105, 75],⟨areaIndex (1,2,7),true,(8559/50000)⟩⟩, .regular ⟨.polynomial 7,[110, 42, 12, 106, 76],⟨areaIndex (2,3,7),true,(114629/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[125, 107, 27, 12, 93],⟨areaIndex (4,5,7),true,(296349/1000000)⟩⟩, .regular ⟨.polynomial 47,[28, 61, 15, 108, 94],⟨areaIndex (4,7,9),true,(113479/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[135, 15, 10, 43, 84],⟨areaIndex (0,2,5),true,(204923/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 98, 8, 107, 78],⟨areaIndex (1,5,8),true,(8829/62500)⟩⟩,
   .regular ⟨.polynomial 10,[17, 99, 108, 60, 79],⟨areaIndex (3,5,8),true,(90889/500000)⟩⟩, .regular ⟨.polynomial 49,[32, 48, 12, 112, 27],⟨areaIndex (0,2,7),true,(124441/500000)⟩⟩,
   .regular ⟨.polynomial 12,[133, 57, 129, 1, 25],⟨areaIndex (0,5,8),true,(27213/200000)⟩⟩, .regular ⟨.polynomial 50,[134, 10, 130, 11, 26],⟨areaIndex (0,8,9),true,(696/3125)⟩⟩,
   .regular ⟨.polynomial 50,[135, 11, 131, 12, 43],⟨areaIndex (3,4,8),true,(61261/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 109, 23, 118, 97],⟨areaIndex (2,4,9),true,(50061/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(50061/500000)⟩, ⟨areaIndex (3,4,8),true,(61261/500000)⟩, ⟨areaIndex (0,8,9),true,(696/3125)⟩,
   ⟨areaIndex (0,5,8),true,(27213/200000)⟩, ⟨areaIndex (0,2,7),true,(124441/500000)⟩, ⟨areaIndex (3,5,8),true,(90889/500000)⟩,
   ⟨areaIndex (1,5,8),true,(8829/62500)⟩, ⟨areaIndex (0,2,5),true,(204923/1000000)⟩, ⟨areaIndex (4,7,9),true,(113479/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(296349/1000000)⟩, ⟨areaIndex (2,3,7),true,(114629/1000000)⟩, ⟨areaIndex (1,2,7),true,(8559/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[22, 36, 53, 133, 117, 3, 32],⟨areaIndex (0,2,8),true,(118767/500000)⟩⟩, .regular ⟨.polynomial 17,[127, 118, 16, 122, 126, 23, 94],⟨areaIndex (3,5,7),true,(111857/500000)⟩⟩,
   .regular ⟨.polynomial 18,[129, 55, 113, 53, 127, 24, 52],⟨areaIndex (1,4,7),true,(170723/1000000)⟩⟩, .regular ⟨.polynomial 22,[28, 108, 120, 6, 40, 117, 23],⟨areaIndex (4,5,8),true,(249919/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 108, 4, 40, 16, 39, 100],⟨areaIndex (2,7,8),true,(101959/1000000)⟩⟩, .regular ⟨.polynomial 52,[24, 109, 138, 33, 142, 13, 34],⟨areaIndex (0,7,9),true,(93717/500000)⟩⟩,
   .regular ⟨.polynomial 25,[143, 139, 7],⟨areaIndex (0,3,4),true,(154261/500000)⟩⟩, .regular ⟨.polynomial 53,[18, 132, 17],⟨areaIndex (1,2,3),true,(378809/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 5, 125],⟨areaIndex (1,2,4),true,(434903/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 49, 114],⟨areaIndex (1,5,7),true,(35541/100000)⟩⟩,
   .regular ⟨.polynomial 29,[127, 5, 45],⟨areaIndex (2,4,8),true,(320023/1000000)⟩⟩, .regular ⟨.polynomial 30,[125, 6, 116],⟨areaIndex (2,5,7),true,(287959/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(287959/1000000)⟩, ⟨areaIndex (2,4,8),true,(320023/1000000)⟩, ⟨areaIndex (1,5,7),true,(35541/100000)⟩,
   ⟨areaIndex (1,2,4),true,(434903/1000000)⟩, ⟨areaIndex (1,2,3),true,(378809/1000000)⟩, ⟨areaIndex (0,3,4),true,(154261/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93717/500000)⟩, ⟨areaIndex (2,7,8),true,(101959/1000000)⟩, ⟨areaIndex (4,5,8),true,(249919/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(170723/1000000)⟩, ⟨areaIndex (3,5,7),true,(111857/500000)⟩, ⟨areaIndex (0,2,8),true,(118767/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 55,[47, 20, 116],⟨areaIndex (4,8,9),true,(331543/1000000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(378809/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[37],⟨areaIndex (3,4,5),false,(294587/1000000)⟩⟩, .regular ⟨.polynomial 56,[37],⟨areaIndex (2,3,4),false,(137543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[119, 133, 53, 20, 23, 103],⟨areaIndex (2,5,7),false,(420937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[120, 134, 54, 21, 41, 17],⟨areaIndex (4,7,9),true,(28587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[121, 7, 151, 17, 30, 114],⟨areaIndex (0,8,9),false,(90893/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[118, 24, 22, 156, 52, 144, 9],⟨areaIndex (1,7,8),true,(26619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[116, 7, 22, 153, 13, 130],⟨areaIndex (3,4,8),true,(15769/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[115, 31, 146, 32, 42, 46, 14],⟨areaIndex (0,4,7),true,(358609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[116, 32, 147, 33, 53, 21, 159],⟨areaIndex (0,7,8),true,(116383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[117, 33, 148, 34, 146, 12, 2],⟨areaIndex (4,7,8),true,(66443/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(66443/500000)⟩, ⟨areaIndex (0,7,8),true,(116383/1000000)⟩, ⟨areaIndex (0,4,7),true,(358609/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(15769/125000)⟩, ⟨areaIndex (1,7,8),true,(26619/200000)⟩, ⟨areaIndex (0,8,9),false,(90893/200000)⟩,
   ⟨areaIndex (4,7,9),true,(28587/250000)⟩, ⟨areaIndex (2,5,7),false,(420937/1000000)⟩, ⟨areaIndex (2,3,4),false,(137543/500000)⟩,
   ⟨areaIndex (3,4,5),false,(294587/1000000)⟩, ⟨areaIndex (1,2,5),true,(378809/1000000)⟩, ⟨areaIndex (4,8,9),true,(331543/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[114, 20, 30, 147, 149, 135, 22],⟨areaIndex (3,7,8),true,(53437/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[112, 34, 13, 142, 170, 46, 168],⟨areaIndex (0,1,7),true,(160617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[113, 35, 14, 143, 129, 161],⟨areaIndex (0,4,7),false,(480587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[114, 36, 15, 144, 18, 13],⟨areaIndex (1,2,7),true,(183139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[115, 37, 16, 145, 115],⟨areaIndex (4,5,7),false,(19809/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[116, 25, 143, 18, 174, 50, 172],⟨areaIndex (0,1,8),true,(114837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[117, 26, 144, 19, 14, 15],⟨areaIndex (3,4,8),false,(257757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[73, 7, 26, 148, 150, 141, 45],⟨areaIndex (3,7,9),true,(66847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[15, 137, 27, 146, 18, 22],⟨areaIndex (1,5,8),true,(32443/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[16, 138, 28, 147, 56, 31],⟨areaIndex (3,5,8),true,(205277/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 29],⟨areaIndex (0,2,4),true,(90649/125000)⟩⟩, .regular ⟨.polynomial 35,[12, 139],⟨areaIndex (0,4,9),true,(716233/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(716233/1000000)⟩, ⟨areaIndex (0,2,4),true,(90649/125000)⟩, ⟨areaIndex (3,5,8),true,(205277/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(32443/200000)⟩, ⟨areaIndex (3,7,9),true,(66847/500000)⟩, ⟨areaIndex (3,4,8),false,(257757/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(114837/1000000)⟩, ⟨areaIndex (4,5,7),false,(19809/40000)⟩, ⟨areaIndex (1,2,7),true,(183139/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(480587/1000000)⟩, ⟨areaIndex (0,1,7),true,(160617/1000000)⟩, ⟨areaIndex (3,7,8),true,(53437/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[11, 141],⟨areaIndex (2,3,5),true,(176681/250000)⟩⟩, .regular ⟨.polynomial 37,[13, 142],⟨areaIndex (2,4,5),true,(11449/15625)⟩⟩,
   .regular ⟨.polynomial 38,[8, 171, 161],⟨areaIndex (0,1,4),true,(300837/1000000)⟩⟩, .regular ⟨.polynomial 39,[142, 17, 156],⟨areaIndex (0,2,7),false,(16983/40000)⟩⟩,
   .regular ⟨.polynomial 0,[177, 173, 19],⟨areaIndex (0,3,4),true,(39019/125000)⟩⟩, .regular ⟨.polynomial 40,[178, 44, 7],⟨areaIndex (0,3,5),true,(217171/500000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 19, 18],⟨areaIndex (0,4,8),false,(115659/500000)⟩⟩, .regular ⟨.polynomial 41,[46, 20, 148],⟨areaIndex (0,5,7),true,(43181/125000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 41, 161],⟨areaIndex (1,2,4),true,(223431/500000)⟩⟩, .regular ⟨.polynomial 43,[12, 25, 150],⟨areaIndex (1,5,7),true,(38831/100000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 14, 150],⟨areaIndex (3,8,9),true,(5212/15625)⟩⟩, .regular ⟨.polynomial 45,[23, 29, 151],⟨areaIndex (4,8,9),true,(170117/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(170117/500000)⟩, ⟨areaIndex (3,8,9),true,(5212/15625)⟩, ⟨areaIndex (1,5,7),true,(38831/100000)⟩,
   ⟨areaIndex (1,2,4),true,(223431/500000)⟩, ⟨areaIndex (0,5,7),true,(43181/125000)⟩, ⟨areaIndex (0,4,8),false,(115659/500000)⟩,
   ⟨areaIndex (0,3,5),true,(217171/500000)⟩, ⟨areaIndex (0,3,4),true,(39019/125000)⟩, ⟨areaIndex (0,2,7),false,(16983/40000)⟩,
   ⟨areaIndex (0,1,4),true,(300837/1000000)⟩, ⟨areaIndex (2,4,5),true,(11449/15625)⟩, ⟨areaIndex (2,3,5),true,(176681/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[193, 48, 13, 176, 141],⟨areaIndex (0,2,9),true,(797/8000)⟩⟩, .regular ⟨.polynomial 6,[4, 37, 35, 166, 136],⟨areaIndex (1,2,7),true,(187069/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[171, 38, 13, 167, 137],⟨areaIndex (2,3,7),true,(23141/200000)⟩⟩, .regular ⟨.polynomial 58,[12, 172, 10, 6, 154],⟨areaIndex (1,3,4),true,(12607/62500)⟩⟩,
   .regular ⟨.polynomial 48,[195, 15, 10, 38, 144],⟨areaIndex (0,2,5),true,(14589/62500)⟩⟩, .regular ⟨.polynomial 9,[39, 158, 7, 167, 36],⟨areaIndex (1,5,8),true,(169483/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 159, 168, 52, 37],⟨areaIndex (3,5,8),true,(102783/500000)⟩⟩, .regular ⟨.polynomial 49,[33, 43, 11, 172, 26],⟨areaIndex (0,2,7),true,(273393/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[34, 169, 50, 173, 16],⟨areaIndex (4,7,9),true,(59803/500000)⟩⟩, .regular ⟨.polynomial 12,[194, 53, 190, 2, 26],⟨areaIndex (0,5,8),true,(164341/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[195, 10, 191, 11, 27],⟨areaIndex (0,8,9),true,(243111/1000000)⟩⟩, .regular ⟨.polynomial 50,[196, 11, 192, 12, 40],⟨areaIndex (3,4,8),true,(34471/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(34471/250000)⟩, ⟨areaIndex (0,8,9),true,(243111/1000000)⟩, ⟨areaIndex (0,5,8),true,(164341/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(59803/500000)⟩, ⟨areaIndex (0,2,7),true,(273393/1000000)⟩, ⟨areaIndex (3,5,8),true,(102783/500000)⟩,
   ⟨areaIndex (1,5,8),true,(169483/1000000)⟩, ⟨areaIndex (0,2,5),true,(14589/62500)⟩, ⟨areaIndex (1,3,4),true,(12607/62500)⟩,
   ⟨areaIndex (2,3,7),true,(23141/200000)⟩, ⟨areaIndex (1,2,7),true,(187069/1000000)⟩, ⟨areaIndex (0,2,9),true,(797/8000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[11, 170, 24, 179, 158],⟨areaIndex (2,4,9),true,(12627/125000)⟩⟩, .regular ⟨.polynomial 51,[23, 38, 49, 194, 178, 3, 32],⟨areaIndex (0,2,8),true,(257139/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[188, 179, 16, 183, 187, 24, 155],⟨areaIndex (3,5,7),true,(230061/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 51, 174, 49, 188, 25, 113],⟨areaIndex (1,4,7),true,(178013/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[29, 169, 181, 6, 42, 178, 24],⟨areaIndex (4,5,8),true,(68349/250000)⟩⟩, .regular ⟨.polynomial 23,[30, 169, 4, 42, 16, 41, 161],⟨areaIndex (2,7,8),true,(26279/250000)⟩⟩,
   .regular ⟨.polynomial 52,[25, 170, 199, 34, 203, 9, 35],⟨areaIndex (0,7,9),true,(204017/1000000)⟩⟩, .regular ⟨.polynomial 25,[204, 200, 7],⟨areaIndex (0,3,4),true,(80971/250000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 10, 3],⟨areaIndex (0,4,5),true,(206419/1000000)⟩⟩, .regular ⟨.polynomial 53,[19, 194, 18],⟨areaIndex (1,2,3),true,(197887/500000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 6, 187],⟨areaIndex (1,2,4),true,(229041/500000)⟩⟩, .regular ⟨.polynomial 54,[17, 51, 176],⟨areaIndex (1,5,7),true,(197789/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(197789/500000)⟩, ⟨areaIndex (1,2,4),true,(229041/500000)⟩, ⟨areaIndex (1,2,3),true,(197887/500000)⟩,
   ⟨areaIndex (0,4,5),true,(206419/1000000)⟩, ⟨areaIndex (0,3,4),true,(80971/250000)⟩, ⟨areaIndex (0,7,9),true,(204017/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(26279/250000)⟩, ⟨areaIndex (4,5,8),true,(68349/250000)⟩, ⟨areaIndex (1,4,7),true,(178013/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(230061/1000000)⟩, ⟨areaIndex (0,2,8),true,(257139/1000000)⟩, ⟨areaIndex (2,4,9),true,(12627/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 61,[159, 186, 7],⟨areaIndex (2,4,8),false,(127447/250000)⟩⟩, .regular ⟨.polynomial 29,[190, 7, 49],⟨areaIndex (2,4,8),true,(165501/500000)⟩⟩,
   .regular ⟨.polynomial 30,[188, 8, 179],⟨areaIndex (2,5,7),true,(72779/250000)⟩⟩, .regular ⟨.polynomial 55,[51, 18, 179],⟨areaIndex (4,8,9),true,(86373/250000)⟩⟩,
   .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(197887/500000)⟩⟩, .regular ⟨.polynomial 33,[40],⟨areaIndex (3,4,5),false,(73319/250000)⟩⟩,
   .regular ⟨.polynomial 56,[40],⟨areaIndex (2,3,4),false,(4176/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[182, 196, 57, 23, 26, 166],⟨areaIndex (2,5,7),false,(399799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[183, 197, 58, 24, 11, 42],⟨areaIndex (4,5,7),true,(321807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[180, 26, 23, 218, 55, 206, 9],⟨areaIndex (1,7,8),true,(28161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[178, 6, 23, 215, 178],⟨areaIndex (0,8,9),false,(6889/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[177, 32, 208, 33, 44, 48, 15],⟨areaIndex (0,4,7),true,(183009/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(183009/500000)⟩, ⟨areaIndex (0,8,9),false,(6889/15625)⟩, ⟨areaIndex (1,7,8),true,(28161/200000)⟩,
   ⟨areaIndex (4,5,7),true,(321807/1000000)⟩, ⟨areaIndex (2,5,7),false,(399799/1000000)⟩, ⟨areaIndex (2,3,4),false,(4176/15625)⟩,
   ⟨areaIndex (3,4,5),false,(73319/250000)⟩, ⟨areaIndex (1,2,5),true,(197887/500000)⟩, ⟨areaIndex (4,8,9),true,(86373/250000)⟩,
   ⟨areaIndex (2,5,7),true,(72779/250000)⟩, ⟨areaIndex (2,4,8),true,(165501/500000)⟩, ⟨areaIndex (2,4,8),false,(127447/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[178, 33, 209, 34, 54, 22, 221],⟨areaIndex (0,7,8),true,(119491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[179, 34, 210, 35, 208, 11, 25],⟨areaIndex (4,7,8),true,(138459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[176, 21, 32, 209, 211, 197, 23],⟨areaIndex (3,7,8),true,(107547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[174, 6, 12, 204, 232, 48, 230],⟨areaIndex (0,1,7),true,(81027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[175, 7, 13, 205, 191, 19],⟨areaIndex (0,4,7),false,(470159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[176, 8, 14, 206, 18, 12],⟨areaIndex (1,2,7),true,(6069/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[177, 9, 15, 207, 177],⟨areaIndex (4,5,7),false,(123017/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[178, 26, 205, 17, 236, 52, 234],⟨areaIndex (0,1,8),true,(5753/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[179, 27, 206, 18, 13, 14],⟨areaIndex (3,4,8),false,(254031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[20, 7, 27, 210, 212, 203, 46],⟨areaIndex (3,7,9),true,(68443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[14, 199, 28, 208, 17, 22],⟨areaIndex (1,5,8),true,(184081/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 199],⟨areaIndex (0,4,9),true,(719341/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(719341/1000000)⟩, ⟨areaIndex (1,5,8),true,(184081/1000000)⟩, ⟨areaIndex (3,7,9),true,(68443/500000)⟩,
   ⟨areaIndex (3,4,8),false,(254031/1000000)⟩, ⟨areaIndex (0,1,8),true,(5753/50000)⟩, ⟨areaIndex (4,5,7),false,(123017/250000)⟩,
   ⟨areaIndex (1,2,7),true,(6069/31250)⟩, ⟨areaIndex (0,4,7),false,(470159/1000000)⟩, ⟨areaIndex (0,1,7),true,(81027/500000)⟩,
   ⟨areaIndex (3,7,8),true,(107547/1000000)⟩, ⟨areaIndex (4,7,8),true,(138459/1000000)⟩, ⟨areaIndex (0,7,8),true,(119491/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[9, 201],⟨areaIndex (2,3,5),true,(707397/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 202],⟨areaIndex (2,4,5),true,(738309/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 231, 221],⟨areaIndex (0,1,4),true,(15053/50000)⟩⟩, .regular ⟨.polynomial 39,[43, 15, 216],⟨areaIndex (0,2,4),true,(732411/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[203, 16, 217],⟨areaIndex (0,2,7),false,(208583/500000)⟩⟩, .regular ⟨.polynomial 57,[12, 16, 15],⟨areaIndex (0,4,8),false,(212209/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[44, 17, 207],⟨areaIndex (0,5,7),true,(5888/15625)⟩⟩, .regular ⟨.polynomial 42,[13, 39, 220],⟨areaIndex (1,2,4),true,(465221/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 22, 209],⟨areaIndex (1,5,7),true,(208943/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 11, 209],⟨areaIndex (3,8,9),true,(337433/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 49, 210],⟨areaIndex (4,8,9),true,(70213/200000)⟩⟩, .regular ⟨.polynomial 4,[252, 46, 7, 235, 200],⟨areaIndex (0,2,9),true,(25151/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(25151/250000)⟩, ⟨areaIndex (4,8,9),true,(70213/200000)⟩, ⟨areaIndex (3,8,9),true,(337433/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(208943/500000)⟩, ⟨areaIndex (1,2,4),true,(465221/1000000)⟩, ⟨areaIndex (0,5,7),true,(5888/15625)⟩,
   ⟨areaIndex (0,4,8),false,(212209/1000000)⟩, ⟨areaIndex (0,2,7),false,(208583/500000)⟩, ⟨areaIndex (0,2,4),true,(732411/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(15053/50000)⟩, ⟨areaIndex (2,4,5),true,(738309/1000000)⟩, ⟨areaIndex (2,3,5),true,(707397/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 6,[4, 33, 31, 225, 195],⟨areaIndex (1,2,7),true,(9829/50000)⟩⟩, .regular ⟨.polynomial 7,[230, 34, 12, 226, 196],⟨areaIndex (2,3,7),true,(116223/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 231, 42, 6, 213],⟨areaIndex (1,3,4),true,(214513/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 216, 6, 225, 31],⟨areaIndex (1,5,8),true,(189271/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 217, 226, 49, 32],⟨areaIndex (3,5,8),true,(54517/250000)⟩⟩, .regular ⟨.polynomial 49,[29, 38, 10, 230, 22],⟨areaIndex (0,2,7),true,(287763/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 39, 11, 231, 13],⟨areaIndex (4,5,7),true,(33943/100000)⟩⟩, .regular ⟨.polynomial 59,[31, 228, 48, 232, 14],⟨areaIndex (4,7,9),true,(127079/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[253, 51, 249, 3, 23],⟨areaIndex (0,5,8),true,(179923/1000000)⟩⟩, .regular ⟨.polynomial 50,[254, 10, 250, 11, 24],⟨areaIndex (0,8,9),true,(252057/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[255, 11, 251, 12, 35],⟨areaIndex (3,4,8),true,(145227/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 229, 23, 238, 217],⟨areaIndex (2,4,9),true,(50761/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(50761/500000)⟩, ⟨areaIndex (3,4,8),true,(145227/1000000)⟩, ⟨areaIndex (0,8,9),true,(252057/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(179923/1000000)⟩, ⟨areaIndex (4,7,9),true,(127079/1000000)⟩, ⟨areaIndex (4,5,7),true,(33943/100000)⟩,
   ⟨areaIndex (0,2,7),true,(287763/1000000)⟩, ⟨areaIndex (3,5,8),true,(54517/250000)⟩, ⟨areaIndex (1,5,8),true,(189271/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(214513/1000000)⟩, ⟨areaIndex (2,3,7),true,(116223/1000000)⟩, ⟨areaIndex (1,2,7),true,(9829/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[22, 35, 45, 253, 237, 3, 29],⟨areaIndex (0,2,8),true,(33539/125000)⟩⟩, .regular ⟨.polynomial 17,[247, 238, 16, 242, 246, 23, 214],⟨areaIndex (3,5,7),true,(235487/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 47, 233, 45, 247, 24, 172],⟨areaIndex (1,4,7),true,(37027/200000)⟩⟩, .regular ⟨.polynomial 19,[268, 234, 23, 248, 24, 13, 216],⟨areaIndex (0,3,7),true,(145053/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 229, 241, 7, 40, 238, 23],⟨areaIndex (4,5,8),true,(142493/500000)⟩⟩, .regular ⟨.polynomial 23,[25, 229, 5, 40, 17, 39, 221],⟨areaIndex (2,7,8),true,(107091/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[58, 230, 259, 32, 263, 10, 33],⟨areaIndex (0,7,9),true,(215209/1000000)⟩⟩, .regular ⟨.polynomial 62,[230, 59, 48],⟨areaIndex (0,2,3),false,(204891/250000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 44, 245],⟨areaIndex (0,2,4),true,(746781/1000000)⟩⟩, .regular ⟨.polynomial 64,[15, 26, 49],⟨areaIndex (0,2,5),true,(66199/250000)⟩⟩,
   .regular ⟨.polynomial 25,[267, 263, 11],⟨areaIndex (0,3,4),true,(331227/1000000)⟩⟩, .regular ⟨.polynomial 60,[29, 14, 6],⟨areaIndex (0,4,5),true,(2527/10000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(2527/10000)⟩, ⟨areaIndex (0,3,4),true,(331227/1000000)⟩, ⟨areaIndex (0,2,5),true,(66199/250000)⟩,
   ⟨areaIndex (0,2,4),true,(746781/1000000)⟩, ⟨areaIndex (0,2,3),false,(204891/250000)⟩, ⟨areaIndex (0,7,9),true,(215209/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107091/1000000)⟩, ⟨areaIndex (4,5,8),true,(142493/500000)⟩, ⟨areaIndex (0,3,7),true,(145053/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(37027/200000)⟩, ⟨areaIndex (3,5,7),true,(235487/1000000)⟩, ⟨areaIndex (0,2,8),true,(33539/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[23, 257, 22],⟨areaIndex (1,2,3),true,(405803/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 10, 250],⟨areaIndex (1,2,4),true,(94943/200000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 52, 239],⟨areaIndex (1,5,7),true,(105769/250000)⟩⟩, .regular ⟨.polynomial 61,[222, 249, 10],⟨areaIndex (2,4,8),false,(249099/500000)⟩⟩,
   .regular ⟨.polynomial 29,[253, 10, 50],⟨areaIndex (2,4,8),true,(6771/20000)⟩⟩, .regular ⟨.polynomial 30,[251, 11, 242],⟨areaIndex (2,5,7),true,(293091/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[52, 22, 242],⟨areaIndex (4,8,9),true,(179269/500000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(405803/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[43],⟨areaIndex (3,4,5),false,(292603/1000000)⟩⟩, .regular ⟨.polynomial 56,[43],⟨areaIndex (2,3,4),false,(261691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[245, 259, 58, 28, 12, 229],⟨areaIndex (2,5,7),false,(19453/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[242, 30, 26, 280, 55, 268, 8],⟨areaIndex (1,7,8),true,(14503/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(14503/100000)⟩, ⟨areaIndex (2,5,7),false,(19453/50000)⟩, ⟨areaIndex (2,3,4),false,(261691/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(292603/1000000)⟩, ⟨areaIndex (1,2,5),true,(405803/1000000)⟩, ⟨areaIndex (4,8,9),true,(179269/500000)⟩,
   ⟨areaIndex (2,5,7),true,(293091/1000000)⟩, ⟨areaIndex (2,4,8),true,(6771/20000)⟩, ⟨areaIndex (2,4,8),false,(249099/500000)⟩,
   ⟨areaIndex (1,5,7),true,(105769/250000)⟩, ⟨areaIndex (1,2,4),true,(94943/200000)⟩, ⟨areaIndex (1,2,3),true,(405803/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[240, 5, 26, 277, 240],⟨areaIndex (0,8,9),false,(8557/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[239, 35, 270, 36, 46, 16, 14],⟨areaIndex (0,4,7),true,(37161/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[240, 36, 271, 37, 54, 25, 283],⟨areaIndex (0,7,8),true,(121093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[241, 37, 272, 38, 270, 10, 28],⟨areaIndex (4,7,8),true,(142289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[238, 23, 36, 271, 273, 259, 26],⟨areaIndex (3,7,8),true,(108123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[236, 34, 11, 266, 294, 50, 292],⟨areaIndex (0,1,7),true,(162597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[237, 35, 12, 267, 253, 18],⟨areaIndex (0,4,7),false,(463271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[238, 36, 13, 268, 17, 11],⟨areaIndex (1,2,7),true,(50467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[239, 37, 14, 269, 239],⟨areaIndex (4,5,7),false,(490093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[240, 28, 267, 16, 298, 54, 296],⟨areaIndex (0,1,8),true,(115083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[241, 29, 268, 17, 12, 13],⟨areaIndex (3,4,8),false,(62873/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 7, 29, 272, 274, 265, 49],⟨areaIndex (3,7,9),true,(34657/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(34657/250000)⟩, ⟨areaIndex (3,4,8),false,(62873/250000)⟩, ⟨areaIndex (0,1,8),true,(115083/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(490093/1000000)⟩, ⟨areaIndex (1,2,7),true,(50467/250000)⟩, ⟨areaIndex (0,4,7),false,(463271/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(162597/1000000)⟩, ⟨areaIndex (3,7,8),true,(108123/1000000)⟩, ⟨areaIndex (4,7,8),true,(142289/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(121093/1000000)⟩, ⟨areaIndex (0,4,7),true,(37161/100000)⟩, ⟨areaIndex (0,8,9),false,(8557/20000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[13, 261, 30, 270, 16, 21],⟨areaIndex (1,5,8),true,(198133/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 261],⟨areaIndex (0,4,9),true,(720943/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 263],⟨areaIndex (2,3,5),true,(707973/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 264],⟨areaIndex (2,4,5),true,(742139/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 293, 283],⟨areaIndex (0,1,4),true,(301083/1000000)⟩⟩, .regular ⟨.polynomial 39,[47, 15, 278],⟨areaIndex (0,2,4),true,(752373/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[265, 16, 279],⟨areaIndex (0,2,7),false,(205787/500000)⟩⟩, .regular ⟨.polynomial 65,[39, 36, 7],⟨areaIndex (0,3,9),true,(49889/100000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 17, 16],⟨areaIndex (0,4,8),false,(199889/1000000)⟩⟩, .regular ⟨.polynomial 41,[48, 18, 270],⟨areaIndex (0,5,7),true,(12313/31250)⟩⟩,
   .regular ⟨.polynomial 42,[14, 43, 283],⟨areaIndex (1,2,4),true,(480003/1000000)⟩⟩, .regular ⟨.polynomial 43,[10, 23, 272],⟨areaIndex (1,5,7),true,(436163/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(436163/1000000)⟩, ⟨areaIndex (1,2,4),true,(480003/1000000)⟩, ⟨areaIndex (0,5,7),true,(12313/31250)⟩,
   ⟨areaIndex (0,4,8),false,(199889/1000000)⟩, ⟨areaIndex (0,3,9),true,(49889/100000)⟩, ⟨areaIndex (0,2,7),false,(205787/500000)⟩,
   ⟨areaIndex (0,2,4),true,(752373/1000000)⟩, ⟨areaIndex (0,1,4),true,(301083/1000000)⟩, ⟨areaIndex (2,4,5),true,(742139/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707973/1000000)⟩, ⟨areaIndex (0,4,9),true,(720943/1000000)⟩, ⟨areaIndex (1,5,8),true,(198133/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 44,[19, 12, 272],⟨areaIndex (3,8,9),true,(339751/1000000)⟩⟩, .regular ⟨.polynomial 45,[21, 53, 273],⟨areaIndex (4,8,9),true,(5662/15625)⟩⟩,
   .regular ⟨.polynomial 4,[315, 50, 8, 298, 263],⟨areaIndex (0,2,9),true,(4123/40000)⟩⟩, .regular ⟨.polynomial 6,[4, 33, 31, 288, 258],⟨areaIndex (1,2,7),true,(203637/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 277, 4, 286, 29],⟨areaIndex (1,5,8),true,(201261/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 278, 287, 51, 30],⟨areaIndex (3,5,8),true,(112761/500000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 36, 8, 291, 21],⟨areaIndex (0,2,7),true,(148501/500000)⟩⟩, .regular ⟨.polynomial 49,[29, 37, 9, 292, 12],⟨areaIndex (4,5,7),true,(5526/15625)⟩⟩,
   .regular ⟨.polynomial 59,[30, 289, 49, 293, 13],⟨areaIndex (4,7,9),true,(66299/500000)⟩⟩, .regular ⟨.polynomial 12,[314, 52, 310, 3, 22],⟨areaIndex (0,5,8),true,(94391/500000)⟩⟩,
   .regular ⟨.polynomial 50,[315, 8, 311, 9, 23],⟨areaIndex (0,8,9),true,(129819/500000)⟩⟩, .regular ⟨.polynomial 50,[316, 9, 312, 10, 34],⟨areaIndex (3,4,8),true,(19077/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(19077/125000)⟩, ⟨areaIndex (0,8,9),true,(129819/500000)⟩, ⟨areaIndex (0,5,8),true,(94391/500000)⟩,
   ⟨areaIndex (4,7,9),true,(66299/500000)⟩, ⟨areaIndex (4,5,7),true,(5526/15625)⟩, ⟨areaIndex (0,2,7),true,(148501/500000)⟩,
   ⟨areaIndex (3,5,8),true,(112761/500000)⟩, ⟨areaIndex (1,5,8),true,(201261/1000000)⟩, ⟨areaIndex (1,2,7),true,(203637/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(4123/40000)⟩, ⟨areaIndex (4,8,9),true,(5662/15625)⟩, ⟨areaIndex (3,8,9),true,(339751/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[9, 290, 22, 299, 278],⟨areaIndex (2,4,9),true,(51013/500000)⟩⟩, .regular ⟨.polynomial 51,[21, 34, 43, 314, 298, 3, 28],⟨areaIndex (0,2,8),true,(274809/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[303, 32, 51, 10, 20, 307, 54],⟨areaIndex (1,4,7),true,(192239/1000000)⟩⟩, .regular ⟨.polynomial 17,[309, 300, 15, 304, 308, 23, 276],⟨areaIndex (3,5,7),true,(119443/500000)⟩⟩,
   .regular ⟨.polynomial 67,[53, 297, 294, 9, 20, 301, 280],⟨areaIndex (2,3,7),true,(59599/500000)⟩⟩, .regular ⟨.polynomial 19,[330, 296, 23, 310, 24, 0, 278],⟨areaIndex (0,3,7),true,(37157/250000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 291, 303, 8, 40, 300, 23],⟨areaIndex (4,5,8),true,(148317/500000)⟩⟩, .regular ⟨.polynomial 23,[25, 291, 6, 40, 16, 39, 283],⟨areaIndex (2,7,8),true,(55147/500000)⟩⟩,
   .regular ⟨.polynomial 52,[57, 292, 321, 32, 325, 11, 33],⟨areaIndex (0,7,9),true,(111391/500000)⟩⟩, .regular ⟨.polynomial 62,[292, 58, 47],⟨areaIndex (0,2,3),false,(100831/125000)⟩⟩,
   .regular ⟨.polynomial 63,[15, 44, 307],⟨areaIndex (0,2,4),true,(190403/250000)⟩⟩, .regular ⟨.polynomial 64,[16, 25, 48],⟨areaIndex (0,2,5),true,(150979/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(150979/500000)⟩, ⟨areaIndex (0,2,4),true,(190403/250000)⟩, ⟨areaIndex (0,2,3),false,(100831/125000)⟩,
   ⟨areaIndex (0,7,9),true,(111391/500000)⟩, ⟨areaIndex (2,7,8),true,(55147/500000)⟩, ⟨areaIndex (4,5,8),true,(148317/500000)⟩,
   ⟨areaIndex (0,3,7),true,(37157/250000)⟩, ⟨areaIndex (2,3,7),true,(59599/500000)⟩, ⟨areaIndex (3,5,7),true,(119443/500000)⟩,
   ⟨areaIndex (1,4,7),true,(192239/1000000)⟩, ⟨areaIndex (0,2,8),true,(274809/1000000)⟩, ⟨areaIndex (2,4,9),true,(51013/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 25,[329, 325, 12],⟨areaIndex (0,3,4),true,(42327/125000)⟩⟩, .regular ⟨.polynomial 60,[28, 15, 6],⟨areaIndex (0,4,5),true,(285527/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 319, 9],⟨areaIndex (1,2,3),true,(83167/200000)⟩⟩, .regular ⟨.polynomial 28,[23, 12, 312],⟨areaIndex (1,2,4),true,(122219/250000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 52, 301],⟨areaIndex (1,5,7),true,(439291/1000000)⟩⟩, .regular ⟨.polynomial 61,[284, 311, 10],⟨areaIndex (2,4,8),false,(9731/20000)⟩⟩,
   .regular ⟨.polynomial 29,[315, 10, 50],⟨areaIndex (2,4,8),true,(345583/1000000)⟩⟩, .regular ⟨.polynomial 30,[313, 11, 304],⟨areaIndex (2,5,7),true,(148147/500000)⟩⟩,
   .regular ⟨.polynomial 55,[52, 23, 304],⟨areaIndex (4,8,9),true,(367887/1000000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(83167/200000)⟩⟩,
   .regular ⟨.polynomial 33,[43],⟨areaIndex (3,4,5),false,(292027/1000000)⟩⟩, .regular ⟨.polynomial 56,[43],⟨areaIndex (2,3,4),false,(257861/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(257861/1000000)⟩, ⟨areaIndex (3,4,5),false,(292027/1000000)⟩, ⟨areaIndex (1,2,5),true,(83167/200000)⟩,
   ⟨areaIndex (4,8,9),true,(367887/1000000)⟩, ⟨areaIndex (2,5,7),true,(148147/500000)⟩, ⟨areaIndex (2,4,8),true,(345583/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(9731/20000)⟩, ⟨areaIndex (1,5,7),true,(439291/1000000)⟩, ⟨areaIndex (1,2,4),true,(122219/250000)⟩,
   ⟨areaIndex (1,2,3),true,(83167/200000)⟩, ⟨areaIndex (0,4,5),true,(285527/1000000)⟩, ⟨areaIndex (0,3,4),true,(42327/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[307, 321, 58, 29, 12, 291],⟨areaIndex (2,5,7),false,(94881/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[304, 31, 27, 342, 55, 330, 8],⟨areaIndex (1,7,8),true,(14747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[302, 5, 27, 339, 302],⟨areaIndex (0,8,9),false,(418501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[301, 22, 332, 35, 46, 16, 14],⟨areaIndex (0,4,7),true,(188117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[302, 23, 333, 36, 54, 26, 345],⟨areaIndex (0,7,8),true,(24419/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[303, 24, 334, 37, 332, 10, 29],⟨areaIndex (4,7,8),true,(36513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[300, 23, 37, 333, 335, 321, 26],⟨areaIndex (3,7,8),true,(27121/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[298, 35, 11, 328, 356, 50, 354],⟨areaIndex (0,1,7),true,(81683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[299, 36, 12, 329, 315, 18],⟨areaIndex (0,4,7),false,(57073/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[300, 37, 13, 330, 17, 11],⟨areaIndex (1,2,7),true,(209457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[301, 38, 14, 331, 10, 11],⟨areaIndex (3,4,7),false,(44871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[302, 39, 15, 332, 302],⟨areaIndex (4,5,7),false,(48689/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(48689/100000)⟩, ⟨areaIndex (3,4,7),false,(44871/250000)⟩, ⟨areaIndex (1,2,7),true,(209457/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(57073/125000)⟩, ⟨areaIndex (0,1,7),true,(81683/500000)⟩, ⟨areaIndex (3,7,8),true,(27121/250000)⟩,
   ⟨areaIndex (4,7,8),true,(36513/250000)⟩, ⟨areaIndex (0,7,8),true,(24419/200000)⟩, ⟨areaIndex (0,4,7),true,(188117/500000)⟩,
   ⟨areaIndex (0,8,9),false,(418501/1000000)⟩, ⟨areaIndex (1,7,8),true,(14747/100000)⟩, ⟨areaIndex (2,5,7),false,(94881/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[303, 29, 330, 17, 361, 55, 359],⟨areaIndex (0,1,8),true,(57543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[304, 30, 331, 18, 13, 14],⟨areaIndex (3,4,8),false,(31183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[20, 8, 30, 335, 337, 328, 49],⟨areaIndex (3,7,9),true,(35041/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[14, 324, 31, 333, 17, 22],⟨areaIndex (1,5,8),true,(209543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[15, 325, 32, 334, 337, 4],⟨areaIndex (4,7,8),false,(225483/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 326],⟨areaIndex (2,3,5),true,(354167/500000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 327],⟨areaIndex (2,4,5),true,(372951/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 356, 346],⟨areaIndex (0,1,4),true,(150543/500000)⟩⟩,
   .regular ⟨.polynomial 39,[49, 16, 341],⟨areaIndex (0,2,4),true,(191559/250000)⟩⟩, .regular ⟨.polynomial 39,[328, 17, 342],⟨areaIndex (0,2,7),false,(8139/20000)⟩⟩,
   .regular ⟨.polynomial 65,[40, 37, 7],⟨areaIndex (0,3,9),true,(255787/500000)⟩⟩, .regular ⟨.polynomial 57,[14, 18, 17],⟨areaIndex (0,4,8),false,(188437/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(188437/1000000)⟩, ⟨areaIndex (0,3,9),true,(255787/500000)⟩, ⟨areaIndex (0,2,7),false,(8139/20000)⟩,
   ⟨areaIndex (0,2,4),true,(191559/250000)⟩, ⟨areaIndex (0,1,4),true,(150543/500000)⟩, ⟨areaIndex (2,4,5),true,(372951/500000)⟩,
   ⟨areaIndex (2,3,5),true,(354167/500000)⟩, ⟨areaIndex (4,7,8),false,(225483/1000000)⟩, ⟨areaIndex (1,5,8),true,(209543/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(35041/250000)⟩, ⟨areaIndex (3,4,8),false,(31183/125000)⟩, ⟨areaIndex (0,1,8),true,(57543/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[50, 19, 333],⟨areaIndex (0,5,7),true,(403877/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 46, 346],⟨areaIndex (1,2,4),true,(61837/125000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 24, 335],⟨areaIndex (1,5,7),true,(450013/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 12, 335],⟨areaIndex (3,8,9),true,(21353/62500)⟩⟩,
   .regular ⟨.polynomial 45,[22, 55, 336],⟨areaIndex (4,8,9),true,(7433/20000)⟩⟩, .regular ⟨.polynomial 4,[378, 52, 8, 361, 326],⟨areaIndex (0,2,9),true,(104809/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 353, 0, 355, 44],⟨areaIndex (2,4,9),true,(26107/250000)⟩⟩, .regular ⟨.polynomial 6,[5, 35, 33, 352, 322],⟨areaIndex (1,2,7),true,(105713/500000)⟩⟩,
   .regular ⟨.polynomial 9,[34, 341, 5, 350, 31],⟨areaIndex (1,5,8),true,(21217/100000)⟩⟩, .regular ⟨.polynomial 10,[15, 342, 351, 53, 32],⟨areaIndex (3,5,8),true,(23211/100000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 38, 9, 355, 22],⟨areaIndex (0,2,7),true,(153049/500000)⟩⟩, .regular ⟨.polynomial 49,[31, 39, 10, 356, 13],⟨areaIndex (4,5,7),true,(366227/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(366227/1000000)⟩, ⟨areaIndex (0,2,7),true,(153049/500000)⟩, ⟨areaIndex (3,5,8),true,(23211/100000)⟩,
   ⟨areaIndex (1,5,8),true,(21217/100000)⟩, ⟨areaIndex (1,2,7),true,(105713/500000)⟩, ⟨areaIndex (2,4,9),true,(26107/250000)⟩,
   ⟨areaIndex (0,2,9),true,(104809/1000000)⟩, ⟨areaIndex (4,8,9),true,(7433/20000)⟩, ⟨areaIndex (3,8,9),true,(21353/62500)⟩,
   ⟨areaIndex (1,5,7),true,(450013/1000000)⟩, ⟨areaIndex (1,2,4),true,(61837/125000)⟩, ⟨areaIndex (0,5,7),true,(403877/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 59,[32, 353, 51, 357, 14],⟨areaIndex (4,7,9),true,(34223/250000)⟩⟩, .regular ⟨.polynomial 50,[378, 8, 374, 9, 23],⟨areaIndex (0,8,9),true,(66479/250000)⟩⟩,
   .regular ⟨.polynomial 50,[379, 9, 375, 10, 35],⟨areaIndex (3,4,8),true,(15851/100000)⟩⟩, .regular ⟨.polynomial 69,[376, 348, 34, 56, 22],⟨areaIndex (0,5,8),true,(198979/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[21, 35, 44, 377, 361, 0, 28],⟨areaIndex (0,2,8),true,(281647/1000000)⟩⟩, .regular ⟨.polynomial 66,[366, 33, 52, 9, 20, 370, 55],⟨areaIndex (1,4,7),true,(202169/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[372, 363, 15, 367, 371, 23, 339],⟨areaIndex (3,5,7),true,(120783/500000)⟩⟩, .regular ⟨.polynomial 67,[54, 360, 357, 8, 20, 364, 343],⟨areaIndex (2,3,7),true,(122283/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[393, 359, 23, 373, 24, 0, 341],⟨areaIndex (0,3,7),true,(37877/250000)⟩⟩, .regular ⟨.polynomial 22,[24, 354, 366, 5, 41, 363, 23],⟨areaIndex (4,5,8),true,(958/3125)⟩⟩,
   .regular ⟨.polynomial 23,[25, 354, 15, 41, 16, 40, 346],⟨areaIndex (2,7,8),true,(112939/1000000)⟩⟩, .regular ⟨.polynomial 52,[58, 355, 384, 32, 388, 10, 33],⟨areaIndex (0,7,9),true,(114761/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(114761/500000)⟩, ⟨areaIndex (2,7,8),true,(112939/1000000)⟩, ⟨areaIndex (4,5,8),true,(958/3125)⟩,
   ⟨areaIndex (0,3,7),true,(37877/250000)⟩, ⟨areaIndex (2,3,7),true,(122283/1000000)⟩, ⟨areaIndex (3,5,7),true,(120783/500000)⟩,
   ⟨areaIndex (1,4,7),true,(202169/1000000)⟩, ⟨areaIndex (0,2,8),true,(281647/1000000)⟩, ⟨areaIndex (0,5,8),true,(198979/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(15851/100000)⟩, ⟨areaIndex (0,8,9),true,(66479/250000)⟩, ⟨areaIndex (4,7,9),true,(34223/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 62,[355, 59, 48],⟨areaIndex (0,2,3),false,(795429/1000000)⟩⟩, .regular ⟨.polynomial 63,[14, 45, 370],⟨areaIndex (0,2,4),true,(193833/250000)⟩⟩,
   .regular ⟨.polynomial 64,[15, 25, 49],⟨areaIndex (0,2,5),true,(330451/1000000)⟩⟩, .regular ⟨.polynomial 70,[6, 42, 40],⟨areaIndex (0,3,4),false,(6057/12500)⟩⟩,
   .regular ⟨.polynomial 25,[393, 389, 13],⟨areaIndex (0,3,4),true,(34451/100000)⟩⟩, .regular ⟨.polynomial 60,[29, 13, 7],⟨areaIndex (0,4,5),true,(158551/500000)⟩⟩,
   .regular ⟨.polynomial 53,[22, 383, 10],⟨areaIndex (1,2,3),true,(426709/1000000)⟩⟩, .regular ⟨.polynomial 28,[23, 13, 376],⟨areaIndex (1,2,4),true,(101319/200000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 54, 365],⟨areaIndex (1,5,7),true,(2829/6250)⟩⟩, .regular ⟨.polynomial 71,[378, 61, 21],⟨areaIndex (2,4,5),true,(755521/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[349, 376, 12],⟨areaIndex (2,4,8),false,(29789/62500)⟩⟩, .regular ⟨.polynomial 29,[380, 12, 53],⟨areaIndex (2,4,8),true,(351991/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(351991/1000000)⟩, ⟨areaIndex (2,4,8),false,(29789/62500)⟩, ⟨areaIndex (2,4,5),true,(755521/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(2829/6250)⟩, ⟨areaIndex (1,2,4),true,(101319/200000)⟩, ⟨areaIndex (1,2,3),true,(426709/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(158551/500000)⟩, ⟨areaIndex (0,3,4),true,(34451/100000)⟩, ⟨areaIndex (0,3,4),false,(6057/12500)⟩,
   ⟨areaIndex (0,2,5),true,(330451/1000000)⟩, ⟨areaIndex (0,2,4),true,(193833/250000)⟩, ⟨areaIndex (0,2,3),false,(795429/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[378, 13, 369],⟨areaIndex (2,5,7),true,(298939/1000000)⟩⟩, .regular ⟨.polynomial 55,[55, 24, 369],⟨areaIndex (4,8,9),true,(46993/125000)⟩⟩,
   .regular ⟨.polynomial 32,[7],⟨areaIndex (1,2,5),true,(426709/1000000)⟩⟩, .regular ⟨.polynomial 33,[45],⟨areaIndex (3,4,5),false,(145833/500000)⟩⟩,
   .regular ⟨.polynomial 56,[6],⟨areaIndex (2,3,4),false,(244479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[372, 386, 61, 30, 14, 356],⟨areaIndex (2,5,7),false,(92969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[14, 27, 403, 407, 415, 11, 10],⟨areaIndex (1,2,8),true,(236427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[370, 33, 27, 408, 59, 396, 10],⟨areaIndex (1,7,8),true,(74803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[368, 31, 20, 64, 15, 382],⟨areaIndex (3,4,7),true,(93417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[369, 7, 31, 406, 369],⟨areaIndex (0,8,9),false,(102611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[368, 26, 399, 38, 50, 20, 17],⟨areaIndex (0,4,7),true,(190213/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[369, 27, 400, 39, 58, 30, 412],⟨areaIndex (0,7,8),true,(15393/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(15393/125000)⟩, ⟨areaIndex (0,4,7),true,(190213/500000)⟩, ⟨areaIndex (0,8,9),false,(102611/250000)⟩,
   ⟨areaIndex (3,4,7),true,(93417/1000000)⟩, ⟨areaIndex (1,7,8),true,(74803/500000)⟩, ⟨areaIndex (1,2,8),true,(236427/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(92969/250000)⟩, ⟨areaIndex (2,3,4),false,(244479/1000000)⟩, ⟨areaIndex (3,4,5),false,(145833/500000)⟩,
   ⟨areaIndex (1,2,5),true,(426709/1000000)⟩, ⟨areaIndex (4,8,9),true,(46993/125000)⟩, ⟨areaIndex (2,5,7),true,(298939/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[370, 28, 401, 40, 399, 12, 33],⟨areaIndex (4,7,8),true,(74743/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[367, 27, 40, 400, 402, 4, 30],⟨areaIndex (3,7,8),true,(10887/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[365, 38, 13, 395, 423, 54, 421],⟨areaIndex (0,1,7),true,(32799/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[366, 39, 14, 396, 382, 21],⟨areaIndex (0,4,7),false,(112647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[367, 40, 15, 397, 20, 13],⟨areaIndex (1,2,7),true,(218133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[368, 41, 16, 398, 368],⟨areaIndex (4,5,7),false,(96849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[369, 32, 396, 18, 13, 14],⟨areaIndex (3,4,8),false,(244199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[20, 6, 32, 400, 402, 393, 51],⟨areaIndex (3,7,9),true,(35379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[14, 389, 33, 398, 17, 23],⟨areaIndex (1,5,8),true,(21991/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[15, 390, 34, 399, 63, 38],⟨areaIndex (3,5,8),true,(118777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[16, 391, 35, 400, 403, 4],⟨areaIndex (4,7,8),false,(43757/200000)⟩⟩, .regular ⟨.polynomial 36,[9, 392],⟨areaIndex (2,3,5),true,(8859/12500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(8859/12500)⟩, ⟨areaIndex (4,7,8),false,(43757/200000)⟩, ⟨areaIndex (3,5,8),true,(118777/500000)⟩,
   ⟨areaIndex (1,5,8),true,(21991/100000)⟩, ⟨areaIndex (3,7,9),true,(35379/250000)⟩, ⟨areaIndex (3,4,8),false,(244199/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(96849/200000)⟩, ⟨areaIndex (1,2,7),true,(218133/1000000)⟩, ⟨areaIndex (0,4,7),false,(112647/250000)⟩,
   ⟨areaIndex (0,1,7),true,(32799/200000)⟩, ⟨areaIndex (3,7,8),true,(10887/100000)⟩, ⟨areaIndex (4,7,8),true,(74743/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[49, 13, 405],⟨areaIndex (0,2,4),true,(194881/250000)⟩⟩, .regular ⟨.polynomial 39,[392, 14, 406],⟨areaIndex (0,2,7),false,(201379/500000)⟩⟩,
   .regular ⟨.polynomial 40,[427, 46, 4],⟨areaIndex (0,3,5),true,(529533/1000000)⟩⟩, .regular ⟨.polynomial 65,[42, 39, 7],⟨areaIndex (0,3,9),true,(261273/500000)⟩⟩,
   .regular ⟨.polynomial 57,[12, 16, 15],⟨areaIndex (0,4,8),false,(88979/500000)⟩⟩, .regular ⟨.polynomial 41,[49, 17, 398],⟨areaIndex (0,5,7),true,(415123/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 48, 411],⟨areaIndex (1,2,4),true,(256651/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 23, 400],⟨areaIndex (1,5,7),true,(115629/250000)⟩⟩,
   .regular ⟨.polynomial 1,[413, 31, 56],⟨areaIndex (2,4,5),true,(379083/500000)⟩⟩, .regular ⟨.polynomial 44,[19, 13, 401],⟨areaIndex (3,8,9),true,(171693/500000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 57, 402],⟨areaIndex (4,8,9),true,(189689/500000)⟩⟩, .regular ⟨.polynomial 72,[75, 23, 20, 432, 19],⟨areaIndex (0,1,8),true,(116133/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(116133/1000000)⟩, ⟨areaIndex (4,8,9),true,(189689/500000)⟩, ⟨areaIndex (3,8,9),true,(171693/500000)⟩,
   ⟨areaIndex (2,4,5),true,(379083/500000)⟩, ⟨areaIndex (1,5,7),true,(115629/250000)⟩, ⟨areaIndex (1,2,4),true,(256651/500000)⟩,
   ⟨areaIndex (0,5,7),true,(415123/1000000)⟩, ⟨areaIndex (0,4,8),false,(88979/500000)⟩, ⟨areaIndex (0,3,9),true,(261273/500000)⟩,
   ⟨areaIndex (0,3,5),true,(529533/1000000)⟩, ⟨areaIndex (0,2,7),false,(201379/500000)⟩, ⟨areaIndex (0,2,4),true,(194881/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 4,[445, 65, 11, 428, 393],⟨areaIndex (0,2,9),true,(106703/1000000)⟩⟩, .regular ⟨.polynomial 68,[12, 420, 0, 422, 48],⟨areaIndex (2,4,9),true,(107749/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 37, 35, 419, 389],⟨areaIndex (1,2,7),true,(220421/1000000)⟩⟩, .regular ⟨.polynomial 73,[14, 413, 46, 1, 399],⟨areaIndex (2,3,4),true,(2493/20000)⟩⟩,
   .regular ⟨.polynomial 74,[47, 63, 29, 414, 400],⟨areaIndex (3,4,7),true,(93861/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 410, 9, 419, 35],⟨areaIndex (1,5,8),true,(11119/50000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 411, 420, 59, 36],⟨areaIndex (3,5,8),true,(4753/20000)⟩⟩, .regular ⟨.polynomial 49,[32, 42, 13, 424, 25],⟨areaIndex (0,2,7),true,(314573/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 43, 14, 425, 18],⟨areaIndex (4,5,7),true,(189109/500000)⟩⟩, .regular ⟨.polynomial 59,[34, 422, 57, 426, 19],⟨areaIndex (4,7,9),true,(140841/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[35, 414, 34, 0, 23],⟨areaIndex (0,7,9),true,(120491/500000)⟩⟩, .regular ⟨.polynomial 50,[448, 12, 444, 13, 28],⟨areaIndex (0,8,9),true,(55051/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(55051/200000)⟩, ⟨areaIndex (0,7,9),true,(120491/500000)⟩, ⟨areaIndex (4,7,9),true,(140841/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(189109/500000)⟩, ⟨areaIndex (0,2,7),true,(314573/1000000)⟩, ⟨areaIndex (3,5,8),true,(4753/20000)⟩,
   ⟨areaIndex (1,5,8),true,(11119/50000)⟩, ⟨areaIndex (3,4,7),true,(93861/1000000)⟩, ⟨areaIndex (2,3,4),true,(2493/20000)⟩,
   ⟨areaIndex (1,2,7),true,(220421/1000000)⟩, ⟨areaIndex (2,4,9),true,(107749/1000000)⟩, ⟨areaIndex (0,2,9),true,(106703/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[449, 13, 445, 14, 38],⟨areaIndex (3,4,8),true,(81883/500000)⟩⟩, .regular ⟨.polynomial 69,[446, 418, 37, 63, 26],⟨areaIndex (0,5,8),true,(2651/12500)⟩⟩,
   .regular ⟨.polynomial 51,[17, 38, 49, 447, 431, 0, 32],⟨areaIndex (0,2,8),true,(4546/15625)⟩⟩, .regular ⟨.polynomial 66,[11, 36, 58, 12, 26, 440, 62],⟨areaIndex (1,4,7),true,(106153/500000)⟩⟩,
   .regular ⟨.polynomial 76,[25, 433, 22, 12, 67, 19, 419],⟨areaIndex (3,5,7),true,(246363/1000000)⟩⟩, .regular ⟨.polynomial 67,[60, 430, 427, 9, 25, 434, 413],⟨areaIndex (2,3,7),true,(124963/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[463, 13, 29, 443, 94, 0, 411],⟨areaIndex (0,3,7),true,(154263/1000000)⟩⟩, .regular ⟨.polynomial 22,[30, 424, 436, 5, 44, 433, 29],⟨areaIndex (4,5,8),true,(79203/250000)⟩⟩,
   .regular ⟨.polynomial 23,[31, 424, 18, 44, 19, 43, 416],⟨areaIndex (2,7,8),true,(23133/200000)⟩⟩, .regular ⟨.polynomial 77,[26, 425, 444, 434, 50, 11, 58],⟨areaIndex (1,7,9),true,(94083/500000)⟩⟩,
   .regular ⟨.polynomial 78,[22, 455, 445],⟨areaIndex (0,1,4),true,(302133/1000000)⟩⟩, .regular ⟨.polynomial 62,[426, 66, 54],⟨areaIndex (0,2,3),false,(776153/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(776153/1000000)⟩, ⟨areaIndex (0,1,4),true,(302133/1000000)⟩, ⟨areaIndex (1,7,9),true,(94083/500000)⟩,
   ⟨areaIndex (2,7,8),true,(23133/200000)⟩, ⟨areaIndex (4,5,8),true,(79203/250000)⟩, ⟨areaIndex (0,3,7),true,(154263/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(124963/1000000)⟩, ⟨areaIndex (3,5,7),true,(246363/1000000)⟩, ⟨areaIndex (1,4,7),true,(106153/500000)⟩,
   ⟨areaIndex (0,2,8),true,(4546/15625)⟩, ⟨areaIndex (0,5,8),true,(2651/12500)⟩, ⟨areaIndex (3,4,8),true,(81883/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 79,[16, 5, 6],⟨areaIndex (0,2,3),true,(593799/1000000)⟩⟩, .regular ⟨.polynomial 63,[17, 50, 442],⟨areaIndex (0,2,4),true,(787999/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[18, 32, 56],⟨areaIndex (0,2,5),true,(17891/50000)⟩⟩, .regular ⟨.polynomial 25,[464, 460, 14],⟨areaIndex (0,3,4),true,(174883/500000)⟩⟩,
   .regular ⟨.polynomial 60,[35, 14, 8],⟨areaIndex (0,4,5),true,(175467/500000)⟩⟩, .regular ⟨.polynomial 53,[26, 454, 11],⟨areaIndex (1,2,3),true,(27399/62500)⟩⟩,
   .regular ⟨.polynomial 28,[27, 14, 447],⟨areaIndex (1,2,4),true,(525727/1000000)⟩⟩, .regular ⟨.polynomial 54,[25, 59, 436],⟨areaIndex (1,5,7),true,(232493/500000)⟩⟩,
   .regular ⟨.polynomial 71,[449, 67, 23],⟨areaIndex (2,4,5),true,(770157/1000000)⟩⟩, .regular ⟨.polynomial 29,[450, 12, 56],⟨areaIndex (2,4,8),true,(358151/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[448, 13, 439],⟨areaIndex (2,5,7),true,(60333/200000)⟩⟩, .regular ⟨.polynomial 55,[58, 25, 439],⟨areaIndex (4,8,9),true,(383327/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(383327/1000000)⟩, ⟨areaIndex (2,5,7),true,(60333/200000)⟩, ⟨areaIndex (2,4,8),true,(358151/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(770157/1000000)⟩, ⟨areaIndex (1,5,7),true,(232493/500000)⟩, ⟨areaIndex (1,2,4),true,(525727/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(27399/62500)⟩, ⟨areaIndex (0,4,5),true,(175467/500000)⟩, ⟨areaIndex (0,3,4),true,(174883/500000)⟩,
   ⟨areaIndex (0,2,5),true,(17891/50000)⟩, ⟨areaIndex (0,2,4),true,(787999/1000000)⟩, ⟨areaIndex (0,2,3),true,(593799/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 32,[6],⟨areaIndex (1,2,5),true,(27399/62500)⟩⟩, .regular ⟨.polynomial 56,[33],⟨areaIndex (2,4,5),false,(17507/20000)⟩⟩,
   .regular ⟨.polynomial 56,[5],⟨areaIndex (2,3,4),false,(229843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[442, 456, 64, 31, 12, 1],⟨areaIndex (2,5,7),false,(72879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[439, 33, 26, 477, 61, 465, 8],⟨areaIndex (1,7,8),true,(6061/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, false⟩,[61, 64, 65, 474, 18, 62],⟨areaIndex (0,1,8),true,(116419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[438, 32, 31, 67, 14, 452],⟨areaIndex (3,4,7),true,(96249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[439, 7, 31, 476, 439],⟨areaIndex (0,8,9),false,(403061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[438, 26, 469, 41, 21, 18, 16],⟨areaIndex (0,4,7),true,(192523/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[439, 27, 470, 42, 3, 30, 482],⟨areaIndex (0,7,8),true,(124767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[437, 62, 24, 471, 469, 33, 10],⟨areaIndex (4,7,8),true,(76511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[437, 27, 41, 470, 472, 4, 30],⟨areaIndex (3,7,8),true,(55051/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(55051/500000)⟩, ⟨areaIndex (4,7,8),true,(76511/500000)⟩, ⟨areaIndex (0,7,8),true,(124767/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(192523/500000)⟩, ⟨areaIndex (0,8,9),false,(403061/1000000)⟩, ⟨areaIndex (3,4,7),true,(96249/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(116419/1000000)⟩, ⟨areaIndex (1,7,8),true,(6061/40000)⟩, ⟨areaIndex (2,5,7),false,(72879/200000)⟩,
   ⟨areaIndex (2,3,4),false,(229843/1000000)⟩, ⟨areaIndex (2,4,5),false,(17507/20000)⟩, ⟨areaIndex (1,2,5),true,(27399/62500)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[10, 39, 13, 465, 493, 25, 491],⟨areaIndex (0,1,7),true,(165071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[11, 40, 14, 466, 452, 20],⟨areaIndex (0,4,7),false,(443859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 41, 15, 467, 19, 13],⟨areaIndex (1,2,7),true,(28469/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 42, 16, 468, 13],⟨areaIndex (4,5,7),false,(96137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[14, 32, 466, 18, 14],⟨areaIndex (2,4,8),false,(232769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[0, 6, 32, 470, 472, 463, 55],⟨areaIndex (3,7,9),true,(143019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[14, 459, 33, 468, 17, 22],⟨areaIndex (1,5,8),true,(46111/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[15, 460, 34, 469, 472, 3],⟨areaIndex (4,7,8),false,(26449/125000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 489, 479],⟨areaIndex (0,1,4),true,(302419/1000000)⟩⟩, .regular ⟨.polynomial 39,[49, 12, 474],⟨areaIndex (0,2,4),true,(792619/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[461, 13, 475],⟨areaIndex (0,2,7),false,(199069/500000)⟩⟩, .regular ⟨.polynomial 65,[40, 48, 5],⟨areaIndex (0,3,9),true,(67283/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(67283/125000)⟩, ⟨areaIndex (0,2,7),false,(199069/500000)⟩, ⟨areaIndex (0,2,4),true,(792619/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(302419/1000000)⟩, ⟨areaIndex (4,7,8),false,(26449/125000)⟩, ⟨areaIndex (1,5,8),true,(46111/200000)⟩,
   ⟨areaIndex (3,7,9),true,(143019/1000000)⟩, ⟨areaIndex (2,4,8),false,(232769/500000)⟩, ⟨areaIndex (4,5,7),false,(96137/200000)⟩,
   ⟨areaIndex (1,2,7),true,(28469/125000)⟩, ⟨areaIndex (0,4,7),false,(443859/1000000)⟩, ⟨areaIndex (0,1,7),true,(165071/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 57,[10, 14, 13],⟨areaIndex (0,4,8),false,(16607/100000)⟩⟩, .regular ⟨.polynomial 41,[47, 15, 466],⟨areaIndex (0,5,7),true,(429847/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 46, 479],⟨areaIndex (1,2,4),true,(266529/500000)⟩⟩, .regular ⟨.polynomial 43,[8, 22, 468],⟨areaIndex (1,5,7),true,(11877/25000)⟩⟩,
   .regular ⟨.polynomial 1,[481, 29, 55],⟨areaIndex (2,4,5),true,(772883/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 11, 469],⟨areaIndex (3,8,9),true,(346121/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[19, 56, 470],⟨areaIndex (4,8,9),true,(386863/1000000)⟩⟩, .regular ⟨.polynomial 4,[512, 65, 9, 495, 460],⟨areaIndex (0,2,9),true,(21737/200000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 487, 0, 64, 44],⟨areaIndex (2,4,9),true,(112427/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 34, 32, 486, 31],⟨areaIndex (1,2,7),true,(115139/500000)⟩⟩,
   .regular ⟨.polynomial 73,[12, 480, 42, 1, 466],⟨areaIndex (2,3,4),true,(6427/50000)⟩⟩, .regular ⟨.polynomial 74,[43, 61, 26, 481, 467],⟨areaIndex (3,4,7),true,(48369/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(48369/500000)⟩, ⟨areaIndex (2,3,4),true,(6427/50000)⟩, ⟨areaIndex (1,2,7),true,(115139/500000)⟩,
   ⟨areaIndex (2,4,9),true,(112427/1000000)⟩, ⟨areaIndex (0,2,9),true,(21737/200000)⟩, ⟨areaIndex (4,8,9),true,(386863/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(346121/1000000)⟩, ⟨areaIndex (2,4,5),true,(772883/1000000)⟩, ⟨areaIndex (1,5,7),true,(11877/25000)⟩,
   ⟨areaIndex (1,2,4),true,(266529/500000)⟩, ⟨areaIndex (0,5,7),true,(429847/1000000)⟩, ⟨areaIndex (0,4,8),false,(16607/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 9,[35, 477, 8, 486, 32],⟨areaIndex (1,5,8),true,(58283/250000)⟩⟩, .regular ⟨.polynomial 49,[28, 38, 11, 490, 21],⟨areaIndex (0,2,7),true,(40601/125000)⟩⟩,
   .regular ⟨.polynomial 49,[29, 39, 12, 491, 15],⟨areaIndex (4,5,7),true,(49019/125000)⟩⟩, .regular ⟨.polynomial 59,[30, 488, 64, 492, 16],⟨areaIndex (4,7,9),true,(18279/125000)⟩⟩,
   .regular ⟨.polynomial 75,[31, 480, 30, 0, 20],⟨areaIndex (0,7,9),true,(31933/125000)⟩⟩, .regular ⟨.polynomial 80,[510, 36, 31, 500, 21],⟨areaIndex (0,1,8),true,(121437/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[515, 11, 511, 12, 34],⟨areaIndex (3,4,8),true,(42281/250000)⟩⟩, .regular ⟨.polynomial 69,[512, 484, 33, 59, 23],⟨areaIndex (0,5,8),true,(113843/500000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 34, 45, 513, 497, 0, 28],⟨areaIndex (0,2,8),true,(12121/40000)⟩⟩, .regular ⟨.polynomial 67,[53, 494, 491, 7, 21, 498, 477],⟨areaIndex (2,3,7),true,(16033/125000)⟩⟩,
   .regular ⟨.polynomial 19,[527, 10, 24, 507, 25, 0, 475],⟨areaIndex (0,3,7),true,(157703/1000000)⟩⟩, .regular ⟨.polynomial 81,[58, 488, 1, 3, 0, 497, 24],⟨areaIndex (3,5,8),true,(62223/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(62223/250000)⟩, ⟨areaIndex (0,3,7),true,(157703/1000000)⟩, ⟨areaIndex (2,3,7),true,(16033/125000)⟩,
   ⟨areaIndex (0,2,8),true,(12121/40000)⟩, ⟨areaIndex (0,5,8),true,(113843/500000)⟩, ⟨areaIndex (3,4,8),true,(42281/250000)⟩,
   ⟨areaIndex (0,1,8),true,(121437/1000000)⟩, ⟨areaIndex (0,7,9),true,(31933/125000)⟩, ⟨areaIndex (4,7,9),true,(18279/125000)⟩,
   ⟨areaIndex (4,5,7),true,(49019/125000)⟩, ⟨areaIndex (0,2,7),true,(40601/125000)⟩, ⟨areaIndex (1,5,8),true,(58283/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 22,[26, 489, 501, 4, 39, 498, 25],⟨areaIndex (4,5,8),true,(20517/62500)⟩⟩, .regular ⟨.polynomial 23,[27, 489, 16, 39, 17, 38, 481],⟨areaIndex (2,7,8),true,(118687/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[531, 10, 23, 9, 29, 499, 489],⟨areaIndex (1,7,9),true,(203041/1000000)⟩⟩, .regular ⟨.polynomial 78,[9, 520, 510],⟨areaIndex (0,1,4),true,(307437/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[491, 60, 49],⟨areaIndex (0,2,3),false,(756261/1000000)⟩⟩, .regular ⟨.polynomial 63,[15, 44, 506],⟨areaIndex (0,2,4),true,(401427/500000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 28, 50],⟨areaIndex (0,2,5),true,(19513/50000)⟩⟩, .regular ⟨.polynomial 25,[528, 524, 12],⟨areaIndex (0,3,4),true,(88781/250000)⟩⟩,
   .regular ⟨.polynomial 83,[529, 12, 8],⟨areaIndex (0,3,5),true,(284789/500000)⟩⟩, .regular ⟨.polynomial 60,[32, 13, 8],⟨areaIndex (0,4,5),true,(6092/15625)⟩⟩,
   .regular ⟨.polynomial 53,[24, 519, 12],⟨areaIndex (1,2,3),true,(225771/500000)⟩⟩, .regular ⟨.polynomial 54,[22, 54, 500],⟨areaIndex (1,5,7),true,(477657/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(477657/1000000)⟩, ⟨areaIndex (1,2,3),true,(225771/500000)⟩, ⟨areaIndex (0,4,5),true,(6092/15625)⟩,
   ⟨areaIndex (0,3,5),true,(284789/500000)⟩, ⟨areaIndex (0,3,4),true,(88781/250000)⟩, ⟨areaIndex (0,2,5),true,(19513/50000)⟩,
   ⟨areaIndex (0,2,4),true,(401427/500000)⟩, ⟨areaIndex (0,2,3),false,(756261/1000000)⟩, ⟨areaIndex (0,1,4),true,(307437/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(203041/1000000)⟩, ⟨areaIndex (2,7,8),true,(118687/1000000)⟩, ⟨areaIndex (4,5,8),true,(20517/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 29,[513, 10, 49],⟨areaIndex (2,4,8),true,(364709/1000000)⟩⟩, .regular ⟨.polynomial 30,[511, 11, 502],⟨areaIndex (2,5,7),true,(304687/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[51, 22, 502],⟨areaIndex (4,8,9),true,(196127/500000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(225771/500000)⟩⟩,
   .regular ⟨.polynomial 56,[29],⟨areaIndex (2,4,5),false,(43573/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[504, 518, 56, 27, 10, 0],⟨areaIndex (2,5,7),false,(354569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[501, 18, 22, 539, 53, 527, 6],⟨areaIndex (1,7,8),true,(154077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[497, 21, 528, 33, 15, 13, 11],⟨areaIndex (0,4,7),true,(39239/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[498, 22, 529, 34, 26, 23, 541],⟨areaIndex (0,7,8),true,(127513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[496, 51, 18, 530, 528, 26, 6],⟨areaIndex (4,7,8),true,(31489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[5, 31, 8, 523, 551, 18, 549],⟨areaIndex (0,1,7),true,(167973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[6, 32, 9, 524, 18, 15, 14],⟨areaIndex (0,3,7),false,(1131/5000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(1131/5000)⟩, ⟨areaIndex (0,1,7),true,(167973/1000000)⟩, ⟨areaIndex (4,7,8),true,(31489/200000)⟩,
   ⟨areaIndex (0,7,8),true,(127513/1000000)⟩, ⟨areaIndex (0,4,7),true,(39239/100000)⟩, ⟨areaIndex (1,7,8),true,(154077/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(354569/1000000)⟩, ⟨areaIndex (2,4,5),false,(43573/50000)⟩, ⟨areaIndex (1,2,5),true,(225771/500000)⟩,
   ⟨areaIndex (4,8,9),true,(196127/500000)⟩, ⟨areaIndex (2,5,7),true,(304687/1000000)⟩, ⟨areaIndex (2,4,8),true,(364709/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[7, 33, 10, 525, 511, 14],⟨areaIndex (0,4,7),false,(217367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 34, 11, 526, 8],⟨areaIndex (4,5,7),false,(473773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[9, 25, 524, 13, 9],⟨areaIndex (2,4,8),false,(112547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[0, 5, 25, 528, 530, 521, 45],⟨areaIndex (3,7,9),true,(145289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[10, 517, 26, 526, 12, 16],⟨areaIndex (1,5,8),true,(243719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[11, 518, 27, 527, 530, 3],⟨areaIndex (4,7,8),false,(12553/62500)⟩⟩,
   .regular ⟨.polynomial 39,[40, 10, 531],⟨areaIndex (0,2,4),true,(405099/500000)⟩⟩, .regular ⟨.polynomial 39,[518, 11, 532],⟨areaIndex (0,2,7),false,(195397/500000)⟩⟩,
   .regular ⟨.polynomial 65,[33, 39, 4],⟨areaIndex (0,3,9),true,(69807/125000)⟩⟩, .regular ⟨.polynomial 57,[8, 12, 11],⟨areaIndex (0,4,8),false,(9361/62500)⟩⟩,
   .regular ⟨.polynomial 84,[514, 14, 42],⟨areaIndex (0,7,9),false,(170383/500000)⟩⟩, .regular ⟨.polynomial 41,[39, 14, 524],⟨areaIndex (0,5,7),true,(448199/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(448199/1000000)⟩, ⟨areaIndex (0,7,9),false,(170383/500000)⟩, ⟨areaIndex (0,4,8),false,(9361/62500)⟩,
   ⟨areaIndex (0,3,9),true,(69807/125000)⟩, ⟨areaIndex (0,2,7),false,(195397/500000)⟩, ⟨areaIndex (0,2,4),true,(405099/500000)⟩,
   ⟨areaIndex (4,7,8),false,(12553/62500)⟩, ⟨areaIndex (1,5,8),true,(243719/1000000)⟩, ⟨areaIndex (3,7,9),true,(145289/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(112547/250000)⟩, ⟨areaIndex (4,5,7),false,(473773/1000000)⟩, ⟨areaIndex (0,4,7),false,(217367/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 43,[7, 17, 525],⟨areaIndex (1,5,7),true,(122699/250000)⟩⟩, .regular ⟨.polynomial 1,[538, 23, 46],⟨areaIndex (2,4,5),true,(789839/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[567, 53, 7, 550, 515],⟨areaIndex (0,2,9),true,(111371/1000000)⟩⟩, .regular ⟨.polynomial 68,[8, 542, 0, 52, 34],⟨areaIndex (2,4,9),true,(59281/500000)⟩⟩,
   .regular ⟨.polynomial 73,[9, 534, 32, 0, 520],⟨areaIndex (2,3,4),true,(133561/1000000)⟩⟩, .regular ⟨.polynomial 74,[33, 49, 21, 535, 521],⟨areaIndex (3,4,7),true,(2011/20000)⟩⟩,
   .regular ⟨.polynomial 85,[19, 0, 22, 551, 18],⟨areaIndex (1,4,7),true,(117997/500000)⟩⟩, .regular ⟨.polynomial 49,[23, 29, 7, 544, 17],⟨areaIndex (0,2,7),true,(42541/125000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 30, 8, 545, 12],⟨areaIndex (4,5,7),true,(25787/62500)⟩⟩, .regular ⟨.polynomial 59,[25, 542, 52, 546, 13],⟨areaIndex (4,7,9),true,(77087/500000)⟩⟩,
   .regular ⟨.polynomial 86,[2, 534, 25, 543, 11],⟨areaIndex (2,7,8),true,(399/3125)⟩⟩, .regular ⟨.polynomial 75,[27, 535, 26, 1, 17],⟨areaIndex (0,7,9),true,(279571/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(279571/1000000)⟩, ⟨areaIndex (2,7,8),true,(399/3125)⟩, ⟨areaIndex (4,7,9),true,(77087/500000)⟩,
   ⟨areaIndex (4,5,7),true,(25787/62500)⟩, ⟨areaIndex (0,2,7),true,(42541/125000)⟩, ⟨areaIndex (1,4,7),true,(117997/500000)⟩,
   ⟨areaIndex (3,4,7),true,(2011/20000)⟩, ⟨areaIndex (2,3,4),true,(133561/1000000)⟩, ⟨areaIndex (2,4,9),true,(59281/500000)⟩,
   ⟨areaIndex (0,2,9),true,(111371/1000000)⟩, ⟨areaIndex (2,4,5),true,(789839/1000000)⟩, ⟨areaIndex (1,5,7),true,(122699/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 87,[5, 34, 11, 549, 22],⟨areaIndex (1,2,7),true,(248111/1000000)⟩⟩, .regular ⟨.polynomial 80,[566, 30, 28, 556, 19],⟨areaIndex (0,1,8),true,(65193/500000)⟩⟩,
   .regular ⟨.polynomial 69,[567, 539, 29, 49, 20],⟨areaIndex (0,5,8),true,(251473/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 30, 37, 568, 552, 0, 25],⟨areaIndex (0,2,8),true,(40219/125000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 29, 44, 3, 21, 561, 47],⟨areaIndex (1,4,7),true,(49161/200000)⟩⟩, .regular ⟨.polynomial 67,[45, 550, 547, 9, 20, 554, 533],⟨areaIndex (2,3,7),true,(132607/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[23, 543, 555, 3, 34, 552, 22],⟨areaIndex (4,5,8),true,(346033/1000000)⟩⟩, .regular ⟨.polynomial 52,[47, 543, 572, 27, 576, 9, 20],⟨areaIndex (3,4,8),true,(89323/500000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 573, 563],⟨areaIndex (0,1,4),true,(158193/500000)⟩⟩, .regular ⟨.polynomial 63,[13, 37, 558],⟨areaIndex (0,2,4),true,(412859/500000)⟩⟩,
   .regular ⟨.polynomial 25,[579, 575, 2],⟨areaIndex (0,3,4),true,(182323/500000)⟩⟩, .regular ⟨.polynomial 60,[25, 8, 4],⟨areaIndex (0,4,5),true,(44773/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(44773/100000)⟩, ⟨areaIndex (0,3,4),true,(182323/500000)⟩, ⟨areaIndex (0,2,4),true,(412859/500000)⟩,
   ⟨areaIndex (0,1,4),true,(158193/500000)⟩, ⟨areaIndex (3,4,8),true,(89323/500000)⟩, ⟨areaIndex (4,5,8),true,(346033/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(132607/1000000)⟩, ⟨areaIndex (1,4,7),true,(49161/200000)⟩, ⟨areaIndex (0,2,8),true,(40219/125000)⟩,
   ⟨areaIndex (0,5,8),true,(251473/1000000)⟩, ⟨areaIndex (0,1,8),true,(65193/500000)⟩, ⟨areaIndex (1,2,7),true,(248111/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 88,[9, 39, 549],⟨areaIndex (0,5,7),true,(235993/500000)⟩⟩, .regular ⟨.polynomial 28,[12, 8, 562],⟨areaIndex (1,2,4),true,(146729/250000)⟩⟩,
   .regular ⟨.polynomial 30,[560, 15, 551],⟨areaIndex (2,5,7),true,(3921/12500)⟩⟩, .regular ⟨.polynomial 89,[3],⟨areaIndex (0,2,5),true,(44773/100000)⟩⟩,
   .regular ⟨.polynomial 56,[23],⟨areaIndex (2,4,5),false,(866439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[552, 566, 45, 21, 1, 0],⟨areaIndex (2,5,7),false,(13557/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[546, 20, 18, 46, 595, 4, 578],⟨areaIndex (1,2,7),true,(250023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[545, 13, 576, 0, 10, 9, 8],⟨areaIndex (0,4,7),true,(404881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[546, 14, 577, 1, 18, 16, 589],⟨areaIndex (0,7,8),true,(66029/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[4, 24, 6, 570, 4],⟨areaIndex (4,5,7),false,(459759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[4, 559, 23, 568, 6, 9],⟨areaIndex (0,5,8),true,(252367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[5, 560, 24, 569, 572, 1],⟨areaIndex (4,7,8),false,(22741/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(22741/125000)⟩, ⟨areaIndex (0,5,8),true,(252367/1000000)⟩, ⟨areaIndex (4,5,7),false,(459759/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(66029/500000)⟩, ⟨areaIndex (0,4,7),true,(404881/1000000)⟩, ⟨areaIndex (1,2,7),true,(250023/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(13557/40000)⟩, ⟨areaIndex (2,4,5),false,(866439/1000000)⟩, ⟨areaIndex (0,2,5),true,(44773/100000)⟩,
   ⟨areaIndex (2,5,7),true,(3921/12500)⟩, ⟨areaIndex (1,2,4),true,(146729/250000)⟩, ⟨areaIndex (0,5,7),true,(235993/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 39,[559, 4, 573],⟨areaIndex (0,2,7),false,(378303/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 4, 562],⟨areaIndex (0,5,7),true,(19097/40000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 11, 0, 575, 4],⟨areaIndex (0,2,7),true,(372811/1000000)⟩⟩, .regular ⟨.polynomial 49,[2, 5, 7, 12, 576],⟨areaIndex (0,5,7),false,(126143/250000)⟩⟩,
   .regular ⟨.polynomial 90,[3, 4, 7, 577, 8],⟨areaIndex (2,7,8),false,(139653/1000000)⟩⟩, .regular ⟨.polynomial 91,[2, 566, 8, 14, 0],⟨areaIndex (0,5,7),true,(68111/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(68111/125000)⟩, ⟨areaIndex (2,7,8),false,(139653/1000000)⟩, ⟨areaIndex (0,5,7),false,(126143/250000)⟩,
   ⟨areaIndex (0,2,7),true,(372811/1000000)⟩, ⟨areaIndex (0,5,7),true,(19097/40000)⟩, ⟨areaIndex (0,2,7),false,(378303/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,5,7)) (low := (68111/125000))
    (high := (126143/250000)) hb46
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmppStage1
