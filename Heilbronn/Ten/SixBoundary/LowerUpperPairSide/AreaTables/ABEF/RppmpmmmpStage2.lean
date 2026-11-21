module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((1948/15625),(255793/1000000)), ((71603/500000),(44853/100000)), ((246961/500000),(175321/200000)), ((6784/15625),(869921/1000000)), ((71603/500000),(44853/100000)), ((128869/250000),(903291/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((35627/125000),(653299/1000000)), ((152201/500000),(112561/200000)), ((55219/125000),(884181/1000000)), ((146507/250000),(847493/1000000)), ((71/100),(1)), ((1948/15625),(260689/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(7549263/10000000)⟩, ⟨areaIndex (3,4,9),false,(338123890853/500000000000)⟩, ⟨areaIndex (3,4,5),false,(520989489/1000000000)⟩,
   ⟨areaIndex (2,4,5),false,(6559426113/10000000000)⟩, ⟨areaIndex (2,3,5),false,(44340441143/50000000000)⟩, ⟨areaIndex (2,3,4),false,(202793303359/250000000000)⟩,
   ⟨areaIndex (1,5,9),false,(424299383461/500000000000)⟩, ⟨areaIndex (1,4,9),false,(428397/500000)⟩, ⟨areaIndex (1,4,5),false,(44853/100000)⟩,
   ⟨areaIndex (1,3,5),false,(44925610789/50000000000)⟩, ⟨areaIndex (1,3,4),false,(428397/500000)⟩, ⟨areaIndex (0,8,9),false,(722821/1000000)⟩,
   ⟨areaIndex (0,5,9),false,(778619/1000000)⟩, ⟨areaIndex (0,4,9),false,(13677/15625)⟩, ⟨areaIndex (0,3,5),false,(778619/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(1623056973/1953125000)⟩, ⟨areaIndex (0,2,4),false,(514522521/625000000)⟩, ⟨areaIndex (0,2,3),false,(9926758443/12500000000)⟩,
   ⟨areaIndex (0,1,8),false,(491562511533/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(44853/100000)⟩, ⟨areaIndex (0,1,3),false,(3320298949/6250000000)⟩,
   ⟨areaIndex (0,1,2),false,(187598330407/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(888416027/2000000000)⟩, ⟨areaIndex (2,3,4),true,(193284307/625000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(71603/500000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(479010511/1000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(64131573363/500000000000)⟩, ⟨areaIndex (0,2,4),true,(101052825553/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(542075849/1953125000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(71603/500000)⟩,
   ⟨areaIndex (0,1,3),true,(330068027/1953125000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (7549263/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (338123890853/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (520989489/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (6559426113/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (44340441143/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (202793303359/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (424299383461/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (428397/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (44853/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (44925610789/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (428397/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (722821/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (778619/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (13677/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (778619/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1623056973/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (514522521/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (9926758443/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (491562511533/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (44853/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (3320298949/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (187598330407/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (888416027/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (193284307/625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (71603/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (479010511/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (64131573363/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (101052825553/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (542075849/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (71603/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (330068027/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 7 1 3 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 7 0 3 4 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,4,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,4,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 7 1 3 4 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 7 0 3 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,2,4,7)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .fan (0,2,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 4 3 5 7 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 7 3 4 8 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 7 0 3 4 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 7 1 2 3 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 1 2 3 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,1,3,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,1,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,2,3,7)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (2,3,5,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[(2,7,9),(0,7,9)]), ((1023/1000),[(2,7,9)]), ((1023/1000),[(0,2,9)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 3 8 0 2 4 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 4 9 0 3 7 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,4,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,8,9) 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (1,5,8) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (2,3,5) 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨0,1,2,8,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 7 1 2 3 4

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 7 9 2 3 5 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,1,4,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,7,8,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 7 8 0 1 2 9

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,1,2,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨1,0,2,8,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 5 7 0 4 8 9

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,5,7,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,3,4) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 55, 29],⟨areaIndex (0,4,8),false,(229503/500000)⟩⟩, .regular ⟨.polynomial 1,[11, 43, 30],⟨areaIndex (1,3,8),false,(242397/500000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 47, 50, 49, 9],⟨areaIndex (1,2,3),true,(105613/1000000)⟩⟩, .regular ⟨.polynomial 3,[69, 32, 58, 50, 18],⟨areaIndex (1,3,8),true,(125957/500000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 33, 59, 42, 19],⟨areaIndex (2,3,8),true,(134889/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 33, 62, 41, 10],⟨areaIndex (0,3,9),true,(87513/500000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 34, 0, 35, 21],⟨areaIndex (3,8,9),true,(56629/500000)⟩⟩, .regular ⟨.polynomial 7,[4, 35, 54, 43, 12],⟨areaIndex (1,3,9),true,(115891/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 36, 0, 38, 18],⟨areaIndex (3,5,9),true,(193719/1000000)⟩⟩, .regular ⟨.polynomial 9,[74, 38, 66, 51, 19],⟨areaIndex (0,4,8),true,(241533/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 49, 62, 6, 28],⟨areaIndex (3,7,8),true,(20089/200000)⟩⟩, .regular ⟨.polynomial 11,[1, 50, 63, 53, 29],⟨areaIndex (4,7,8),true,(98481/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(98481/1000000)⟩, ⟨areaIndex (3,7,8),true,(20089/200000)⟩, ⟨areaIndex (0,4,8),true,(241533/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(193719/1000000)⟩, ⟨areaIndex (1,3,9),true,(115891/1000000)⟩, ⟨areaIndex (3,8,9),true,(56629/500000)⟩,
   ⟨areaIndex (0,3,9),true,(87513/500000)⟩, ⟨areaIndex (2,3,8),true,(134889/1000000)⟩, ⟨areaIndex (1,3,8),true,(125957/500000)⟩,
   ⟨areaIndex (1,2,3),true,(105613/1000000)⟩, ⟨areaIndex (1,3,8),false,(242397/500000)⟩, ⟨areaIndex (0,4,8),false,(229503/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 39, 52, 41, 10],⟨areaIndex (4,5,8),true,(107043/1000000)⟩⟩, .regular ⟨.polynomial 13,[60, 65, 42, 76, 55, 69, 11],⟨areaIndex (0,4,7),true,(40899/200000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 53, 43, 77, 69, 57, 13],⟨areaIndex (1,3,7),true,(13499/62500)⟩⟩, .regular ⟨.polynomial 15,[6, 64, 47, 0, 51, 56, 19],⟨areaIndex (1,7,9),true,(98019/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 40, 48, 45, 52, 3, 16],⟨areaIndex (2,4,8),true,(102279/1000000)⟩⟩, .regular ⟨.polynomial 17,[74, 39, 45, 70, 11, 42, 30],⟨areaIndex (3,5,7),true,(121973/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 40, 48, 69, 72, 44, 32],⟨areaIndex (4,7,9),true,(5093/40000)⟩⟩, .regular ⟨.polynomial 19,[34, 9, 48],⟨areaIndex (0,3,8),false,(496473/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 73, 2],⟨areaIndex (0,3,5),true,(307973/1000000)⟩⟩, .regular ⟨.polynomial 21,[77, 73, 10],⟨areaIndex (0,3,8),true,(57289/200000)⟩⟩,
   .regular ⟨.polynomial 22,[65, 61, 10],⟨areaIndex (1,4,8),true,(284481/1000000)⟩⟩, .regular ⟨.polynomial 23,[66, 7, 4],⟨areaIndex (1,4,9),true,(39793/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(39793/125000)⟩, ⟨areaIndex (1,4,8),true,(284481/1000000)⟩, ⟨areaIndex (0,3,8),true,(57289/200000)⟩,
   ⟨areaIndex (0,3,5),true,(307973/1000000)⟩, ⟨areaIndex (0,3,8),false,(496473/1000000)⟩, ⟨areaIndex (4,7,9),true,(5093/40000)⟩,
   ⟨areaIndex (3,5,7),true,(121973/1000000)⟩, ⟨areaIndex (2,4,8),true,(102279/1000000)⟩, ⟨areaIndex (1,7,9),true,(98019/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(13499/62500)⟩, ⟨areaIndex (0,4,7),true,(40899/200000)⟩, ⟨areaIndex (4,5,8),true,(107043/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[19, 7, 53],⟨areaIndex (2,3,4),true,(41271/125000)⟩⟩, .regular ⟨.polynomial 25,[54, 52, 12],⟨areaIndex (3,4,5),true,(293043/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 19, 50],⟨areaIndex (3,4,9),true,(149629/500000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,5),false,(706957/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[63],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[47, 68, 81, 92, 86, 76, 58],⟨areaIndex (3,4,7),true,(320409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[48, 69, 82, 93, 8, 26],⟨areaIndex (3,7,8),true,(101853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[46, 1, 17, 87, 91, 90],⟨areaIndex (0,2,7),true,(56767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[47, 2, 18, 88, 99, 29, 82],⟨areaIndex (1,2,7),true,(116919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[48, 3, 19, 89, 94, 25, 9],⟨areaIndex (1,7,9),true,(123851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[49, 63, 24, 12, 54, 53],⟨areaIndex (0,1,8),false,(221641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[50, 64, 25, 13, 50],⟨areaIndex (0,4,8),false,(451561/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(451561/1000000)⟩, ⟨areaIndex (0,1,8),false,(221641/500000)⟩, ⟨areaIndex (1,7,9),true,(123851/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(116919/1000000)⟩, ⟨areaIndex (0,2,7),true,(56767/500000)⟩, ⟨areaIndex (3,7,8),true,(101853/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(320409/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(706957/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(149629/500000)⟩, ⟨areaIndex (3,4,5),true,(293043/1000000)⟩, ⟨areaIndex (2,3,4),true,(41271/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[51, 65, 26, 14, 102, 83],⟨areaIndex (1,3,8),true,(64533/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[52, 66, 27, 15, 102, 47],⟨areaIndex (1,4,8),false,(112387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,5, false⟩,[53, 67, 28, 16, 102, 47, 46],⟨areaIndex (1,5,8),false,(316221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[54, 68, 29, 17, 99, 14],⟨areaIndex (2,3,8),true,(36217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[55, 69, 30, 18, 98, 12, 43],⟨areaIndex (2,5,8),false,(595901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[56, 70, 31, 19, 35, 14],⟨areaIndex (3,8,9),true,(6137/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[22, 11, 94, 98, 96, 16, 29],⟨areaIndex (4,5,7),true,(66551/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[55, 65, 94, 96, 100, 17, 16],⟨areaIndex (3,4,7),true,(85419/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[56, 66, 95, 97, 22, 71, 2],⟨areaIndex (3,7,8),true,(119657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[57, 67, 96, 98, 35, 32, 69],⟨areaIndex (4,7,8),true,(56209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[56, 2, 89, 31, 110, 25, 100],⟨areaIndex (0,5,7),true,(58167/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[57, 76, 24, 10, 113, 62],⟨areaIndex (0,3,8),false,(446543/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(446543/1000000)⟩, ⟨areaIndex (0,5,7),true,(58167/500000)⟩, ⟨areaIndex (4,7,8),true,(56209/500000)⟩,
   ⟨areaIndex (3,7,8),true,(119657/1000000)⟩, ⟨areaIndex (3,4,7),true,(85419/250000)⟩, ⟨areaIndex (4,5,7),true,(66551/500000)⟩,
   ⟨areaIndex (3,8,9),true,(6137/50000)⟩, ⟨areaIndex (2,5,8),false,(595901/1000000)⟩, ⟨areaIndex (2,3,8),true,(36217/250000)⟩,
   ⟨areaIndex (1,5,8),false,(316221/500000)⟩, ⟨areaIndex (1,4,8),false,(112387/250000)⟩, ⟨areaIndex (1,3,8),true,(64533/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[58, 77, 25, 11, 58],⟨areaIndex (1,3,8),false,(479313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[59, 78, 26, 12, 93, 23],⟨areaIndex (4,5,8),true,(112843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[59, 32, 91, 35, 98, 86, 82],⟨areaIndex (2,7,9),true,(13771/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[13, 5, 90, 94, 70, 15],⟨areaIndex (0,4,7),false,(357387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[13, 75, 91, 93, 49, 89, 12],⟨areaIndex (2,3,7),true,(6447/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[59, 75, 19, 94, 30, 3, 77],⟨areaIndex (4,7,8),true,(1461/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[25, 83, 37, 14, 71, 70],⟨areaIndex (0,2,8),false,(356461/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[14, 78, 86, 88, 122, 119, 117],⟨areaIndex (0,1,7),true,(30507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[58, 6, 83, 85, 28, 59],⟨areaIndex (2,5,8),false,(114331/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[58, 81, 15, 86, 4, 91, 6],⟨areaIndex (2,7,8),true,(27131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[59, 82, 16, 87, 40, 15, 80],⟨areaIndex (5,7,8),true,(104263/1000000)⟩⟩, .regular ⟨.polynomial 29,[111, 5],⟨areaIndex (0,3,4),true,(71673/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(71673/100000)⟩, ⟨areaIndex (5,7,8),true,(104263/1000000)⟩, ⟨areaIndex (2,7,8),true,(27131/250000)⟩,
   ⟨areaIndex (2,5,8),false,(114331/200000)⟩, ⟨areaIndex (0,1,7),true,(30507/250000)⟩, ⟨areaIndex (0,2,8),false,(356461/500000)⟩,
   ⟨areaIndex (4,7,8),true,(1461/12500)⟩, ⟨areaIndex (2,3,7),true,(6447/40000)⟩, ⟨areaIndex (0,4,7),false,(357387/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(13771/100000)⟩, ⟨areaIndex (4,5,8),true,(112843/1000000)⟩, ⟨areaIndex (1,3,8),false,(479313/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 30,[99, 15],⟨areaIndex (1,3,4),true,(719507/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 113, 100],⟨areaIndex (0,1,8),true,(77007/250000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 114, 4],⟨areaIndex (0,2,8),true,(157529/500000)⟩⟩, .regular ⟨.polynomial 33,[119, 16, 45],⟨areaIndex (0,3,5),true,(331307/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[120, 116, 19],⟨areaIndex (0,3,8),true,(305657/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 108, 99],⟨areaIndex (1,2,4),true,(302919/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[109, 105, 12],⟨areaIndex (1,4,8),true,(1893/6250)⟩⟩, .regular ⟨.polynomial 37,[110, 33, 48],⟨areaIndex (1,4,9),true,(21511/62500)⟩⟩,
   .regular ⟨.polynomial 38,[28, 51, 97],⟨areaIndex (2,3,4),true,(340147/1000000)⟩⟩, .regular ⟨.polynomial 39,[103, 102, 26],⟨areaIndex (2,4,5),true,(159551/500000)⟩⟩,
   .regular ⟨.polynomial 40,[103, 19, 92],⟨areaIndex (2,5,9),true,(32371/100000)⟩⟩, .regular ⟨.polynomial 41,[100, 98, 21],⟨areaIndex (3,4,5),true,(298843/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(298843/1000000)⟩, ⟨areaIndex (2,5,9),true,(32371/100000)⟩, ⟨areaIndex (2,4,5),true,(159551/500000)⟩,
   ⟨areaIndex (2,3,4),true,(340147/1000000)⟩, ⟨areaIndex (1,4,9),true,(21511/62500)⟩, ⟨areaIndex (1,4,8),true,(1893/6250)⟩,
   ⟨areaIndex (1,2,4),true,(302919/1000000)⟩, ⟨areaIndex (0,3,8),true,(305657/1000000)⟩, ⟨areaIndex (0,3,5),true,(331307/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(157529/500000)⟩, ⟨areaIndex (0,1,8),true,(77007/250000)⟩, ⟨areaIndex (1,3,4),true,(719507/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[101, 30, 96],⟨areaIndex (3,4,9),true,(15437/50000)⟩⟩, .regular ⟨.polynomial 43,[133, 125, 10, 129, 25],⟨areaIndex (0,2,7),true,(61709/500000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 66, 122, 13, 81],⟨areaIndex (1,2,3),true,(119071/1000000)⟩⟩, .regular ⟨.polynomial 3,[141, 104, 10, 14, 90],⟨areaIndex (1,3,8),true,(141779/500000)⟩⟩,
   .regular ⟨.polynomial 4,[136, 105, 11, 7, 91],⟨areaIndex (2,3,8),true,(39043/250000)⟩⟩, .regular ⟨.polynomial 5,[137, 4, 17, 113, 48],⟨areaIndex (0,3,9),true,(6603/31250)⟩⟩,
   .regular ⟨.polynomial 6,[13, 5, 0, 107, 93],⟨areaIndex (3,8,9),true,(68603/500000)⟩⟩, .regular ⟨.polynomial 7,[4, 6, 18, 115, 50],⟨areaIndex (1,3,9),true,(71897/500000)⟩⟩,
   .regular ⟨.polynomial 44,[117, 7, 116, 8, 51],⟨areaIndex (3,5,9),true,(228761/1000000)⟩⟩, .regular ⟨.polynomial 9,[146, 110, 21, 14, 91],⟨areaIndex (0,4,8),true,(268911/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[126, 111, 15, 10, 92],⟨areaIndex (4,5,8),true,(60593/500000)⟩⟩, .regular ⟨.polynomial 10,[18, 122, 135, 7, 48],⟨areaIndex (3,7,8),true,(3863/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3863/31250)⟩, ⟨areaIndex (4,5,8),true,(60593/500000)⟩, ⟨areaIndex (0,4,8),true,(268911/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(228761/1000000)⟩, ⟨areaIndex (1,3,9),true,(71897/500000)⟩, ⟨areaIndex (3,8,9),true,(68603/500000)⟩,
   ⟨areaIndex (0,3,9),true,(6603/31250)⟩, ⟨areaIndex (2,3,8),true,(39043/250000)⟩, ⟨areaIndex (1,3,8),true,(141779/500000)⟩,
   ⟨areaIndex (1,2,3),true,(119071/1000000)⟩, ⟨areaIndex (0,2,7),true,(61709/500000)⟩, ⟨areaIndex (3,4,9),true,(15437/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[2, 123, 136, 17, 49],⟨areaIndex (4,7,8),true,(119961/1000000)⟩⟩, .regular ⟨.polynomial 13,[24, 137, 114, 29, 18, 141, 33],⟨areaIndex (1,3,8),true,(148901/500000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 138, 115, 30, 19, 142, 37],⟨areaIndex (0,4,7),true,(6939/31250)⟩⟩, .regular ⟨.polynomial 46,[14, 31, 19, 143, 7, 0, 97],⟨areaIndex (0,7,9),true,(29649/250000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 32, 142, 73, 24, 131, 103],⟨areaIndex (1,5,7),true,(26283/250000)⟩⟩, .regular ⟨.polynomial 14,[29, 128, 118, 33, 24, 132, 53],⟨areaIndex (1,3,7),true,(117847/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 57, 19, 0, 126, 1, 62],⟨areaIndex (1,7,9),true,(31917/200000)⟩⟩, .regular ⟨.polynomial 48,[10, 125, 20, 47, 127, 48, 63],⟨areaIndex (4,7,9),true,(204053/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[129, 116, 21, 121, 128, 9, 92],⟨areaIndex (2,4,8),true,(109529/1000000)⟩⟩, .regular ⟨.polynomial 17,[33, 115, 20, 46, 15, 50, 106],⟨areaIndex (3,5,7),true,(149311/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 7, 128],⟨areaIndex (0,2,4),true,(219233/500000)⟩⟩, .regular ⟨.polynomial 50,[21, 147, 37],⟨areaIndex (0,2,8),true,(162471/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(162471/500000)⟩, ⟨areaIndex (0,2,4),true,(219233/500000)⟩, ⟨areaIndex (3,5,7),true,(149311/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(109529/1000000)⟩, ⟨areaIndex (4,7,9),true,(204053/1000000)⟩, ⟨areaIndex (1,7,9),true,(31917/200000)⟩,
   ⟨areaIndex (1,3,7),true,(117847/500000)⟩, ⟨areaIndex (1,5,7),true,(26283/250000)⟩, ⟨areaIndex (0,7,9),true,(29649/250000)⟩,
   ⟨areaIndex (0,4,7),true,(6939/31250)⟩, ⟨areaIndex (1,3,8),true,(148901/500000)⟩, ⟨areaIndex (4,7,8),true,(119961/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[152, 49, 2],⟨areaIndex (0,3,5),true,(71729/200000)⟩⟩, .regular ⟨.polynomial 21,[153, 149, 13],⟨areaIndex (0,3,8),true,(19351/62500)⟩⟩,
   .regular ⟨.polynomial 22,[141, 137, 13],⟨areaIndex (1,4,8),true,(305961/1000000)⟩⟩, .regular ⟨.polynomial 23,[142, 8, 7],⟨areaIndex (1,4,9),true,(228319/500000)⟩⟩,
   .regular ⟨.polynomial 24,[23, 7, 129],⟨areaIndex (2,3,4),true,(358701/1000000)⟩⟩, .regular ⟨.polynomial 25,[130, 128, 18],⟨areaIndex (3,4,5),true,(153593/500000)⟩⟩,
   .regular ⟨.polynomial 26,[131, 23, 126],⟨areaIndex (3,4,9),true,(161603/500000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [41, 55] ⟨areaIndex (0,1,3),true,(43393/250000)⟩,
   .support 52 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 66] ⟨areaIndex (0,1,4),true,(172667/1000000)⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(346407/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (2,4,5),false,(641299/1000000)⟩⟩, .regular ⟨.polynomial 28,[37],⟨areaIndex (2,3,4),false,(340449/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(340449/500000)⟩, ⟨areaIndex (2,4,5),false,(641299/1000000)⟩, ⟨areaIndex (2,3,5),false,(346407/500000)⟩,
   ⟨areaIndex (0,1,4),true,(172667/1000000)⟩, ⟨areaIndex (0,1,3),true,(43393/250000)⟩, ⟨areaIndex (3,4,9),true,(161603/500000)⟩,
   ⟨areaIndex (3,4,5),true,(153593/500000)⟩, ⟨areaIndex (2,3,4),true,(358701/1000000)⟩, ⟨areaIndex (1,4,9),true,(228319/500000)⟩,
   ⟨areaIndex (1,4,8),true,(305961/1000000)⟩, ⟨areaIndex (0,3,8),true,(19351/62500)⟩, ⟨areaIndex (0,3,5),true,(71729/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[73, 147, 160, 52, 175, 53],⟨areaIndex (0,2,7),false,(394271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,9, true⟩,[74, 148, 161, 53, 170, 120],⟨areaIndex (0,7,9),false,(25001/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[75, 149, 162, 54, 50, 49, 139],⟨areaIndex (3,4,7),true,(177649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[76, 150, 163, 55, 13, 25],⟨areaIndex (3,7,8),true,(25487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[77, 151, 164, 56, 30, 13],⟨areaIndex (4,7,8),true,(120607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[128, 2, 26, 169, 180, 38, 47],⟨areaIndex (1,2,7),true,(61729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[129, 143, 32, 16, 134, 133],⟨areaIndex (0,1,8),false,(27561/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[130, 144, 33, 17, 130],⟨areaIndex (0,4,8),false,(42839/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[131, 145, 34, 18, 11, 126],⟨areaIndex (1,4,8),false,(10559/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[132, 146, 35, 19, 177, 16],⟨areaIndex (2,3,8),true,(32941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[133, 147, 36, 20, 23, 10],⟨areaIndex (2,4,8),false,(150969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[134, 148, 37, 21, 41, 16],⟨areaIndex (3,8,9),true,(72033/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(72033/500000)⟩, ⟨areaIndex (2,4,8),false,(150969/500000)⟩, ⟨areaIndex (2,3,8),true,(32941/200000)⟩,
   ⟨areaIndex (1,4,8),false,(10559/25000)⟩, ⟨areaIndex (0,4,8),false,(42839/100000)⟩, ⟨areaIndex (0,1,8),false,(27561/62500)⟩,
   ⟨areaIndex (1,2,7),true,(61729/500000)⟩, ⟨areaIndex (4,7,8),true,(120607/1000000)⟩, ⟨areaIndex (3,7,8),true,(25487/200000)⟩,
   ⟨areaIndex (3,4,7),true,(177649/500000)⟩, ⟨areaIndex (0,7,9),false,(25001/62500)⟩, ⟨areaIndex (0,2,7),false,(394271/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[72, 8, 172, 176, 180, 24],⟨areaIndex (0,2,7),true,(125477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[73, 9, 173, 177, 175, 19, 38],⟨areaIndex (4,5,7),true,(143477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[74, 10, 174, 178, 135, 19, 146],⟨areaIndex (4,7,9),false,(424043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[135, 145, 35, 76, 63, 21, 20],⟨areaIndex (3,4,7),true,(11203/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[134, 0, 167, 34, 188, 27, 178],⟨areaIndex (0,5,7),true,(60917/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[135, 154, 26, 39, 21, 140],⟨areaIndex (0,3,8),false,(425213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[136, 155, 27, 40, 190, 29, 180],⟨areaIndex (0,5,8),true,(187861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[137, 156, 28, 41, 137],⟨areaIndex (1,3,8),false,(457833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[138, 157, 29, 42, 172, 26],⟨areaIndex (4,5,8),true,(3131/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[138, 35, 40, 39, 177, 165, 58],⟨areaIndex (2,7,9),true,(76759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[13, 17, 169, 173, 149, 14],⟨areaIndex (0,4,7),false,(345333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[14, 18, 170, 174, 56, 30, 13],⟨areaIndex (2,3,7),true,(181883/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(181883/1000000)⟩, ⟨areaIndex (0,4,7),false,(345333/1000000)⟩, ⟨areaIndex (2,7,9),true,(76759/500000)⟩,
   ⟨areaIndex (4,5,8),true,(3131/25000)⟩, ⟨areaIndex (1,3,8),false,(457833/1000000)⟩, ⟨areaIndex (0,5,8),true,(187861/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(425213/1000000)⟩, ⟨areaIndex (0,5,7),true,(60917/500000)⟩, ⟨areaIndex (3,4,7),true,(11203/31250)⟩,
   ⟨areaIndex (4,7,9),false,(424043/1000000)⟩, ⟨areaIndex (4,5,7),true,(143477/1000000)⟩, ⟨areaIndex (0,2,7),true,(125477/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,3,8, true⟩,[15, 19, 171, 175, 4, 161],⟨areaIndex (3,7,8),false,(117867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[16, 20, 172, 176, 53, 30, 13],⟨areaIndex (3,7,9),true,(91679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[140, 156, 43, 45, 35, 5, 158],⟨areaIndex (4,7,8),true,(122401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[27, 164, 42, 17, 152, 151],⟨areaIndex (0,2,8),false,(141223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[30, 42, 169, 4, 30],⟨areaIndex (2,3,7),false,(450503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[80, 78, 79, 170, 204, 201, 75],⟨areaIndex (0,1,7),true,(127981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[140, 9, 165, 167, 32, 31],⟨areaIndex (2,5,8),false,(559947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[140, 163, 19, 168, 7, 173, 9],⟨areaIndex (2,7,8),true,(56773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[141, 164, 20, 169, 46, 18, 162],⟨areaIndex (5,7,8),true,(111497/1000000)⟩⟩, .regular ⟨.polynomial 29,[193, 6],⟨areaIndex (0,3,4),true,(722251/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[181, 30],⟨areaIndex (1,3,4),true,(145457/200000)⟩⟩, .regular ⟨.polynomial 31,[5, 195, 182],⟨areaIndex (0,1,8),true,(313981/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(313981/1000000)⟩, ⟨areaIndex (1,3,4),true,(145457/200000)⟩, ⟨areaIndex (0,3,4),true,(722251/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(111497/1000000)⟩, ⟨areaIndex (2,7,8),true,(56773/500000)⟩, ⟨areaIndex (2,5,8),false,(559947/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127981/1000000)⟩, ⟨areaIndex (2,3,7),false,(450503/1000000)⟩, ⟨areaIndex (0,2,8),false,(141223/200000)⟩,
   ⟨areaIndex (4,7,8),true,(122401/1000000)⟩, ⟨areaIndex (3,7,9),true,(91679/500000)⟩, ⟨areaIndex (3,7,8),false,(117867/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 53,[23, 57, 178],⟨areaIndex (0,2,4),true,(17621/40000)⟩⟩, .regular ⟨.polynomial 32,[24, 197, 5],⟨areaIndex (0,2,8),true,(332023/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[202, 21, 52],⟨areaIndex (0,3,5),true,(72829/200000)⟩⟩, .regular ⟨.polynomial 34,[203, 199, 35],⟨areaIndex (0,3,8),true,(62687/200000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 191, 182],⟨areaIndex (1,2,4),true,(154729/500000)⟩⟩, .regular ⟨.polynomial 36,[192, 188, 14],⟨areaIndex (1,4,8),true,(308401/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[32, 57, 179],⟨areaIndex (2,3,4),true,(183617/500000)⟩⟩, .regular ⟨.polynomial 39,[185, 184, 29],⟨areaIndex (2,4,5),true,(329477/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[185, 22, 174],⟨areaIndex (2,5,9),true,(169759/500000)⟩⟩, .regular ⟨.polynomial 41,[182, 180, 24],⟨areaIndex (3,4,5),true,(7781/25000)⟩⟩,
   .regular ⟨.polynomial 42,[183, 34, 178],⟨areaIndex (3,4,9),true,(165033/500000)⟩⟩, .regular ⟨.polynomial 43,[215, 207, 9, 211, 29],⟨areaIndex (0,2,7),true,(3333/25000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3333/25000)⟩, ⟨areaIndex (3,4,9),true,(165033/500000)⟩, ⟨areaIndex (3,4,5),true,(7781/25000)⟩,
   ⟨areaIndex (2,5,9),true,(169759/500000)⟩, ⟨areaIndex (2,4,5),true,(329477/1000000)⟩, ⟨areaIndex (2,3,4),true,(183617/500000)⟩,
   ⟨areaIndex (1,4,8),true,(308401/1000000)⟩, ⟨areaIndex (1,2,4),true,(154729/500000)⟩, ⟨areaIndex (0,3,8),true,(62687/200000)⟩,
   ⟨areaIndex (0,3,5),true,(72829/200000)⟩, ⟨areaIndex (0,2,8),true,(332023/1000000)⟩, ⟨areaIndex (0,2,4),true,(17621/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[7, 76, 204, 13, 163],⟨areaIndex (1,2,3),true,(65439/500000)⟩⟩, .regular ⟨.polynomial 54,[6, 4, 193, 5, 51],⟨areaIndex (2,4,9),true,(3503/15625)⟩⟩,
   .regular ⟨.polynomial 4,[218, 187, 10, 7, 173],⟨areaIndex (2,3,8),true,(42393/250000)⟩⟩, .regular ⟨.polynomial 5,[219, 4, 17, 195, 51],⟨areaIndex (0,3,9),true,(233187/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 5, 17, 196, 52],⟨areaIndex (1,3,9),true,(81389/500000)⟩⟩, .regular ⟨.polynomial 44,[198, 6, 197, 7, 53],⟨areaIndex (3,5,9),true,(3223/12500)⟩⟩,
   .regular ⟨.polynomial 55,[57, 8, 216, 19, 177],⟨areaIndex (1,4,5),true,(73031/500000)⟩⟩, .regular ⟨.polynomial 9,[58, 192, 21, 13, 173],⟨areaIndex (0,4,8),true,(139357/500000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 188, 0, 6, 177],⟨areaIndex (2,4,8),true,(118189/1000000)⟩⟩, .regular ⟨.polynomial 45,[2, 194, 15, 11, 175],⟨areaIndex (4,5,8),true,(31971/250000)⟩⟩,
   .regular ⟨.polynomial 57,[222, 205, 218, 76, 33],⟨areaIndex (0,1,7),true,(129673/1000000)⟩⟩, .regular ⟨.polynomial 58,[223, 32, 219, 43, 36],⟨areaIndex (3,7,8),true,(32377/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(32377/250000)⟩, ⟨areaIndex (0,1,7),true,(129673/1000000)⟩, ⟨areaIndex (4,5,8),true,(31971/250000)⟩,
   ⟨areaIndex (2,4,8),true,(118189/1000000)⟩, ⟨areaIndex (0,4,8),true,(139357/500000)⟩, ⟨areaIndex (1,4,5),true,(73031/500000)⟩,
   ⟨areaIndex (3,5,9),true,(3223/12500)⟩, ⟨areaIndex (1,3,9),true,(81389/500000)⟩, ⟨areaIndex (0,3,9),true,(233187/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(42393/250000)⟩, ⟨areaIndex (2,4,9),true,(3503/15625)⟩, ⟨areaIndex (1,2,3),true,(65439/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 11,[4, 207, 220, 18, 53],⟨areaIndex (4,7,8),true,(6191/50000)⟩⟩, .regular ⟨.polynomial 59,[191, 27, 35, 223, 7, 82, 182],⟨areaIndex (3,5,7),true,(20203/125000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 222, 199, 3, 20, 226, 39],⟨areaIndex (1,3,8),true,(313837/1000000)⟩⟩, .regular ⟨.polynomial 13,[28, 223, 200, 4, 21, 227, 43],⟨areaIndex (0,4,7),true,(2959/12500)⟩⟩,
   .regular ⟨.polynomial 46,[17, 5, 72, 228, 11, 0, 182],⟨areaIndex (0,7,9),true,(144493/1000000)⟩⟩, .regular ⟨.polynomial 60,[202, 0, 197, 229, 18, 225, 42],⟨areaIndex (3,8,9),true,(76423/500000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 7, 228, 84, 27, 217, 189],⟨areaIndex (1,5,7),true,(7231/62500)⟩⟩, .regular ⟨.polynomial 14,[33, 214, 204, 8, 27, 218, 59],⟨areaIndex (1,3,7),true,(25299/100000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 62, 23, 0, 212, 1, 70],⟨areaIndex (1,7,9),true,(11591/62500)⟩⟩, .regular ⟨.polynomial 61,[35, 47, 22, 21, 17, 211, 190],⟨areaIndex (2,3,7),true,(201717/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[214, 221, 17, 212, 226, 54, 55],⟨areaIndex (1,2,3),true,(421/3125)⟩⟩, .regular ⟨.polynomial 48,[17, 213, 26, 55, 215, 57, 73],⟨areaIndex (4,7,9),true,(114777/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(114777/500000)⟩, ⟨areaIndex (1,2,3),true,(421/3125)⟩, ⟨areaIndex (2,3,7),true,(201717/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(11591/62500)⟩, ⟨areaIndex (1,3,7),true,(25299/100000)⟩, ⟨areaIndex (1,5,7),true,(7231/62500)⟩,
   ⟨areaIndex (3,8,9),true,(76423/500000)⟩, ⟨areaIndex (0,7,9),true,(144493/1000000)⟩, ⟨areaIndex (0,4,7),true,(2959/12500)⟩,
   ⟨areaIndex (1,3,8),true,(313837/1000000)⟩, ⟨areaIndex (3,5,7),true,(20203/125000)⟩, ⟨areaIndex (4,7,8),true,(6191/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 63,[1, 204, 216, 30, 228, 209, 61],⟨areaIndex (1,3,9),true,(16513/100000)⟩⟩, .regular ⟨.polynomial 16,[218, 205, 28, 210, 217, 15, 62],⟨areaIndex (3,5,9),true,(56157/200000)⟩⟩,
   .regular ⟨.polynomial 64,[38, 56, 11],⟨areaIndex (0,1,3),true,(40521/200000)⟩⟩, .regular ⟨.polynomial 65,[16, 235, 222],⟨areaIndex (0,1,8),true,(315673/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[75, 240, 47],⟨areaIndex (0,2,3),false,(375887/500000)⟩⟩, .regular ⟨.polynomial 49,[29, 13, 219],⟨areaIndex (0,2,4),true,(1447/3125)⟩⟩,
   .regular ⟨.polynomial 50,[30, 238, 46],⟨areaIndex (0,2,8),true,(169933/500000)⟩⟩, .regular ⟨.polynomial 20,[243, 62, 17],⟨areaIndex (0,3,5),true,(188229/500000)⟩⟩,
   .regular ⟨.polynomial 21,[244, 240, 20],⟨areaIndex (0,3,8),true,(78877/250000)⟩⟩, .regular ⟨.polynomial 22,[232, 228, 20],⟨areaIndex (1,4,8),true,(15491/50000)⟩⟩,
   .regular ⟨.polynomial 23,[233, 13, 10],⟨areaIndex (1,4,9),true,(50801/100000)⟩⟩, .regular ⟨.polynomial 24,[32, 26, 220],⟨areaIndex (2,3,4),true,(380761/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(380761/1000000)⟩, ⟨areaIndex (1,4,9),true,(50801/100000)⟩, ⟨areaIndex (1,4,8),true,(15491/50000)⟩,
   ⟨areaIndex (0,3,8),true,(78877/250000)⟩, ⟨areaIndex (0,3,5),true,(188229/500000)⟩, ⟨areaIndex (0,2,8),true,(169933/500000)⟩,
   ⟨areaIndex (0,2,4),true,(1447/3125)⟩, ⟨areaIndex (0,2,3),false,(375887/500000)⟩, ⟨areaIndex (0,1,8),true,(315673/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(40521/200000)⟩, ⟨areaIndex (3,5,9),true,(56157/200000)⟩, ⟨areaIndex (1,3,9),true,(16513/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 67,[14, 225, 22],⟨areaIndex (2,3,5),true,(456341/1000000)⟩⟩, .regular ⟨.polynomial 25,[222, 220, 27],⟨areaIndex (3,4,5),true,(78471/250000)⟩⟩,
   .regular ⟨.polynomial 26,[223, 20, 218],⟨areaIndex (3,4,9),true,(169423/500000)⟩⟩, .support 68 ⟨areaIndex (2,7,9), areaIndex (0,7,9), areaIndex (0,2,9), (1023/1000)⟩ [65, 85] ⟨areaIndex (0,2,9),true,(93489/1000000)⟩,
   .support 52 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [12, 79] ⟨areaIndex (0,1,4),true,(92671/500000)⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(171529/250000)⟩⟩,
   .regular ⟨.polynomial 28,[46],⟨areaIndex (2,3,4),false,(670523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[84, 238, 251, 32, 266, 63],⟨areaIndex (0,2,7),false,(388669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[85, 239, 252, 33, 58, 57, 229],⟨areaIndex (3,4,7),true,(179737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[86, 240, 253, 34, 12, 30],⟨areaIndex (3,7,8),true,(66363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[87, 241, 254, 35, 38, 12],⟨areaIndex (4,7,8),true,(124119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[218, 2, 31, 259, 270, 24, 54],⟨areaIndex (1,2,7),true,(32277/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(32277/250000)⟩, ⟨areaIndex (4,7,8),true,(124119/1000000)⟩, ⟨areaIndex (3,7,8),true,(66363/500000)⟩,
   ⟨areaIndex (3,4,7),true,(179737/500000)⟩, ⟨areaIndex (0,2,7),false,(388669/1000000)⟩, ⟨areaIndex (2,3,4),false,(670523/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(171529/250000)⟩, ⟨areaIndex (0,1,4),true,(92671/500000)⟩, ⟨areaIndex (0,2,9),true,(93489/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(169423/500000)⟩, ⟨areaIndex (3,4,5),true,(78471/250000)⟩, ⟨areaIndex (2,3,5),true,(456341/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[219, 233, 40, 15, 224, 223],⟨areaIndex (0,1,8),false,(440389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[220, 234, 41, 16, 220],⟨areaIndex (0,4,8),false,(211249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[221, 235, 42, 17, 9, 216],⟨areaIndex (1,4,8),false,(414867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[222, 236, 43, 18, 267, 15],⟨areaIndex (2,3,8),true,(21953/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[223, 237, 44, 19, 22, 9],⟨areaIndex (2,4,8),false,(144543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[224, 238, 45, 20, 49, 14],⟨areaIndex (3,8,9),true,(77373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[84, 8, 262, 266, 270, 23],⟨areaIndex (0,2,7),true,(27007/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, true⟩,[85, 9, 263, 267, 23, 84],⟨areaIndex (0,5,7),true,(3857/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[86, 10, 264, 268, 266, 18, 46],⟨areaIndex (4,5,7),true,(7447/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,8, false⟩,[87, 11, 265, 269, 7, 242],⟨areaIndex (4,7,8),false,(108673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[88, 12, 266, 270, 227, 19, 238],⟨areaIndex (4,7,9),false,(79597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[227, 237, 42, 3, 73, 21, 20],⟨areaIndex (3,4,7),true,(366617/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(366617/1000000)⟩, ⟨areaIndex (4,7,9),false,(79597/200000)⟩, ⟨areaIndex (4,7,8),false,(108673/500000)⟩,
   ⟨areaIndex (4,5,7),true,(7447/50000)⟩, ⟨areaIndex (0,5,7),true,(3857/31250)⟩, ⟨areaIndex (0,2,7),true,(27007/200000)⟩,
   ⟨areaIndex (3,8,9),true,(77373/500000)⟩, ⟨areaIndex (2,4,8),false,(144543/500000)⟩, ⟨areaIndex (2,3,8),true,(21953/125000)⟩,
   ⟨areaIndex (1,4,8),false,(414867/1000000)⟩, ⟨areaIndex (0,4,8),false,(211249/500000)⟩, ⟨areaIndex (0,1,8),false,(440389/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[226, 0, 259, 40, 280, 28, 270],⟨areaIndex (0,5,7),true,(123767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[227, 246, 27, 46, 34, 232],⟨areaIndex (0,3,8),false,(418319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[228, 247, 28, 47, 282, 30, 272],⟨areaIndex (0,5,8),true,(195499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[229, 248, 29, 48, 229],⟨areaIndex (1,3,8),false,(226987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[230, 249, 30, 49, 57, 26],⟨areaIndex (4,5,8),true,(25871/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[230, 51, 46, 45, 269, 257, 68],⟨areaIndex (2,7,9),true,(16241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[15, 19, 261, 265, 241, 16],⟨areaIndex (0,4,7),false,(342149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[16, 20, 262, 266, 42, 28, 13],⟨areaIndex (3,7,9),true,(99561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[230, 246, 47, 49, 34, 3, 248],⟨areaIndex (4,7,8),true,(62353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[26, 254, 60, 17, 40, 241],⟨areaIndex (0,2,8),false,(696459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[28, 56, 259, 48, 28],⟨areaIndex (2,3,7),false,(107873/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[88, 86, 87, 260, 294, 291, 43],⟨areaIndex (0,1,7),true,(129983/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(129983/1000000)⟩, ⟨areaIndex (2,3,7),false,(107873/250000)⟩, ⟨areaIndex (0,2,8),false,(696459/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(62353/500000)⟩, ⟨areaIndex (3,7,9),true,(99561/500000)⟩, ⟨areaIndex (0,4,7),false,(342149/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(16241/100000)⟩, ⟨areaIndex (4,5,8),true,(25871/200000)⟩, ⟨areaIndex (1,3,8),false,(226987/500000)⟩,
   ⟨areaIndex (0,5,8),true,(195499/1000000)⟩, ⟨areaIndex (0,3,8),false,(418319/1000000)⟩, ⟨areaIndex (0,5,7),true,(123767/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[229, 252, 18, 257, 50, 262, 6],⟨areaIndex (2,7,8),true,(14687/125000)⟩⟩, .regular ⟨.polynomial 29,[281, 4],⟨areaIndex (0,3,4),true,(181139/250000)⟩⟩,
   .regular ⟨.polynomial 30,[269, 28],⟨areaIndex (1,3,4),true,(22893/31250)⟩⟩, .regular ⟨.polynomial 31,[3, 283, 270],⟨areaIndex (0,1,8),true,(315983/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 60, 266],⟨areaIndex (0,2,4),true,(92951/200000)⟩⟩, .regular ⟨.polynomial 32,[22, 285, 4],⟨areaIndex (0,2,8),true,(345531/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[290, 17, 64],⟨areaIndex (0,3,5),true,(378391/1000000)⟩⟩, .regular ⟨.polynomial 34,[291, 287, 33],⟨areaIndex (0,3,8),true,(159363/500000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 279, 270],⟨areaIndex (1,2,4),true,(78777/250000)⟩⟩, .regular ⟨.polynomial 36,[280, 276, 12],⟨areaIndex (1,4,8),true,(155353/500000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 73, 267],⟨areaIndex (2,3,4),true,(386813/1000000)⟩⟩, .regular ⟨.polynomial 39,[273, 272, 26],⟨areaIndex (2,4,5),true,(16747/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(16747/50000)⟩, ⟨areaIndex (2,3,4),true,(386813/1000000)⟩, ⟨areaIndex (1,4,8),true,(155353/500000)⟩,
   ⟨areaIndex (1,2,4),true,(78777/250000)⟩, ⟨areaIndex (0,3,8),true,(159363/500000)⟩, ⟨areaIndex (0,3,5),true,(378391/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(345531/1000000)⟩, ⟨areaIndex (0,2,4),true,(92951/200000)⟩, ⟨areaIndex (0,1,8),true,(315983/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(22893/31250)⟩, ⟨areaIndex (0,3,4),true,(181139/250000)⟩, ⟨areaIndex (2,7,8),true,(14687/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 40,[273, 18, 262],⟨areaIndex (2,5,9),true,(34841/100000)⟩⟩, .regular ⟨.polynomial 41,[270, 268, 20],⟨areaIndex (3,4,5),true,(63071/200000)⟩⟩,
   .regular ⟨.polynomial 42,[271, 32, 266],⟨areaIndex (3,4,9),true,(170373/500000)⟩⟩, .regular ⟨.polynomial 43,[303, 295, 9, 299, 25],⟨areaIndex (0,2,7),true,(3463/25000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 296, 300, 25, 26],⟨areaIndex (0,5,7),true,(63793/500000)⟩⟩, .regular ⟨.polynomial 2,[8, 64, 293, 14, 252],⟨areaIndex (1,2,3),true,(140247/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 5, 282, 6, 48],⟨areaIndex (2,4,9),true,(241823/1000000)⟩⟩, .regular ⟨.polynomial 5,[307, 4, 17, 283, 48],⟨areaIndex (0,3,9),true,(48307/200000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 5, 17, 284, 49],⟨areaIndex (1,3,9),true,(172877/1000000)⟩⟩, .regular ⟨.polynomial 55,[52, 7, 303, 18, 264],⟨areaIndex (1,4,5),true,(152319/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 279, 20, 12, 260],⟨areaIndex (0,4,8),true,(282869/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 275, 0, 4, 264],⟨areaIndex (2,4,8),true,(5101/40000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5101/40000)⟩, ⟨areaIndex (0,4,8),true,(282869/1000000)⟩, ⟨areaIndex (1,4,5),true,(152319/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(172877/1000000)⟩, ⟨areaIndex (0,3,9),true,(48307/200000)⟩, ⟨areaIndex (2,4,9),true,(241823/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(140247/1000000)⟩, ⟨areaIndex (0,5,7),true,(63793/500000)⟩, ⟨areaIndex (0,2,7),true,(3463/25000)⟩,
   ⟨areaIndex (3,4,9),true,(170373/500000)⟩, ⟨areaIndex (3,4,5),true,(63071/200000)⟩, ⟨areaIndex (2,5,9),true,(34841/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[2, 281, 14, 10, 262],⟨areaIndex (4,5,8),true,(130893/1000000)⟩⟩, .regular ⟨.polynomial 70,[81, 292, 305, 296, 39],⟨areaIndex (0,1,7),true,(141083/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[22, 283, 18, 16, 34],⟨areaIndex (0,4,8),true,(282871/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 294, 307, 17, 50],⟨areaIndex (4,7,8),true,(125349/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[278, 26, 32, 310, 74, 84, 269],⟨areaIndex (3,5,7),true,(174071/1000000)⟩⟩, .regular ⟨.polynomial 13,[26, 309, 286, 3, 19, 313, 34],⟨areaIndex (1,3,8),true,(321923/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 310, 287, 4, 20, 314, 38],⟨areaIndex (0,4,7),true,(121313/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 5, 68, 315, 10, 0, 269],⟨areaIndex (0,7,9),true,(32041/200000)⟩⟩,
   .regular ⟨.polynomial 60,[289, 0, 284, 316, 17, 312, 37],⟨areaIndex (3,8,9),true,(80721/500000)⟩⟩, .regular ⟨.polynomial 47,[19, 7, 315, 85, 26, 304, 276],⟨areaIndex (1,5,7),true,(62099/500000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 301, 291, 8, 26, 305, 56],⟨areaIndex (1,3,7),true,(260701/1000000)⟩⟩, .regular ⟨.polynomial 15,[81, 59, 22, 0, 299, 1, 65],⟨areaIndex (1,7,9),true,(101027/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(101027/500000)⟩, ⟨areaIndex (1,3,7),true,(260701/1000000)⟩, ⟨areaIndex (1,5,7),true,(62099/500000)⟩,
   ⟨areaIndex (3,8,9),true,(80721/500000)⟩, ⟨areaIndex (0,7,9),true,(32041/200000)⟩, ⟨areaIndex (0,4,7),true,(121313/500000)⟩,
   ⟨areaIndex (1,3,8),true,(321923/1000000)⟩, ⟨areaIndex (3,5,7),true,(174071/1000000)⟩, ⟨areaIndex (4,7,8),true,(125349/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(282871/1000000)⟩, ⟨areaIndex (0,1,7),true,(141083/1000000)⟩, ⟨areaIndex (4,5,8),true,(130893/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 61,[34, 42, 21, 20, 16, 298, 277],⟨areaIndex (2,3,7),true,(10701/50000)⟩⟩, .regular ⟨.polynomial 72,[32, 4, 18, 29, 69, 294, 278],⟨areaIndex (2,3,8),true,(183703/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[302, 309, 17, 300, 314, 50, 51],⟨areaIndex (1,2,3),true,(147799/1000000)⟩⟩, .regular ⟨.polynomial 48,[85, 301, 26, 51, 303, 54, 69],⟨areaIndex (4,7,9),true,(48883/200000)⟩⟩,
   .regular ⟨.polynomial 63,[1, 292, 304, 30, 316, 297, 59],⟨areaIndex (1,3,9),true,(177421/1000000)⟩⟩, .regular ⟨.polynomial 16,[76, 293, 28, 298, 305, 16, 60],⟨areaIndex (3,5,9),true,(301/1000)⟩⟩,
   .regular ⟨.polynomial 73,[326, 294, 322, 27, 34, 2, 283],⟨areaIndex (3,7,8),true,(3377/25000)⟩⟩, .regular ⟨.polynomial 64,[39, 53, 13],⟨areaIndex (0,1,3),true,(219587/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 324, 311],⟨areaIndex (0,1,8),true,(327083/1000000)⟩⟩, .regular ⟨.polynomial 66,[73, 329, 46],⟨areaIndex (0,2,3),false,(727161/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[30, 15, 308],⟨areaIndex (0,2,4),true,(237073/500000)⟩⟩, .regular ⟨.polynomial 50,[31, 327, 46],⟨areaIndex (0,2,8),true,(43627/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(43627/125000)⟩, ⟨areaIndex (0,2,4),true,(237073/500000)⟩, ⟨areaIndex (0,2,3),false,(727161/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(327083/1000000)⟩, ⟨areaIndex (0,1,3),true,(219587/1000000)⟩, ⟨areaIndex (3,7,8),true,(3377/25000)⟩,
   ⟨areaIndex (3,5,9),true,(301/1000)⟩, ⟨areaIndex (1,3,9),true,(177421/1000000)⟩, ⟨areaIndex (4,7,9),true,(48883/200000)⟩,
   ⟨areaIndex (1,2,3),true,(147799/1000000)⟩, ⟨areaIndex (2,3,8),true,(183703/1000000)⟩, ⟨areaIndex (2,3,7),true,(10701/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 20,[332, 31, 19],⟨areaIndex (0,3,5),true,(394657/1000000)⟩⟩, .regular ⟨.polynomial 21,[333, 329, 6],⟨areaIndex (0,3,8),true,(8027/25000)⟩⟩,
   .regular ⟨.polynomial 74,[19, 291, 10],⟨areaIndex (0,7,9),false,(388287/1000000)⟩⟩, .regular ⟨.polynomial 74,[20, 19, 11],⟨areaIndex (0,4,9),true,(323623/500000)⟩⟩,
   .regular ⟨.polynomial 22,[323, 319, 24],⟨areaIndex (1,4,8),true,(311349/1000000)⟩⟩, .regular ⟨.polynomial 23,[324, 17, 13],⟨areaIndex (1,4,9),true,(539469/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 30, 311],⟨areaIndex (2,3,4),true,(101057/250000)⟩⟩, .regular ⟨.polynomial 67,[18, 316, 26],⟨areaIndex (2,3,5),true,(481091/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[313, 311, 31],⟨areaIndex (3,4,5),true,(316893/1000000)⟩⟩, .regular ⟨.polynomial 26,[314, 24, 309],⟨areaIndex (3,4,9),true,(173721/500000)⟩⟩,
   .support 68 ⟨areaIndex (2,7,9), areaIndex (0,7,9), areaIndex (0,2,9), (1023/1000)⟩ [64, 7] ⟨areaIndex (0,2,9),true,(50383/500000)⟩, .support 52 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [14, 80] ⟨areaIndex (0,1,4),true,(194437/1000000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(194437/1000000)⟩, ⟨areaIndex (0,2,9),true,(50383/500000)⟩, ⟨areaIndex (3,4,9),true,(173721/500000)⟩,
   ⟨areaIndex (3,4,5),true,(316893/1000000)⟩, ⟨areaIndex (2,3,5),true,(481091/1000000)⟩, ⟨areaIndex (2,3,4),true,(101057/250000)⟩,
   ⟨areaIndex (1,4,9),true,(539469/1000000)⟩, ⟨areaIndex (1,4,8),true,(311349/1000000)⟩, ⟨areaIndex (0,4,9),true,(323623/500000)⟩,
   ⟨areaIndex (0,7,9),false,(388287/1000000)⟩, ⟨areaIndex (0,3,8),true,(8027/25000)⟩, ⟨areaIndex (0,3,5),true,(394657/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(683107/1000000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (3,4,5),false,(518909/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[50],⟨areaIndex (2,3,4),false,(33253/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,2, true⟩,[86, 330, 343, 37, 358, 65],⟨areaIndex (0,2,7),false,(95667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,8, false⟩,[87, 331, 344, 38, 14, 34],⟨areaIndex (3,7,8),true,(135787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[88, 332, 345, 39, 38, 12],⟨areaIndex (4,7,8),true,(25097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[309, 78, 35, 350, 361, 27, 57],⟨areaIndex (1,2,7),true,(4183/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[310, 324, 40, 17, 315, 314],⟨areaIndex (0,1,8),false,(87967/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[311, 325, 41, 18, 311],⟨areaIndex (0,4,8),false,(208463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[312, 326, 42, 19, 9, 307],⟨areaIndex (1,4,8),false,(51013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[313, 327, 43, 20, 358, 15],⟨areaIndex (2,3,8),true,(46811/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[314, 328, 44, 21, 24, 8],⟨areaIndex (2,4,8),false,(140303/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(140303/500000)⟩, ⟨areaIndex (2,3,8),true,(46811/250000)⟩, ⟨areaIndex (1,4,8),false,(51013/125000)⟩,
   ⟨areaIndex (0,4,8),false,(208463/500000)⟩, ⟨areaIndex (0,1,8),false,(87967/200000)⟩, ⟨areaIndex (1,2,7),true,(4183/31250)⟩,
   ⟨areaIndex (4,7,8),true,(25097/200000)⟩, ⟨areaIndex (3,7,8),true,(135787/1000000)⟩, ⟨areaIndex (0,2,7),false,(95667/250000)⟩,
   ⟨areaIndex (2,3,4),false,(33253/50000)⟩, ⟨areaIndex (3,4,5),false,(518909/1000000)⟩, ⟨areaIndex (2,3,5),false,(683107/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[82, 7, 352, 356, 360, 24],⟨areaIndex (0,2,7),true,(27859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, true⟩,[83, 8, 353, 357, 24, 82],⟨areaIndex (0,5,7),true,(65601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[84, 9, 354, 358, 356, 17, 49],⟨areaIndex (4,5,7),true,(151199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,8, false⟩,[85, 10, 355, 359, 6, 332],⟨areaIndex (4,7,8),false,(21087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[86, 11, 356, 360, 317, 18, 328],⟨areaIndex (4,7,9),false,(388207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[317, 327, 45, 3, 75, 20, 19],⟨areaIndex (3,4,7),true,(92683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[316, 335, 25, 48, 373, 32, 322],⟨areaIndex (0,2,8),false,(86109/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[317, 336, 26, 49, 35, 322],⟨areaIndex (0,3,8),false,(25937/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[318, 337, 27, 50, 372, 31, 362],⟨areaIndex (0,5,8),true,(101309/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[319, 338, 28, 51, 319],⟨areaIndex (1,3,8),false,(90489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[320, 339, 29, 52, 60, 25],⟨areaIndex (4,5,8),true,(16461/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[320, 54, 49, 48, 359, 347, 70],⟨areaIndex (2,7,9),true,(83553/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(83553/500000)⟩, ⟨areaIndex (4,5,8),true,(16461/125000)⟩, ⟨areaIndex (1,3,8),false,(90489/200000)⟩,
   ⟨areaIndex (0,5,8),true,(101309/500000)⟩, ⟨areaIndex (0,3,8),false,(25937/62500)⟩, ⟨areaIndex (0,2,8),false,(86109/125000)⟩,
   ⟨areaIndex (3,4,7),true,(92683/250000)⟩, ⟨areaIndex (4,7,9),false,(388207/1000000)⟩, ⟨areaIndex (4,7,8),false,(21087/100000)⟩,
   ⟨areaIndex (4,5,7),true,(151199/1000000)⟩, ⟨areaIndex (0,5,7),true,(65601/500000)⟩, ⟨areaIndex (0,2,7),true,(27859/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[14, 18, 351, 355, 331, 15],⟨areaIndex (0,4,7),false,(84779/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[15, 19, 352, 356, 46, 30, 14],⟨areaIndex (2,3,7),true,(215223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[16, 20, 353, 357, 45, 28, 53],⟨areaIndex (3,7,9),true,(208741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[321, 337, 51, 53, 34, 4, 339],⟨areaIndex (4,7,8),true,(126141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[27, 59, 349, 2, 27],⟨areaIndex (2,3,7),false,(104009/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[27, 6, 344, 346, 2, 49, 339],⟨areaIndex (7,8,9),true,(149509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[319, 342, 57, 347, 34, 78, 77],⟨areaIndex (2,5,8),true,(356891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[320, 343, 58, 348, 62, 16, 341],⟨areaIndex (5,7,8),true,(118043/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[372, 4],⟨areaIndex (0,3,4),true,(725991/1000000)⟩⟩, .regular ⟨.polynomial 30,[360, 28],⟨areaIndex (1,3,4),true,(735637/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 63, 356],⟨areaIndex (0,2,4),true,(474921/1000000)⟩⟩, .regular ⟨.polynomial 33,[379, 21, 66],⟨areaIndex (0,3,5),true,(398273/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(398273/1000000)⟩, ⟨areaIndex (0,2,4),true,(474921/1000000)⟩, ⟨areaIndex (1,3,4),true,(735637/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(725991/1000000)⟩, ⟨areaIndex (5,7,8),true,(118043/1000000)⟩, ⟨areaIndex (2,5,8),true,(356891/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(149509/1000000)⟩, ⟨areaIndex (2,3,7),false,(104009/250000)⟩, ⟨areaIndex (4,7,8),true,(126141/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(208741/1000000)⟩, ⟨areaIndex (2,3,7),true,(215223/1000000)⟩, ⟨areaIndex (0,4,7),false,(84779/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 34,[380, 376, 31],⟨areaIndex (0,3,8),true,(321787/1000000)⟩⟩, .regular ⟨.polynomial 75,[377, 65, 7],⟨areaIndex (0,8,9),true,(201357/500000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 369, 360],⟨areaIndex (1,2,4),true,(19991/62500)⟩⟩, .regular ⟨.polynomial 36,[370, 366, 11],⟨areaIndex (1,4,8),true,(312141/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[66, 367, 8],⟨areaIndex (1,5,8),true,(335241/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 77, 358],⟨areaIndex (2,3,4),true,(407769/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[16, 363, 73],⟨areaIndex (2,3,5),true,(241147/500000)⟩⟩, .regular ⟨.polynomial 39,[365, 364, 28],⟨areaIndex (2,4,5),true,(337199/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[365, 20, 354],⟨areaIndex (2,5,9),true,(176553/500000)⟩⟩, .regular ⟨.polynomial 41,[362, 360, 22],⟨areaIndex (3,4,5),true,(39711/125000)⟩⟩,
   .regular ⟨.polynomial 78,[401, 8, 61, 47, 27],⟨areaIndex (0,1,9),true,(25553/250000)⟩⟩, .regular ⟨.polynomial 69,[11, 387, 391, 26, 27],⟨areaIndex (0,5,7),true,(6733/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(6733/50000)⟩, ⟨areaIndex (0,1,9),true,(25553/250000)⟩, ⟨areaIndex (3,4,5),true,(39711/125000)⟩,
   ⟨areaIndex (2,5,9),true,(176553/500000)⟩, ⟨areaIndex (2,4,5),true,(337199/1000000)⟩, ⟨areaIndex (2,3,5),true,(241147/500000)⟩,
   ⟨areaIndex (2,3,4),true,(407769/1000000)⟩, ⟨areaIndex (1,5,8),true,(335241/1000000)⟩, ⟨areaIndex (1,4,8),true,(312141/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(19991/62500)⟩, ⟨areaIndex (0,8,9),true,(201357/500000)⟩, ⟨areaIndex (0,3,8),true,(321787/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 54,[6, 3, 372, 4, 47],⟨areaIndex (2,4,9),true,(256687/1000000)⟩⟩, .regular ⟨.polynomial 5,[397, 51, 16, 373, 46],⟨areaIndex (0,3,9),true,(123257/500000)⟩⟩,
   .regular ⟨.polynomial 7,[71, 52, 16, 374, 47],⟨areaIndex (1,3,9),true,(90041/500000)⟩⟩, .regular ⟨.polynomial 55,[51, 5, 393, 17, 354],⟨areaIndex (1,4,5),true,(156659/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[52, 369, 19, 12, 350],⟨areaIndex (0,4,8),true,(35699/125000)⟩⟩, .regular ⟨.polynomial 56,[18, 365, 0, 4, 354],⟨areaIndex (2,4,8),true,(134207/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[83, 381, 394, 385, 38],⟨areaIndex (0,1,7),true,(148021/1000000)⟩⟩, .regular ⟨.polynomial 71,[70, 372, 18, 15, 33],⟨areaIndex (0,4,8),true,(18077/62500)⟩⟩,
   .regular ⟨.polynomial 11,[0, 383, 396, 16, 48],⟨areaIndex (4,7,8),true,(31789/250000)⟩⟩, .regular ⟨.polynomial 12,[17, 372, 16, 374, 35],⟨areaIndex (4,5,8),true,(133069/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 9, 66, 394, 353],⟨areaIndex (0,2,9),true,(25219/250000)⟩⟩, .regular ⟨.polynomial 59,[369, 26, 32, 401, 77, 88, 360],⟨areaIndex (3,5,7),true,(182743/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(182743/1000000)⟩, ⟨areaIndex (0,2,9),true,(25219/250000)⟩, ⟨areaIndex (4,5,8),true,(133069/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(31789/250000)⟩, ⟨areaIndex (0,4,8),true,(18077/62500)⟩, ⟨areaIndex (0,1,7),true,(148021/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(134207/1000000)⟩, ⟨areaIndex (0,4,8),true,(35699/125000)⟩, ⟨areaIndex (1,4,5),true,(156659/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(90041/500000)⟩, ⟨areaIndex (0,3,9),true,(123257/500000)⟩, ⟨areaIndex (2,4,9),true,(256687/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 80,[81, 89, 18, 5, 21, 404, 358],⟨areaIndex (0,2,7),true,(73509/500000)⟩⟩, .regular ⟨.polynomial 13,[27, 401, 378, 6, 21, 405, 36],⟨areaIndex (1,3,8),true,(163969/500000)⟩⟩,
   .regular ⟨.polynomial 13,[28, 402, 379, 7, 22, 406, 40],⟨areaIndex (0,4,7),true,(61449/250000)⟩⟩, .regular ⟨.polynomial 46,[65, 8, 69, 407, 12, 0, 361],⟨areaIndex (0,7,9),true,(85121/500000)⟩⟩,
   .regular ⟨.polynomial 60,[381, 0, 376, 408, 66, 404, 39],⟨areaIndex (3,8,9),true,(6699/40000)⟩⟩, .regular ⟨.polynomial 47,[19, 10, 407, 90, 29, 396, 368],⟨areaIndex (1,5,7),true,(26067/200000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 393, 383, 11, 29, 397, 57],⟨areaIndex (1,3,7),true,(16671/62500)⟩⟩, .regular ⟨.polynomial 15,[85, 60, 22, 0, 391, 1, 66],⟨areaIndex (1,7,9),true,(53651/250000)⟩⟩,
   .regular ⟨.polynomial 61,[35, 44, 70, 7, 18, 390, 369],⟨areaIndex (2,3,7),true,(223143/1000000)⟩⟩, .regular ⟨.polynomial 72,[34, 4, 20, 32, 10, 386, 370],⟨areaIndex (2,3,8),true,(97973/500000)⟩⟩,
   .regular ⟨.polynomial 62,[394, 401, 19, 392, 406, 52, 53],⟨areaIndex (1,2,3),true,(154233/1000000)⟩⟩, .regular ⟨.polynomial 48,[89, 393, 26, 53, 395, 56, 70],⟨areaIndex (4,7,9),true,(253199/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(253199/1000000)⟩, ⟨areaIndex (1,2,3),true,(154233/1000000)⟩, ⟨areaIndex (2,3,8),true,(97973/500000)⟩,
   ⟨areaIndex (2,3,7),true,(223143/1000000)⟩, ⟨areaIndex (1,7,9),true,(53651/250000)⟩, ⟨areaIndex (1,3,7),true,(16671/62500)⟩,
   ⟨areaIndex (1,5,7),true,(26067/200000)⟩, ⟨areaIndex (3,8,9),true,(6699/40000)⟩, ⟨areaIndex (0,7,9),true,(85121/500000)⟩,
   ⟨areaIndex (0,4,7),true,(61449/250000)⟩, ⟨areaIndex (1,3,8),true,(163969/500000)⟩, ⟨areaIndex (0,2,7),true,(73509/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 63,[1, 384, 396, 32, 408, 389, 60],⟨areaIndex (1,3,9),true,(18539/100000)⟩⟩, .regular ⟨.polynomial 16,[30, 385, 28, 390, 397, 15, 61],⟨areaIndex (3,5,9),true,(12839/40000)⟩⟩,
   .regular ⟨.polynomial 73,[418, 386, 414, 76, 37, 2, 375],⟨areaIndex (3,7,8),true,(1119/8000)⟩⟩, .regular ⟨.polynomial 81,[390, 51, 44, 48, 5, 385, 74],⟨areaIndex (7,8,9),true,(39621/250000)⟩⟩,
   .regular ⟨.polynomial 64,[91, 56, 14],⟨areaIndex (0,1,3),true,(240029/1000000)⟩⟩, .regular ⟨.polynomial 82,[92, 21, 67],⟨areaIndex (0,1,4),true,(208211/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[23, 418, 405],⟨areaIndex (0,1,8),true,(334021/1000000)⟩⟩, .regular ⟨.polynomial 66,[75, 423, 50],⟨areaIndex (0,2,3),false,(88213/125000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 17, 402],⟨areaIndex (0,2,4),true,(242907/500000)⟩⟩, .regular ⟨.polynomial 20,[425, 33, 21],⟨areaIndex (0,3,5),true,(410403/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[426, 422, 7],⟨areaIndex (0,3,8),true,(2607/8000)⟩⟩, .regular ⟨.polynomial 74,[20, 384, 11],⟨areaIndex (0,7,9),false,(376333/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(376333/1000000)⟩, ⟨areaIndex (0,3,8),true,(2607/8000)⟩, ⟨areaIndex (0,3,5),true,(410403/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(242907/500000)⟩, ⟨areaIndex (0,2,3),false,(88213/125000)⟩, ⟨areaIndex (0,1,8),true,(334021/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(208211/1000000)⟩, ⟨areaIndex (0,1,3),true,(240029/1000000)⟩, ⟨areaIndex (7,8,9),true,(39621/250000)⟩,
   ⟨areaIndex (3,7,8),true,(1119/8000)⟩, ⟨areaIndex (3,5,9),true,(12839/40000)⟩, ⟨areaIndex (1,3,9),true,(18539/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 74,[21, 20, 12],⟨areaIndex (0,4,9),true,(669237/1000000)⟩⟩, .regular ⟨.polynomial 83,[425, 21, 9],⟨areaIndex (0,8,9),true,(210863/500000)⟩⟩,
   .regular ⟨.polynomial 22,[417, 413, 29],⟨areaIndex (1,4,8),true,(78289/250000)⟩⟩, .regular ⟨.polynomial 23,[418, 19, 15],⟨areaIndex (1,4,9),true,(560803/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 34, 405],⟨areaIndex (2,3,4),true,(423153/1000000)⟩⟩, .regular ⟨.polynomial 67,[20, 410, 29],⟨areaIndex (2,3,5),true,(249443/500000)⟩⟩,
   .regular ⟨.polynomial 25,[407, 405, 32],⟨areaIndex (3,4,5),true,(319069/1000000)⟩⟩, .regular ⟨.polynomial 26,[408, 26, 403],⟨areaIndex (3,4,9),true,(14139/40000)⟩⟩,
   .support 68 ⟨areaIndex (2,7,9), areaIndex (0,7,9), areaIndex (0,2,9), (1023/1000)⟩ [68, 8] ⟨areaIndex (0,2,9),true,(3301/31250)⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(680931/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (3,4,5),false,(250557/500000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(576847/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(576847/1000000)⟩, ⟨areaIndex (3,4,5),false,(250557/500000)⟩, ⟨areaIndex (2,3,5),false,(680931/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(3301/31250)⟩, ⟨areaIndex (3,4,9),true,(14139/40000)⟩, ⟨areaIndex (3,4,5),true,(319069/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(249443/500000)⟩, ⟨areaIndex (2,3,4),true,(423153/1000000)⟩, ⟨areaIndex (1,4,9),true,(560803/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(78289/250000)⟩, ⟨areaIndex (0,8,9),true,(210863/500000)⟩, ⟨areaIndex (0,4,9),true,(669237/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 28,[52],⟨areaIndex (2,3,4),false,(662801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[89, 424, 437, 42, 41, 10],⟨areaIndex (4,7,8),true,(12737/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[401, 415, 42, 15, 406, 405],⟨areaIndex (0,1,8),false,(219679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[402, 416, 43, 16, 402],⟨areaIndex (0,4,8),false,(412131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[403, 417, 44, 17, 22, 398],⟨areaIndex (1,4,8),false,(401619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[404, 418, 45, 18, 449, 12],⟨areaIndex (2,3,8),true,(98499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[405, 419, 46, 19, 21, 5],⟨areaIndex (2,4,8),false,(137171/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, true⟩,[83, 28, 443, 447, 21, 82],⟨areaIndex (0,5,7),true,(68689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[84, 29, 444, 448, 446, 13, 46],⟨areaIndex (4,5,7),true,(152641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,8, false⟩,[85, 30, 445, 449, 5, 422],⟨areaIndex (4,7,8),false,(51643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[86, 31, 446, 450, 407, 14, 418],⟨areaIndex (4,7,9),false,(7659/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[408, 35, 43, 44, 462, 68, 443],⟨areaIndex (1,2,7),true,(137121/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(137121/1000000)⟩, ⟨areaIndex (4,7,9),false,(7659/20000)⟩, ⟨areaIndex (4,7,8),false,(51643/250000)⟩,
   ⟨areaIndex (4,5,7),true,(152641/1000000)⟩, ⟨areaIndex (0,5,7),true,(68689/500000)⟩, ⟨areaIndex (2,4,8),false,(137171/500000)⟩,
   ⟨areaIndex (2,3,8),true,(98499/500000)⟩, ⟨areaIndex (1,4,8),false,(401619/1000000)⟩, ⟨areaIndex (0,4,8),false,(412131/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(219679/500000)⟩, ⟨areaIndex (4,7,8),true,(12737/100000)⟩, ⟨areaIndex (2,3,4),false,(662801/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[408, 418, 44, 4, 75, 17, 16],⟨areaIndex (3,4,7),true,(373743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[407, 426, 22, 47, 464, 29, 413],⟨areaIndex (0,2,8),false,(680827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[408, 427, 23, 48, 33, 413],⟨areaIndex (0,3,8),false,(411021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[409, 428, 24, 49, 463, 29, 453],⟨areaIndex (0,5,8),true,(209009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[410, 429, 25, 50, 410],⟨areaIndex (1,3,8),false,(225319/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[411, 430, 26, 51, 61, 22],⟨areaIndex (4,5,8),true,(133623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[411, 54, 48, 47, 450, 438, 69],⟨areaIndex (2,7,9),true,(21277/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[14, 17, 442, 446, 422, 15],⟨areaIndex (0,4,7),false,(336239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[15, 18, 443, 447, 45, 27, 14],⟨areaIndex (2,3,7),true,(226407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[16, 19, 444, 448, 44, 25, 52],⟨areaIndex (3,7,9),true,(216227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[412, 428, 50, 52, 31, 4, 430],⟨areaIndex (4,7,8),true,(637/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[25, 59, 440, 2, 25],⟨areaIndex (2,3,7),false,(101297/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(101297/250000)⟩, ⟨areaIndex (4,7,8),true,(637/5000)⟩, ⟨areaIndex (3,7,9),true,(216227/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(226407/1000000)⟩, ⟨areaIndex (0,4,7),false,(336239/1000000)⟩, ⟨areaIndex (2,7,9),true,(21277/125000)⟩,
   ⟨areaIndex (4,5,8),true,(133623/1000000)⟩, ⟨areaIndex (1,3,8),false,(225319/500000)⟩, ⟨areaIndex (0,5,8),true,(209009/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(411021/1000000)⟩, ⟨areaIndex (0,2,8),false,(680827/1000000)⟩, ⟨areaIndex (3,4,7),true,(373743/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[26, 60, 441, 3, 31, 24],⟨areaIndex (2,4,7),false,(14273/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,7, false⟩,[26, 7, 436, 438, 1, 0, 442],⟨areaIndex (2,7,8),false,(18157/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[411, 434, 57, 439, 32, 78, 77],⟨areaIndex (2,5,8),true,(180811/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[412, 435, 58, 440, 63, 18, 433],⟨areaIndex (5,7,8),true,(7507/62500)⟩⟩,
   .regular ⟨.polynomial 29,[464, 5],⟨areaIndex (0,3,4),true,(2909/4000)⟩⟩, .regular ⟨.polynomial 30,[452, 50],⟨areaIndex (1,3,4),true,(29589/40000)⟩⟩,
   .regular ⟨.polynomial 33,[470, 22, 66],⟨areaIndex (0,3,5),true,(413121/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 458, 449],⟨areaIndex (1,2,4),true,(323121/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[459, 455, 9],⟨areaIndex (1,4,8),true,(1567/5000)⟩⟩, .regular ⟨.polynomial 76,[63, 456, 5],⟨areaIndex (1,5,8),true,(343447/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 76, 447],⟨areaIndex (2,3,4),true,(84841/200000)⟩⟩, .regular ⟨.polynomial 77,[14, 452, 71],⟨areaIndex (2,3,5),true,(10043/20000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(10043/20000)⟩, ⟨areaIndex (2,3,4),true,(84841/200000)⟩, ⟨areaIndex (1,5,8),true,(343447/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(1567/5000)⟩, ⟨areaIndex (1,2,4),true,(323121/1000000)⟩, ⟨areaIndex (0,3,5),true,(413121/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(29589/40000)⟩, ⟨areaIndex (0,3,4),true,(2909/4000)⟩, ⟨areaIndex (5,7,8),true,(7507/62500)⟩,
   ⟨areaIndex (2,5,8),true,(180811/500000)⟩, ⟨areaIndex (2,7,8),false,(18157/62500)⟩, ⟨areaIndex (2,4,7),false,(14273/50000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 39,[454, 453, 27],⟨areaIndex (2,4,5),true,(338641/1000000)⟩⟩, .regular ⟨.polynomial 40,[454, 18, 443],⟨areaIndex (2,5,9),true,(44527/125000)⟩⟩,
   .regular ⟨.polynomial 41,[451, 449, 20],⟨areaIndex (3,4,5),true,(319623/1000000)⟩⟩, .regular ⟨.polynomial 78,[490, 49, 56, 42, 25],⟨areaIndex (0,1,9),true,(109431/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 476, 480, 24, 25],⟨areaIndex (0,5,7),true,(70383/500000)⟩⟩, .regular ⟨.polynomial 54,[6, 3, 461, 4, 43],⟨areaIndex (2,4,9),true,(53633/200000)⟩⟩,
   .regular ⟨.polynomial 84,[61, 46, 13, 65, 436],⟨areaIndex (0,3,9),true,(4006/15625)⟩⟩, .regular ⟨.polynomial 7,[68, 47, 13, 463, 42],⟨areaIndex (1,3,9),true,(93023/500000)⟩⟩,
   .regular ⟨.polynomial 55,[62, 5, 482, 14, 443],⟨areaIndex (1,4,5),true,(162867/1000000)⟩⟩, .regular ⟨.polynomial 56,[60, 453, 85, 3, 442],⟨areaIndex (2,4,8),true,(2191/15625)⟩⟩,
   .regular ⟨.polynomial 70,[79, 469, 482, 473, 36],⟨areaIndex (0,1,7),true,(9533/62500)⟩⟩, .regular ⟨.polynomial 71,[64, 460, 60, 14, 30],⟨areaIndex (0,4,8),true,(59113/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(59113/200000)⟩, ⟨areaIndex (0,1,7),true,(9533/62500)⟩, ⟨areaIndex (2,4,8),true,(2191/15625)⟩,
   ⟨areaIndex (1,4,5),true,(162867/1000000)⟩, ⟨areaIndex (1,3,9),true,(93023/500000)⟩, ⟨areaIndex (0,3,9),true,(4006/15625)⟩,
   ⟨areaIndex (2,4,9),true,(53633/200000)⟩, ⟨areaIndex (0,5,7),true,(70383/500000)⟩, ⟨areaIndex (0,1,9),true,(109431/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(319623/1000000)⟩, ⟨areaIndex (2,5,9),true,(44527/125000)⟩, ⟨areaIndex (2,4,5),true,(338641/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 11,[0, 471, 484, 15, 45],⟨areaIndex (4,7,8),true,(128901/1000000)⟩⟩, .regular ⟨.polynomial 12,[16, 460, 15, 462, 32],⟨areaIndex (4,5,8),true,(33889/250000)⟩⟩,
   .regular ⟨.polynomial 79,[10, 8, 61, 482, 441],⟨areaIndex (0,2,9),true,(26723/250000)⟩⟩, .regular ⟨.polynomial 59,[457, 22, 29, 489, 73, 84, 448],⟨areaIndex (3,5,7),true,(190371/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[77, 85, 17, 5, 20, 492, 446],⟨areaIndex (0,2,7),true,(38709/250000)⟩⟩, .regular ⟨.polynomial 13,[23, 489, 466, 6, 20, 493, 33],⟨areaIndex (1,3,8),true,(33347/100000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 490, 467, 7, 21, 494, 37],⟨areaIndex (0,4,7),true,(49763/200000)⟩⟩, .regular ⟨.polynomial 46,[59, 8, 63, 495, 11, 0, 449],⟨areaIndex (0,7,9),true,(88913/500000)⟩⟩,
   .regular ⟨.polynomial 60,[469, 0, 464, 496, 60, 492, 36],⟨areaIndex (3,8,9),true,(86337/500000)⟩⟩, .regular ⟨.polynomial 47,[18, 10, 495, 86, 26, 484, 456],⟨areaIndex (1,5,7),true,(539/4000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 481, 471, 11, 71, 485, 54],⟨areaIndex (1,3,7),true,(272063/1000000)⟩⟩, .regular ⟨.polynomial 15,[81, 47, 21, 0, 479, 1, 61],⟨areaIndex (1,7,9),true,(56341/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(56341/250000)⟩, ⟨areaIndex (1,3,7),true,(272063/1000000)⟩, ⟨areaIndex (1,5,7),true,(539/4000)⟩,
   ⟨areaIndex (3,8,9),true,(86337/500000)⟩, ⟨areaIndex (0,7,9),true,(88913/500000)⟩, ⟨areaIndex (0,4,7),true,(49763/200000)⟩,
   ⟨areaIndex (1,3,8),true,(33347/100000)⟩, ⟨areaIndex (0,2,7),true,(38709/250000)⟩, ⟨areaIndex (3,5,7),true,(190371/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(26723/250000)⟩, ⟨areaIndex (4,5,8),true,(33889/250000)⟩, ⟨areaIndex (4,7,8),true,(128901/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 61,[31, 41, 64, 7, 17, 478, 457],⟨areaIndex (2,3,7),true,(115593/500000)⟩⟩, .regular ⟨.polynomial 72,[76, 4, 19, 74, 10, 474, 458],⟨areaIndex (2,3,8),true,(207027/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[482, 489, 18, 480, 494, 49, 51],⟨areaIndex (1,2,3),true,(15853/100000)⟩⟩, .regular ⟨.polynomial 48,[85, 481, 25, 50, 483, 54, 65],⟨areaIndex (4,7,9),true,(260201/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[1, 472, 484, 31, 496, 477, 57],⟨areaIndex (1,3,9),true,(191507/1000000)⟩⟩, .regular ⟨.polynomial 16,[29, 473, 27, 478, 485, 15, 58],⟨areaIndex (3,5,9),true,(84233/250000)⟩⟩,
   .regular ⟨.polynomial 73,[506, 474, 502, 70, 79, 2, 463],⟨areaIndex (3,7,8),true,(72153/500000)⟩⟩, .regular ⟨.polynomial 85,[518, 87, 499, 503, 16, 490, 41],⟨areaIndex (0,1,9),true,(28681/250000)⟩⟩,
   .regular ⟨.polynomial 81,[479, 49, 41, 46, 6, 474, 70],⟨areaIndex (7,8,9),true,(83177/500000)⟩⟩, .regular ⟨.polynomial 86,[474, 86, 55],⟨areaIndex (1,2,8),false,(106881/200000)⟩⟩,
   .regular ⟨.polynomial 64,[87, 55, 16],⟨areaIndex (0,1,3),true,(25647/100000)⟩⟩, .regular ⟨.polynomial 82,[88, 23, 66],⟨areaIndex (0,1,4),true,(227967/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(227967/1000000)⟩, ⟨areaIndex (0,1,3),true,(25647/100000)⟩, ⟨areaIndex (1,2,8),false,(106881/200000)⟩,
   ⟨areaIndex (7,8,9),true,(83177/500000)⟩, ⟨areaIndex (0,1,9),true,(28681/250000)⟩, ⟨areaIndex (3,7,8),true,(72153/500000)⟩,
   ⟨areaIndex (3,5,9),true,(84233/250000)⟩, ⟨areaIndex (1,3,9),true,(191507/1000000)⟩, ⟨areaIndex (4,7,9),true,(260201/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(15853/100000)⟩, ⟨areaIndex (2,3,8),true,(207027/1000000)⟩, ⟨areaIndex (2,3,7),true,(115593/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 65,[25, 508, 495],⟨areaIndex (0,1,8),true,(10579/31250)⟩⟩, .regular ⟨.polynomial 49,[20, 18, 491],⟨areaIndex (0,2,4),true,(496651/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[514, 33, 22],⟨areaIndex (0,3,5),true,(424137/1000000)⟩⟩, .regular ⟨.polynomial 21,[515, 511, 8],⟨areaIndex (0,3,8),true,(165153/500000)⟩⟩,
   .regular ⟨.polynomial 74,[21, 20, 12],⟨areaIndex (0,4,9),true,(343421/500000)⟩⟩, .regular ⟨.polynomial 83,[513, 21, 8],⟨areaIndex (0,8,9),true,(21859/50000)⟩⟩,
   .regular ⟨.polynomial 22,[505, 501, 29],⟨areaIndex (1,4,8),true,(314901/1000000)⟩⟩, .regular ⟨.polynomial 23,[506, 19, 15],⟨areaIndex (1,4,9),true,(115713/200000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 34, 493],⟨areaIndex (2,3,4),true,(440251/1000000)⟩⟩, .regular ⟨.polynomial 67,[20, 498, 29],⟨areaIndex (2,3,5),true,(514557/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[495, 493, 32],⟨areaIndex (3,4,5),true,(80389/250000)⟩⟩, .regular ⟨.polynomial 26,[496, 26, 491],⟨areaIndex (3,4,9),true,(179337/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(179337/500000)⟩, ⟨areaIndex (3,4,5),true,(80389/250000)⟩, ⟨areaIndex (2,3,5),true,(514557/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(440251/1000000)⟩, ⟨areaIndex (1,4,9),true,(115713/200000)⟩, ⟨areaIndex (1,4,8),true,(314901/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(21859/50000)⟩, ⟨areaIndex (0,4,9),true,(343421/500000)⟩, ⟨areaIndex (0,3,8),true,(165153/500000)⟩,
   ⟨areaIndex (0,3,5),true,(424137/1000000)⟩, ⟨areaIndex (0,2,4),true,(496651/1000000)⟩, ⟨areaIndex (0,1,8),true,(10579/31250)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,5),false,(169611/250000)⟩⟩, .regular ⟨.polynomial 28,[48],⟨areaIndex (2,3,4),false,(661359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[83, 509, 522, 39, 38, 7],⟨areaIndex (4,7,8),true,(64609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[486, 500, 39, 11, 491, 490],⟨areaIndex (0,1,8),false,(109729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[487, 501, 40, 12, 487],⟨areaIndex (0,4,8),false,(4077/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[488, 502, 41, 13, 17, 483],⟨areaIndex (1,4,8),false,(9871/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[489, 503, 42, 14, 22, 25, 10],⟨areaIndex (1,8,9),true,(326399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[490, 504, 43, 15, 17, 5],⟨areaIndex (2,4,8),false,(33611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, true⟩,[77, 25, 528, 532, 17, 76],⟨areaIndex (0,5,7),true,(143259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[78, 26, 529, 533, 531, 10, 43],⟨areaIndex (4,5,7),true,(154343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[79, 27, 530, 534, 491, 10, 502],⟨areaIndex (4,7,9),false,(377017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[492, 31, 39, 40, 546, 63, 527],⟨areaIndex (1,2,7),true,(139749/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(139749/1000000)⟩, ⟨areaIndex (4,7,9),false,(377017/1000000)⟩, ⟨areaIndex (4,5,7),true,(154343/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(143259/1000000)⟩, ⟨areaIndex (2,4,8),false,(33611/125000)⟩, ⟨areaIndex (1,8,9),true,(326399/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(9871/25000)⟩, ⟨areaIndex (0,4,8),false,(4077/10000)⟩, ⟨areaIndex (0,1,8),false,(109729/250000)⟩,
   ⟨areaIndex (4,7,8),true,(64609/500000)⟩, ⟨areaIndex (2,3,4),false,(661359/1000000)⟩, ⟨areaIndex (2,3,5),false,(169611/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[492, 502, 40, 3, 67, 13, 12],⟨areaIndex (3,4,7),true,(188421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[491, 510, 18, 43, 26, 496],⟨areaIndex (0,3,8),false,(50943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[492, 511, 19, 44, 546, 23, 536],⟨areaIndex (0,5,8),true,(13419/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[493, 512, 20, 45, 493],⟨areaIndex (1,3,8),false,(448893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[494, 513, 21, 46, 55, 17],⟨areaIndex (4,5,8),true,(135861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[494, 49, 43, 42, 533, 521, 63],⟨areaIndex (2,7,9),true,(172699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[12, 15, 525, 529, 505, 13],⟨areaIndex (0,4,7),false,(333267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[13, 16, 526, 530, 40, 22, 41],⟨areaIndex (2,3,7),true,(236309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,8, true⟩,[14, 17, 527, 531, 4, 517],⟨areaIndex (3,7,8),false,(8621/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[15, 18, 528, 532, 40, 21, 48],⟨areaIndex (3,7,9),true,(222647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[491, 514, 49, 519, 24, 69, 68],⟨areaIndex (2,5,8),true,(1461/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[492, 515, 50, 520, 55, 13, 513],⟨areaIndex (5,7,8),true,(61027/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61027/500000)⟩, ⟨areaIndex (2,5,8),true,(1461/4000)⟩, ⟨areaIndex (3,7,9),true,(222647/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(8621/40000)⟩, ⟨areaIndex (2,3,7),true,(236309/1000000)⟩, ⟨areaIndex (0,4,7),false,(333267/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(172699/1000000)⟩, ⟨areaIndex (4,5,8),true,(135861/1000000)⟩, ⟨areaIndex (1,3,8),false,(448893/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(13419/62500)⟩, ⟨areaIndex (0,3,8),false,(50943/125000)⟩, ⟨areaIndex (3,4,7),true,(188421/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[544, 21],⟨areaIndex (0,3,4),true,(182267/250000)⟩⟩, .regular ⟨.polynomial 30,[532, 42],⟨areaIndex (1,3,4),true,(186039/250000)⟩⟩,
   .regular ⟨.polynomial 33,[550, 17, 58],⟨areaIndex (0,3,5),true,(42663/100000)⟩⟩, .regular ⟨.polynomial 35,[15, 538, 529],⟨areaIndex (1,2,4),true,(325749/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[539, 535, 25],⟨areaIndex (1,4,8),true,(157609/500000)⟩⟩, .regular ⟨.polynomial 76,[55, 536, 5],⟨areaIndex (1,5,8),true,(87451/250000)⟩⟩,
   .regular ⟨.polynomial 77,[10, 531, 62],⟨areaIndex (2,3,5),true,(1624/3125)⟩⟩, .regular ⟨.polynomial 39,[533, 532, 21],⟨areaIndex (2,4,5),true,(340343/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[533, 14, 522],⟨areaIndex (2,5,9),true,(358699/1000000)⟩⟩, .regular ⟨.polynomial 41,[530, 528, 16],⟨areaIndex (3,4,5),true,(321861/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[7, 554, 558, 19, 20],⟨areaIndex (0,5,7),true,(146349/1000000)⟩⟩, .regular ⟨.polynomial 87,[570, 28, 46, 551, 49],⟨areaIndex (0,1,9),true,(57857/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(57857/500000)⟩, ⟨areaIndex (0,5,7),true,(146349/1000000)⟩, ⟨areaIndex (3,4,5),true,(321861/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(358699/1000000)⟩, ⟨areaIndex (2,4,5),true,(340343/1000000)⟩, ⟨areaIndex (2,3,5),true,(1624/3125)⟩,
   ⟨areaIndex (1,5,8),true,(87451/250000)⟩, ⟨areaIndex (1,4,8),true,(157609/500000)⟩, ⟨areaIndex (1,2,4),true,(325749/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(42663/100000)⟩, ⟨areaIndex (1,3,4),true,(186039/250000)⟩, ⟨areaIndex (0,3,4),true,(182267/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 54,[39, 3, 540, 4, 35],⟨areaIndex (2,4,9),true,(139709/500000)⟩⟩, .regular ⟨.polynomial 55,[49, 3, 559, 11, 520],⟨areaIndex (1,4,5),true,(6863/40000)⟩⟩,
   .regular ⟨.polynomial 56,[48, 530, 74, 1, 519],⟨areaIndex (2,4,8),true,(29423/200000)⟩⟩, .regular ⟨.polynomial 57,[563, 546, 559, 64, 18],⟨areaIndex (0,1,7),true,(78763/500000)⟩⟩,
   .regular ⟨.polynomial 71,[51, 537, 48, 11, 24],⟨areaIndex (0,4,8),true,(302079/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 548, 561, 12, 37],⟨areaIndex (4,7,8),true,(32699/250000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 537, 12, 539, 26],⟨areaIndex (4,5,8),true,(8611/62500)⟩⟩, .regular ⟨.polynomial 79,[7, 6, 50, 559, 518],⟨areaIndex (0,2,9),true,(112289/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[534, 19, 22, 566, 62, 73, 525],⟨areaIndex (3,5,7),true,(196889/1000000)⟩⟩, .regular ⟨.polynomial 80,[66, 74, 48, 5, 17, 569, 523],⟨areaIndex (0,2,7),true,(81169/500000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 566, 543, 6, 17, 570, 27],⟨areaIndex (1,3,8),true,(169791/500000)⟩⟩, .regular ⟨.polynomial 13,[21, 567, 544, 7, 18, 571, 31],⟨areaIndex (0,4,7),true,(15757/62500)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(15757/62500)⟩, ⟨areaIndex (1,3,8),true,(169791/500000)⟩, ⟨areaIndex (0,2,7),true,(81169/500000)⟩,
   ⟨areaIndex (3,5,7),true,(196889/1000000)⟩, ⟨areaIndex (0,2,9),true,(112289/1000000)⟩, ⟨areaIndex (4,5,8),true,(8611/62500)⟩,
   ⟨areaIndex (4,7,8),true,(32699/250000)⟩, ⟨areaIndex (0,4,8),true,(302079/1000000)⟩, ⟨areaIndex (0,1,7),true,(78763/500000)⟩,
   ⟨areaIndex (2,4,8),true,(29423/200000)⟩, ⟨areaIndex (1,4,5),true,(6863/40000)⟩, ⟨areaIndex (2,4,9),true,(139709/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 46,[48, 8, 52, 572, 67, 0, 526],⟨areaIndex (0,7,9),true,(92547/500000)⟩⟩, .regular ⟨.polynomial 60,[546, 0, 541, 573, 49, 569, 30],⟨areaIndex (3,8,9),true,(177693/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 10, 572, 75, 23, 561, 533],⟨areaIndex (1,5,7),true,(34801/250000)⟩⟩, .regular ⟨.polynomial 14,[26, 558, 548, 11, 59, 562, 46],⟨areaIndex (1,3,7),true,(55517/200000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 40, 19, 0, 556, 1, 51],⟨areaIndex (1,7,9),true,(117623/500000)⟩⟩, .regular ⟨.polynomial 72,[63, 3, 16, 61, 9, 550, 534],⟨areaIndex (2,3,8),true,(218189/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[558, 565, 73, 556, 570, 41, 43],⟨areaIndex (1,2,3),true,(163137/1000000)⟩⟩, .regular ⟨.polynomial 48,[73, 557, 22, 42, 559, 45, 54],⟨areaIndex (4,7,9),true,(133291/500000)⟩⟩,
   .regular ⟨.polynomial 63,[1, 548, 560, 27, 572, 553, 48],⟨areaIndex (1,3,9),true,(197613/1000000)⟩⟩, .regular ⟨.polynomial 16,[26, 549, 24, 554, 561, 14, 49],⟨areaIndex (3,5,9),true,(10983/31250)⟩⟩,
   .regular ⟨.polynomial 73,[582, 550, 578, 58, 66, 2, 539],⟨areaIndex (3,7,8),true,(148583/1000000)⟩⟩, .regular ⟨.polynomial 88,[18, 549, 551, 24, 65, 49, 540],⟨areaIndex (5,7,8),true,(124729/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(124729/1000000)⟩, ⟨areaIndex (3,7,8),true,(148583/1000000)⟩, ⟨areaIndex (3,5,9),true,(10983/31250)⟩,
   ⟨areaIndex (1,3,9),true,(197613/1000000)⟩, ⟨areaIndex (4,7,9),true,(133291/500000)⟩, ⟨areaIndex (1,2,3),true,(163137/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(218189/1000000)⟩, ⟨areaIndex (1,7,9),true,(117623/500000)⟩, ⟨areaIndex (1,3,7),true,(55517/200000)⟩,
   ⟨areaIndex (1,5,7),true,(34801/250000)⟩, ⟨areaIndex (3,8,9),true,(177693/1000000)⟩, ⟨areaIndex (0,7,9),true,(92547/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 81,[555, 42, 37, 38, 6, 550, 59],⟨areaIndex (7,8,9),true,(173447/1000000)⟩⟩, .regular ⟨.polynomial 64,[72, 47, 14],⟨areaIndex (0,1,3),true,(135283/500000)⟩⟩,
   .regular ⟨.polynomial 82,[73, 21, 56],⟨areaIndex (0,1,4),true,(245767/1000000)⟩⟩, .regular ⟨.polynomial 65,[23, 583, 570],⟨areaIndex (0,1,8),true,(171763/500000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 16, 566],⟨areaIndex (0,2,4),true,(10149/20000)⟩⟩, .regular ⟨.polynomial 20,[589, 30, 20],⟨areaIndex (0,3,5),true,(218119/500000)⟩⟩,
   .regular ⟨.polynomial 21,[590, 586, 7],⟨areaIndex (0,3,8),true,(334583/1000000)⟩⟩, .regular ⟨.polynomial 83,[587, 18, 6],⟨areaIndex (0,8,9),true,(451541/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[579, 575, 26],⟨areaIndex (1,4,8),true,(79199/250000)⟩⟩, .regular ⟨.polynomial 23,[580, 16, 13],⟨areaIndex (1,4,9),true,(148707/250000)⟩⟩,
   .regular ⟨.polynomial 89,[19, 577, 10],⟨areaIndex (1,5,8),true,(356933/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 32, 568],⟨areaIndex (2,3,4),true,(7161/15625)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(7161/15625)⟩, ⟨areaIndex (1,5,8),true,(356933/1000000)⟩, ⟨areaIndex (1,4,9),true,(148707/250000)⟩,
   ⟨areaIndex (1,4,8),true,(79199/250000)⟩, ⟨areaIndex (0,8,9),true,(451541/1000000)⟩, ⟨areaIndex (0,3,8),true,(334583/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(218119/500000)⟩, ⟨areaIndex (0,2,4),true,(10149/20000)⟩, ⟨areaIndex (0,1,8),true,(171763/500000)⟩,
   ⟨areaIndex (0,1,4),true,(245767/1000000)⟩, ⟨areaIndex (0,1,3),true,(135283/500000)⟩, ⟨areaIndex (7,8,9),true,(173447/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 25,[569, 567, 29],⟨areaIndex (3,4,5),true,(5059/15625)⟩⟩, .regular ⟨.polynomial 26,[570, 23, 565],⟨areaIndex (3,4,9),true,(363693/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,5),false,(10566/15625)⟩⟩, .regular ⟨.polynomial 28,[43],⟨areaIndex (2,3,4),false,(659657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[72, 583, 596, 36, 35, 7],⟨areaIndex (4,7,8),true,(13113/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[560, 574, 36, 10, 565, 564],⟨areaIndex (0,1,8),false,(438491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[561, 575, 37, 11, 561],⟨areaIndex (0,4,8),false,(403423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[562, 576, 38, 12, 16, 557],⟨areaIndex (1,4,8),false,(194219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[563, 577, 39, 13, 15, 4],⟨areaIndex (2,4,8),false,(263449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, true⟩,[67, 22, 601, 605, 15, 66],⟨areaIndex (0,5,7),true,(74271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[68, 23, 602, 606, 604, 9, 39],⟨areaIndex (4,5,7),true,(155879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[69, 24, 603, 607, 564, 9, 575],⟨areaIndex (4,7,9),false,(18581/50000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(18581/50000)⟩, ⟨areaIndex (4,5,7),true,(155879/1000000)⟩, ⟨areaIndex (0,5,7),true,(74271/500000)⟩,
   ⟨areaIndex (2,4,8),false,(263449/1000000)⟩, ⟨areaIndex (1,4,8),false,(194219/500000)⟩, ⟨areaIndex (0,4,8),false,(403423/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(438491/1000000)⟩, ⟨areaIndex (4,7,8),true,(13113/100000)⟩, ⟨areaIndex (2,3,4),false,(659657/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(10566/15625)⟩, ⟨areaIndex (3,4,9),true,(363693/1000000)⟩, ⟨areaIndex (3,4,5),true,(5059/15625)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[565, 28, 35, 36, 619, 56, 600],⟨areaIndex (1,2,7),true,(17777/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[565, 575, 36, 3, 60, 12, 11],⟨areaIndex (3,4,7),true,(1899/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[564, 583, 17, 39, 24, 569],⟨areaIndex (0,3,8),false,(25261/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[565, 584, 18, 40, 619, 21, 609],⟨areaIndex (0,5,8),true,(21991/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[566, 585, 19, 41, 566],⟨areaIndex (1,3,8),false,(223499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[567, 586, 20, 42, 51, 16],⟨areaIndex (4,5,8),true,(69169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[567, 45, 39, 38, 606, 594, 57],⟨areaIndex (2,7,9),true,(43771/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[11, 14, 598, 602, 578, 12],⟨areaIndex (0,4,7),false,(41293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[12, 15, 599, 603, 37, 20, 38],⟨areaIndex (2,3,7),true,(123493/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,8, true⟩,[13, 16, 600, 604, 4, 590],⟨areaIndex (3,7,8),false,(210691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[14, 17, 601, 605, 37, 20, 44],⟨areaIndex (3,7,9),true,(228949/1000000)⟩⟩, .regular ⟨.polynomial 29,[615, 18],⟨areaIndex (0,3,4),true,(36549/50000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(36549/50000)⟩, ⟨areaIndex (3,7,9),true,(228949/1000000)⟩, ⟨areaIndex (3,7,8),false,(210691/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(123493/500000)⟩, ⟨areaIndex (0,4,7),false,(41293/125000)⟩, ⟨areaIndex (2,7,9),true,(43771/250000)⟩,
   ⟨areaIndex (4,5,8),true,(69169/500000)⟩, ⟨areaIndex (1,3,8),false,(223499/500000)⟩, ⟨areaIndex (0,5,8),true,(21991/100000)⟩,
   ⟨areaIndex (0,3,8),false,(25261/62500)⟩, ⟨areaIndex (3,4,7),true,(1899/5000)⟩, ⟨areaIndex (1,2,7),true,(17777/125000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 33,[620, 14, 51],⟨areaIndex (0,3,5),true,(438431/1000000)⟩⟩, .regular ⟨.polynomial 90,[45, 608, 11],⟨areaIndex (1,3,4),true,(150077/200000)⟩⟩,
   .regular ⟨.polynomial 36,[609, 605, 21],⟨areaIndex (1,4,8),true,(31713/100000)⟩⟩, .regular ⟨.polynomial 77,[6, 600, 54],⟨areaIndex (2,3,5),true,(859/1600)⟩⟩,
   .regular ⟨.polynomial 40,[601, 9, 590],⟨areaIndex (2,5,9),true,(90271/250000)⟩⟩, .regular ⟨.polynomial 41,[598, 596, 11],⟨areaIndex (3,4,5),true,(162169/500000)⟩⟩,
   .regular ⟨.polynomial 69,[5, 622, 626, 14, 15],⟨areaIndex (0,5,7),true,(75741/500000)⟩⟩, .regular ⟨.polynomial 57,[627, 610, 623, 51, 9],⟨areaIndex (0,1,7),true,(163577/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[40, 601, 37, 5, 15],⟨areaIndex (0,4,8),true,(308847/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 612, 625, 6, 27],⟨areaIndex (4,7,8),true,(33191/250000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 601, 35, 603, 17],⟨areaIndex (4,5,8),true,(140241/1000000)⟩⟩, .regular ⟨.polynomial 59,[597, 11, 12, 629, 49, 59, 588],⟨areaIndex (3,5,7),true,(101607/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(101607/500000)⟩, ⟨areaIndex (4,5,8),true,(140241/1000000)⟩, ⟨areaIndex (4,7,8),true,(33191/250000)⟩,
   ⟨areaIndex (0,4,8),true,(308847/1000000)⟩, ⟨areaIndex (0,1,7),true,(163577/1000000)⟩, ⟨areaIndex (0,5,7),true,(75741/500000)⟩,
   ⟨areaIndex (3,4,5),true,(162169/500000)⟩, ⟨areaIndex (2,5,9),true,(90271/250000)⟩, ⟨areaIndex (2,3,5),true,(859/1600)⟩,
   ⟨areaIndex (1,4,8),true,(31713/100000)⟩, ⟨areaIndex (1,3,4),true,(150077/200000)⟩, ⟨areaIndex (0,3,5),true,(438431/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 13,[10, 628, 605, 4, 9, 632, 16],⟨areaIndex (1,3,8),true,(173291/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 629, 606, 5, 10, 633, 20],⟨areaIndex (0,4,7),true,(128067/500000)⟩⟩,
   .regular ⟨.polynomial 46,[36, 6, 40, 634, 53, 0, 588],⟨areaIndex (0,7,9),true,(7723/40000)⟩⟩, .regular ⟨.polynomial 60,[608, 0, 603, 635, 37, 631, 19],⟨areaIndex (3,8,9),true,(7317/40000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 8, 634, 60, 15, 623, 595],⟨areaIndex (1,5,7),true,(71987/500000)⟩⟩, .regular ⟨.polynomial 14,[17, 620, 610, 9, 46, 624, 34],⟨areaIndex (1,3,7),true,(5667/20000)⟩⟩,
   .regular ⟨.polynomial 15,[56, 29, 13, 0, 618, 1, 39],⟨areaIndex (1,7,9),true,(49003/200000)⟩⟩, .regular ⟨.polynomial 62,[619, 626, 58, 617, 631, 29, 31],⟨areaIndex (1,2,3),true,(83887/500000)⟩⟩,
   .regular ⟨.polynomial 48,[58, 618, 15, 30, 620, 33, 41],⟨areaIndex (4,7,9),true,(10903/40000)⟩⟩, .regular ⟨.polynomial 63,[1, 609, 621, 18, 633, 614, 36],⟨areaIndex (1,3,9),true,(40801/200000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 610, 17, 615, 622, 11, 37],⟨areaIndex (3,5,9),true,(183247/500000)⟩⟩, .regular ⟨.polynomial 73,[643, 611, 639, 45, 52, 2, 600],⟨areaIndex (3,7,8),true,(15271/100000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(15271/100000)⟩, ⟨areaIndex (3,5,9),true,(183247/500000)⟩, ⟨areaIndex (1,3,9),true,(40801/200000)⟩,
   ⟨areaIndex (4,7,9),true,(10903/40000)⟩, ⟨areaIndex (1,2,3),true,(83887/500000)⟩, ⟨areaIndex (1,7,9),true,(49003/200000)⟩,
   ⟨areaIndex (1,3,7),true,(5667/20000)⟩, ⟨areaIndex (1,5,7),true,(71987/500000)⟩, ⟨areaIndex (3,8,9),true,(7317/40000)⟩,
   ⟨areaIndex (0,7,9),true,(7723/40000)⟩, ⟨areaIndex (0,4,7),true,(128067/500000)⟩, ⟨areaIndex (1,3,8),true,(173291/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 88,[15, 610, 612, 17, 52, 37, 601],⟨areaIndex (5,7,8),true,(64659/500000)⟩⟩, .regular ⟨.polynomial 64,[57, 34, 12],⟨areaIndex (0,1,3),true,(71483/250000)⟩⟩,
   .regular ⟨.polynomial 82,[58, 17, 42],⟨areaIndex (0,1,4),true,(52787/200000)⟩⟩, .regular ⟨.polynomial 65,[19, 643, 630],⟨areaIndex (0,1,8),true,(349577/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[57, 19, 621],⟨areaIndex (0,3,4),true,(73643/100000)⟩⟩, .regular ⟨.polynomial 20,[649, 22, 17],⟨areaIndex (0,3,5),true,(27981/62500)⟩⟩,
   .regular ⟨.polynomial 21,[650, 646, 6],⟨areaIndex (0,3,8),true,(33871/100000)⟩⟩, .regular ⟨.polynomial 22,[638, 634, 21],⟨areaIndex (1,4,8),true,(79691/250000)⟩⟩,
   .regular ⟨.polynomial 23,[639, 13, 11],⟨areaIndex (1,4,9),true,(61059/100000)⟩⟩, .regular ⟨.polynomial 89,[16, 636, 8],⟨areaIndex (1,5,8),true,(91573/250000)⟩⟩,
   .regular ⟨.polynomial 25,[627, 625, 23],⟨areaIndex (3,4,5),true,(326241/1000000)⟩⟩, .regular ⟨.polynomial 26,[628, 19, 623],⟨areaIndex (3,4,9),true,(14757/40000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(14757/40000)⟩, ⟨areaIndex (3,4,5),true,(326241/1000000)⟩, ⟨areaIndex (1,5,8),true,(91573/250000)⟩,
   ⟨areaIndex (1,4,9),true,(61059/100000)⟩, ⟨areaIndex (1,4,8),true,(79691/250000)⟩, ⟨areaIndex (0,3,8),true,(33871/100000)⟩,
   ⟨areaIndex (0,3,5),true,(27981/62500)⟩, ⟨areaIndex (0,3,4),true,(73643/100000)⟩, ⟨areaIndex (0,1,8),true,(349577/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(52787/200000)⟩, ⟨areaIndex (0,1,3),true,(71483/250000)⟩, ⟨areaIndex (5,7,8),true,(64659/500000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,5),false,(673759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[55, 640, 653, 29, 28, 5],⟨areaIndex (4,7,8),true,(13311/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[617, 631, 29, 7, 622, 621],⟨areaIndex (0,1,8),false,(1369/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[618, 632, 30, 8, 618],⟨areaIndex (0,4,8),false,(6239/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[619, 633, 31, 9, 13, 614],⟨areaIndex (1,4,8),false,(382149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, true⟩,[50, 17, 657, 661, 11, 49],⟨areaIndex (0,5,7),true,(76807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[51, 18, 658, 662, 660, 7, 31],⟨areaIndex (4,5,7),true,(78769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[619, 629, 28, 1, 14, 8, 7],⟨areaIndex (3,4,7),true,(47957/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[618, 637, 12, 31, 18, 623],⟨areaIndex (0,3,8),false,(400599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[619, 638, 13, 32, 673, 15, 663],⟨areaIndex (0,5,8),true,(112481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[620, 639, 14, 33, 620],⟨areaIndex (1,3,8),false,(44503/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[620, 35, 30, 29, 659, 647, 42],⟨areaIndex (2,7,9),true,(177541/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(177541/1000000)⟩, ⟨areaIndex (1,3,8),false,(44503/100000)⟩, ⟨areaIndex (0,5,8),true,(112481/500000)⟩,
   ⟨areaIndex (0,3,8),false,(400599/1000000)⟩, ⟨areaIndex (3,4,7),true,(47957/125000)⟩, ⟨areaIndex (4,5,7),true,(78769/500000)⟩,
   ⟨areaIndex (0,5,7),true,(76807/500000)⟩, ⟨areaIndex (1,4,8),false,(382149/1000000)⟩, ⟨areaIndex (0,4,8),false,(6239/15625)⟩,
   ⟨areaIndex (0,1,8),false,(1369/3125)⟩, ⟨areaIndex (4,7,8),true,(13311/100000)⟩, ⟨areaIndex (2,3,5),false,(673759/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[7, 10, 651, 655, 631, 8],⟨areaIndex (0,4,7),false,(163697/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,8, true⟩,[8, 11, 652, 656, 2, 642],⟨areaIndex (3,7,8),false,(6431/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[9, 12, 653, 657, 28, 14, 34],⟨areaIndex (3,7,9),true,(58883/250000)⟩⟩, .regular ⟨.polynomial 0,[20, 42, 644],⟨areaIndex (0,3,4),true,(740557/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[672, 10, 40],⟨areaIndex (0,3,5),true,(112457/250000)⟩⟩, .regular ⟨.polynomial 90,[35, 660, 9],⟨areaIndex (1,3,4),true,(380003/500000)⟩⟩,
   .regular ⟨.polynomial 36,[661, 657, 16],⟨areaIndex (1,4,8),true,(31911/100000)⟩⟩, .regular ⟨.polynomial 40,[652, 7, 641],⟨areaIndex (2,5,9),true,(363541/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[3, 672, 676, 10, 11],⟨areaIndex (0,5,7),true,(78327/500000)⟩⟩, .regular ⟨.polynomial 57,[677, 660, 673, 39, 7],⟨areaIndex (0,1,7),true,(170077/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[30, 651, 27, 3, 11],⟨areaIndex (0,4,8),true,(12637/40000)⟩⟩, .regular ⟨.polynomial 11,[0, 662, 675, 4, 20],⟨areaIndex (4,7,8),true,(134811/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(134811/1000000)⟩, ⟨areaIndex (0,4,8),true,(12637/40000)⟩, ⟨areaIndex (0,1,7),true,(170077/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(78327/500000)⟩, ⟨areaIndex (2,5,9),true,(363541/1000000)⟩, ⟨areaIndex (1,4,8),true,(31911/100000)⟩,
   ⟨areaIndex (1,3,4),true,(380003/500000)⟩, ⟨areaIndex (0,3,5),true,(112457/250000)⟩, ⟨areaIndex (0,3,4),true,(740557/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(58883/250000)⟩, ⟨areaIndex (3,7,8),false,(6431/31250)⟩, ⟨areaIndex (0,4,7),false,(163697/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 12,[5, 651, 26, 653, 13],⟨areaIndex (4,5,8),true,(143231/1000000)⟩⟩, .regular ⟨.polynomial 59,[647, 9, 10, 679, 38, 47, 638],⟨areaIndex (3,5,7),true,(210947/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 678, 655, 4, 7, 682, 13],⟨areaIndex (1,3,8),true,(354847/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 679, 656, 5, 8, 683, 16],⟨areaIndex (0,4,7),true,(261049/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[28, 6, 31, 684, 42, 0, 638],⟨areaIndex (0,7,9),true,(40333/200000)⟩⟩, .regular ⟨.polynomial 60,[658, 0, 653, 685, 29, 681, 16],⟨areaIndex (3,8,9),true,(377/2000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 669, 659, 8, 35, 673, 26],⟨areaIndex (1,3,7),true,(36373/125000)⟩⟩, .regular ⟨.polynomial 48,[44, 665, 11, 23, 667, 24, 30],⟨areaIndex (4,7,9),true,(139671/500000)⟩⟩,
   .regular ⟨.polynomial 73,[688, 656, 684, 32, 37, 0, 645],⟨areaIndex (3,7,8),true,(157169/1000000)⟩⟩, .regular ⟨.polynomial 82,[41, 10, 28],⟨areaIndex (0,1,4),true,(283353/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 686, 673],⟨areaIndex (0,1,8),true,(356077/1000000)⟩⟩, .regular ⟨.polynomial 19,[40, 12, 664],⟨areaIndex (0,3,4),true,(149527/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(149527/200000)⟩, ⟨areaIndex (0,1,8),true,(356077/1000000)⟩, ⟨areaIndex (0,1,4),true,(283353/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(157169/1000000)⟩, ⟨areaIndex (4,7,9),true,(139671/500000)⟩, ⟨areaIndex (1,3,7),true,(36373/125000)⟩,
   ⟨areaIndex (3,8,9),true,(377/2000)⟩, ⟨areaIndex (0,7,9),true,(40333/200000)⟩, ⟨areaIndex (0,4,7),true,(261049/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(354847/1000000)⟩, ⟨areaIndex (3,5,7),true,(210947/1000000)⟩, ⟨areaIndex (4,5,8),true,(143231/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 20,[692, 15, 10],⟨areaIndex (0,3,5),true,(460601/1000000)⟩⟩, .regular ⟨.polynomial 21,[693, 689, 4],⟨areaIndex (0,3,8),true,(343169/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[681, 677, 14],⟨areaIndex (1,4,8),true,(320811/1000000)⟩⟩, .regular ⟨.polynomial 25,[668, 666, 14],⟨areaIndex (3,4,5),true,(329231/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[669, 10, 664],⟨areaIndex (3,4,9),true,(749/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,8, true⟩,[38, 680, 693, 19, 18, 2],⟨areaIndex (4,7,8),true,(33793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[657, 671, 19, 4, 657],⟨areaIndex (0,4,8),false,(394837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[658, 672, 20, 5, 9, 653],⟨areaIndex (1,4,8),false,(375379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, true⟩,[35, 11, 696, 700, 7, 34],⟨areaIndex (0,5,7),true,(31831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[657, 667, 16, 0, 9, 5, 4],⟨areaIndex (3,4,7),true,(388459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[656, 675, 7, 19, 656],⟨areaIndex (1,3,8),false,(442983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[3, 5, 686, 690, 666, 4],⟨areaIndex (0,4,7),false,(64821/200000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(64821/200000)⟩, ⟨areaIndex (1,3,8),false,(442983/1000000)⟩, ⟨areaIndex (3,4,7),true,(388459/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(31831/200000)⟩, ⟨areaIndex (1,4,8),false,(375379/1000000)⟩, ⟨areaIndex (0,4,8),false,(394837/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(33793/250000)⟩, ⟨areaIndex (3,4,9),true,(749/2000)⟩, ⟨areaIndex (3,4,5),true,(329231/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(320811/1000000)⟩, ⟨areaIndex (0,3,8),true,(343169/1000000)⟩, ⟨areaIndex (0,3,5),true,(460601/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,3,8, true⟩,[4, 6, 687, 691, 1, 677],⟨areaIndex (3,7,8),false,(40089/200000)⟩⟩, .regular ⟨.polynomial 90,[18, 692, 3],⟨areaIndex (1,3,4),true,(772443/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[693, 689, 8],⟨areaIndex (1,4,8),true,(80293/250000)⟩⟩, .regular ⟨.polynomial 57,[707, 690, 703, 20, 2],⟨areaIndex (0,1,7),true,(44539/250000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 681, 14, 1, 5],⟨areaIndex (0,4,8),true,(323559/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 705, 682, 1, 2, 709, 5],⟨areaIndex (1,3,8),true,(364927/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 706, 693],⟨areaIndex (0,1,8),true,(91039/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(91039/250000)⟩, ⟨areaIndex (1,3,8),true,(364927/1000000)⟩, ⟨areaIndex (0,4,8),true,(323559/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(44539/250000)⟩, ⟨areaIndex (1,4,8),true,(80293/250000)⟩, ⟨areaIndex (1,3,4),true,(772443/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(40089/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(91039/250000)⟩, ⟨areaIndex (0,4,8),true,(323559/1000000)⟩, ⟨areaIndex (1,3,8),true,(364927/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage2
