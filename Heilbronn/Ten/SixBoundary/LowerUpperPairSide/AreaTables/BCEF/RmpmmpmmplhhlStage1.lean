module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((136441/1000000),(31203/100000)), ((132483/1000000),(235089/1000000)), ((673943/1000000),(813271/1000000)), ((144413/200000),(52401/62500)), ((132483/1000000),(235089/1000000)), ((144413/200000),(52401/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((604201/1000000),(170053/250000)), ((70531/200000),(422153/1000000)), ((321057/500000),(784451/1000000)), ((651263/1000000),(93177/125000)), ((183447/200000),(1)), ((680741/2000000),(91079/200000))]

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
  [⟨areaIndex (3,5,7),false,(485761/1000000)⟩, ⟨areaIndex (3,4,7),false,(485360711053/1000000000000)⟩, ⟨areaIndex (2,4,8),false,(3213255921/6250000000)⟩,
   ⟨areaIndex (2,3,7),false,(254115840657/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(52401/62500)⟩, ⟨areaIndex (2,3,4),false,(1218790199/1562500000)⟩,
   ⟨areaIndex (1,4,8),false,(10187/15625)⟩, ⟨areaIndex (1,4,7),false,(547729/1000000)⟩, ⟨areaIndex (1,3,5),false,(52401/62500)⟩,
   ⟨areaIndex (1,3,4),false,(867517/1000000)⟩, ⟨areaIndex (1,2,8),false,(15858445869/31250000000)⟩, ⟨areaIndex (1,2,4),false,(170197/250000)⟩,
   ⟨areaIndex (1,2,3),false,(8918492997/15625000000)⟩, ⟨areaIndex (0,4,9),false,(1673083616103/2000000000000)⟩, ⟨areaIndex (0,3,9),false,(996091/2000000)⟩,
   ⟨areaIndex (0,3,5),false,(28079/40000)⟩, ⟨areaIndex (0,2,8),false,(150573246529/250000000000)⟩, ⟨areaIndex (0,2,3),false,(370062234303/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(198954271383/1000000000000)⟩,
   ⟨areaIndex (4,5,7),true,(152776985413/1000000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(79571566403/250000000000)⟩,
   ⟨areaIndex (3,4,5),true,(10099/62500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(703764445131/2000000000000)⟩,
   ⟨areaIndex (2,5,8),true,(386152543961/1000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(343709801/1562500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(119697184663/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(144413/200000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(13977126703/40000000000)⟩,
   ⟨areaIndex (1,4,9),true,(341073/500000)⟩, ⟨areaIndex (1,4,5),true,(132483/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(144413/200000)⟩, ⟨areaIndex (1,3,4),true,(764911/1000000)⟩, ⟨areaIndex (1,2,9),true,(149372955407/1000000000000)⟩,
   ⟨areaIndex (1,2,4),true,(219427/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(26328921399/100000000000)⟩,
   ⟨areaIndex (0,4,9),true,(119465325693/200000000000)⟩, ⟨areaIndex (0,4,7),true,(389783456023/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(525170639307/2000000000000)⟩, ⟨areaIndex (0,2,8),true,(428982537139/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(43181554481/200000000000)⟩, ⟨areaIndex (0,2,5),true,(55268043601/200000000000)⟩, ⟨areaIndex (0,2,4),true,(2524956181/5000000000)⟩,
   ⟨areaIndex (0,2,3),true,(66389774429/125000000000)⟩, ⟨areaIndex (0,1,9),true,(304331305167/2000000000000)⟩, ⟨areaIndex (0,1,8),true,(1558158393/10000000000)⟩,
   ⟨areaIndex (0,1,7),true,(111082468003/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(132483/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(26753278049/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (485761/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (485360711053/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (3213255921/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (254115840657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (52401/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (1218790199/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (10187/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (547729/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (52401/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (867517/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (15858445869/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (170197/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (8918492997/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (1673083616103/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (996091/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (28079/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (150573246529/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (370062234303/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (198954271383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (152776985413/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (79571566403/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (10099/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,9) false true
      [((-1),[2, 13]), ((-1),[5, 12]), ((1),[2, 5])] (703764445131/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (386152543961/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (343709801/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (119697184663/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (144413/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (13977126703/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (341073/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (132483/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (144413/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (764911/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (149372955407/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (219427/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (26328921399/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (119465325693/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (389783456023/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (525170639307/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (428982537139/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (43181554481/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (55268043601/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (2524956181/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (66389774429/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (304331305167/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (1558158393/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (111082468003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (132483/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (26753278049/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 1 2 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 9 1 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 3 4 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 0 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 3 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 1 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 8 0 1 3 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 9 0 2 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 8 9 1 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,8,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 0 3 5 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 8 0 1 7 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 0 2 3 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,3,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[51, 47, 24],⟨areaIndex (0,3,5),true,(449289/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 29, 55, 35, 17],⟨areaIndex (2,3,7),true,(62459/500000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 33, 0, 34, 7],⟨areaIndex (2,5,7),true,(121317/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 32, 36, 35, 7],⟨areaIndex (2,4,9),true,(315671/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 32, 38, 35, 6],⟨areaIndex (2,3,7),true,(14719/100000)⟩⟩, .regular ⟨.polynomial 4,[41, 33, 39, 36, 8],⟨areaIndex (2,4,8),true,(4653/15625)⟩⟩,
   .regular ⟨.polynomial 5,[69, 30, 57, 48, 21],⟨areaIndex (1,3,8),true,(7751/62500)⟩⟩, .regular ⟨.polynomial 6,[64, 31, 58, 42, 22],⟨areaIndex (2,3,8),true,(6641/40000)⟩⟩,
   .regular ⟨.polynomial 7,[51, 3, 49, 44, 9],⟨areaIndex (1,2,3),true,(364943/1000000)⟩⟩, .regular ⟨.polynomial 8,[45, 33, 1, 36, 13],⟨areaIndex (3,4,8),true,(54489/500000)⟩⟩,
   .regular ⟨.polynomial 9,[45, 33, 5, 34, 10],⟨areaIndex (2,3,8),true,(8321/50000)⟩⟩, .regular ⟨.polynomial 10,[2, 57, 6, 69, 52, 63, 25],⟨areaIndex (1,2,7),true,(40537/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(40537/250000)⟩, ⟨areaIndex (2,3,8),true,(8321/50000)⟩, ⟨areaIndex (3,4,8),true,(54489/500000)⟩,
   ⟨areaIndex (1,2,3),true,(364943/1000000)⟩, ⟨areaIndex (2,3,8),true,(6641/40000)⟩, ⟨areaIndex (1,3,8),true,(7751/62500)⟩,
   ⟨areaIndex (2,4,8),true,(4653/15625)⟩, ⟨areaIndex (2,3,7),true,(14719/100000)⟩, ⟨areaIndex (2,4,9),true,(315671/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(121317/1000000)⟩, ⟨areaIndex (2,3,7),true,(62459/500000)⟩, ⟨areaIndex (0,3,5),true,(449289/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[55, 58, 38, 70, 53, 60, 19],⟨areaIndex (0,3,9),true,(7993/25000)⟩⟩, .regular ⟨.polynomial 12,[67, 6, 41, 76, 66, 54, 25],⟨areaIndex (0,7,8),true,(75839/500000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 7, 42, 57, 8, 55, 26],⟨areaIndex (4,7,8),true,(48339/250000)⟩⟩, .regular ⟨.polynomial 14,[12, 8, 43, 57, 45, 56, 27],⟨areaIndex (5,7,8),true,(8277/40000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 49, 34, 52, 36, 11, 20],⟨areaIndex (4,7,9),true,(25771/200000)⟩⟩, .regular ⟨.polynomial 16,[16, 45, 41, 71, 68, 14, 20],⟨areaIndex (0,5,8),true,(71961/250000)⟩⟩,
   .regular ⟨.polynomial 17,[45, 6, 58, 13, 60, 49, 27],⟨areaIndex (2,5,7),true,(130087/1000000)⟩⟩, .regular ⟨.polynomial 18,[62, 47, 9, 7, 12, 50, 25],⟨areaIndex (2,3,7),true,(9619/62500)⟩⟩,
   .regular ⟨.polynomial 19,[83, 48, 61, 73, 80, 9, 30],⟨areaIndex (0,3,7),true,(154267/1000000)⟩⟩, .regular ⟨.polynomial 20,[75, 43, 49, 8, 7, 54, 37],⟨areaIndex (3,7,9),true,(53063/500000)⟩⟩,
   .regular ⟨.polynomial 21,[47, 50, 18, 45, 55, 7, 27],⟨areaIndex (7,8,9),true,(93953/1000000)⟩⟩, .regular ⟨.polynomial 22,[50, 60, 63, 45, 65, 42, 32],⟨areaIndex (5,8,9),true,(17947/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(17947/125000)⟩, ⟨areaIndex (7,8,9),true,(93953/1000000)⟩, ⟨areaIndex (3,7,9),true,(53063/500000)⟩,
   ⟨areaIndex (0,3,7),true,(154267/1000000)⟩, ⟨areaIndex (2,3,7),true,(9619/62500)⟩, ⟨areaIndex (2,5,7),true,(130087/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(71961/250000)⟩, ⟨areaIndex (4,7,9),true,(25771/200000)⟩, ⟨areaIndex (5,7,8),true,(8277/40000)⟩,
   ⟨areaIndex (4,7,8),true,(48339/250000)⟩, ⟨areaIndex (0,7,8),true,(75839/500000)⟩, ⟨areaIndex (0,3,9),true,(7993/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[78, 10, 52],⟨areaIndex (0,2,8),true,(92117/200000)⟩⟩, .regular ⟨.polynomial 24,[76, 7, 49],⟨areaIndex (0,3,5),true,(118461/250000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 72, 4],⟨areaIndex (0,3,9),true,(353393/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 68, 7],⟨areaIndex (1,2,3),true,(102263/250000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 56, 13],⟨areaIndex (2,4,8),true,(94839/250000)⟩⟩, .regular ⟨.polynomial 28,[10, 57, 13],⟨areaIndex (2,5,8),true,(107503/250000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 53, 15],⟨areaIndex (3,4,7),true,(197667/500000)⟩⟩, .regular ⟨.polynomial 30,[55, 53, 7],⟨areaIndex (3,5,9),true,(41197/125000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(102263/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[49, 61, 19, 87, 6, 66, 55],⟨areaIndex (3,7,9),true,(133207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[49, 58, 16, 85, 96, 43, 74],⟨areaIndex (1,4,8),false,(602551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[50, 59, 17, 86, 95, 76, 73],⟨areaIndex (1,7,8),true,(16171/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(16171/125000)⟩, ⟨areaIndex (1,4,8),false,(602551/1000000)⟩, ⟨areaIndex (3,7,9),true,(133207/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(102263/250000)⟩, ⟨areaIndex (3,5,9),true,(41197/125000)⟩, ⟨areaIndex (3,4,7),true,(197667/500000)⟩,
   ⟨areaIndex (2,5,8),true,(107503/250000)⟩, ⟨areaIndex (2,4,8),true,(94839/250000)⟩, ⟨areaIndex (1,2,3),true,(102263/250000)⟩,
   ⟨areaIndex (0,3,9),true,(353393/1000000)⟩, ⟨areaIndex (0,3,5),true,(118461/250000)⟩, ⟨areaIndex (0,2,8),true,(92117/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[51, 60, 18, 87, 92, 41, 68],⟨areaIndex (2,4,8),false,(4773/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[52, 61, 19, 88, 89, 70, 66],⟨areaIndex (2,8,9),true,(37441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[52, 4, 84, 17, 102, 10, 82],⟨areaIndex (1,2,7),true,(169477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[52, 22, 85, 88, 97, 78],⟨areaIndex (1,7,9),true,(49637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[52, 20, 81, 1, 99, 15, 91],⟨areaIndex (0,7,8),true,(169829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,4, false⟩,[51, 69, 5, 2, 86, 4],⟨areaIndex (2,4,7),false,(11733/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[47, 11, 73, 22, 106, 105, 104],⟨areaIndex (0,1,7),true,(115219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[48, 33, 14, 32, 107, 106, 105],⟨areaIndex (0,1,8),true,(160283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[49, 34, 15, 33, 99, 18, 94],⟨areaIndex (0,5,8),true,(303833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[49, 69, 15, 34, 81, 72],⟨areaIndex (3,4,8),true,(54527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 31, 74, 77, 82, 35],⟨areaIndex (2,3,7),true,(167649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[48, 32, 70, 1, 83, 0],⟨areaIndex (2,3,8),true,(34129/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(34129/200000)⟩, ⟨areaIndex (2,3,7),true,(167649/1000000)⟩, ⟨areaIndex (3,4,8),true,(54527/500000)⟩,
   ⟨areaIndex (0,5,8),true,(303833/1000000)⟩, ⟨areaIndex (0,1,8),true,(160283/1000000)⟩, ⟨areaIndex (0,1,7),true,(115219/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(11733/62500)⟩, ⟨areaIndex (0,7,8),true,(169829/1000000)⟩, ⟨areaIndex (1,7,9),true,(49637/500000)⟩,
   ⟨areaIndex (1,2,7),true,(169477/1000000)⟩, ⟨areaIndex (2,8,9),true,(37441/250000)⟩, ⟨areaIndex (2,4,8),false,(4773/10000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[48, 32, 71, 72, 53, 80, 6],⟨areaIndex (2,4,8),false,(475177/1000000)⟩⟩, .regular ⟨.polynomial 32,[103, 8, 77],⟨areaIndex (0,2,8),true,(29921/62500)⟩⟩,
   .regular ⟨.polynomial 0,[101, 5, 74],⟨areaIndex (0,3,5),true,(489833/1000000)⟩⟩, .regular ⟨.polynomial 33,[30, 97, 17],⟨areaIndex (0,3,9),true,(190237/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 93, 5],⟨areaIndex (1,2,3),true,(215063/500000)⟩⟩, .regular ⟨.polynomial 35,[14, 17, 81],⟨areaIndex (1,2,8),true,(78369/200000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 14, 31],⟨areaIndex (1,8,9),true,(64519/200000)⟩⟩, .regular ⟨.polynomial 2,[90, 86, 8, 87, 60],⟨areaIndex (2,5,7),true,(16671/125000)⟩⟩,
   .regular ⟨.polynomial 4,[92, 84, 8, 87, 7],⟨areaIndex (2,3,7),true,(6769/40000)⟩⟩, .regular ⟨.polynomial 37,[108, 25, 5, 81, 72],⟨areaIndex (3,8,9),true,(94069/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[94, 82, 10, 85, 62],⟨areaIndex (3,4,8),true,(27467/250000)⟩⟩, .regular ⟨.polynomial 38,[95, 82, 2, 0, 60],⟨areaIndex (2,3,8),true,(171283/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(171283/1000000)⟩, ⟨areaIndex (3,4,8),true,(27467/250000)⟩, ⟨areaIndex (3,8,9),true,(94069/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6769/40000)⟩, ⟨areaIndex (2,5,7),true,(16671/125000)⟩, ⟨areaIndex (1,8,9),true,(64519/200000)⟩,
   ⟨areaIndex (1,2,8),true,(78369/200000)⟩, ⟨areaIndex (1,2,3),true,(215063/500000)⟩, ⟨areaIndex (0,3,9),true,(190237/500000)⟩,
   ⟨areaIndex (0,3,5),true,(489833/1000000)⟩, ⟨areaIndex (0,2,8),true,(29921/62500)⟩, ⟨areaIndex (2,4,8),false,(475177/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[121, 95, 9, 27, 68],⟨areaIndex (0,2,5),true,(79769/250000)⟩⟩, .regular ⟨.polynomial 10,[8, 107, 4, 119, 102, 113, 75],⟨areaIndex (1,2,7),true,(45263/250000)⟩⟩,
   .regular ⟨.polynomial 13,[93, 55, 90, 105, 33, 103, 74],⟨areaIndex (4,7,8),true,(103323/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 56, 91, 105, 33, 104, 75],⟨areaIndex (5,7,8),true,(216689/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 35, 88, 120, 115, 96, 69],⟨areaIndex (0,5,8),true,(324659/1000000)⟩⟩, .regular ⟨.polynomial 17,[92, 3, 105, 8, 107, 96, 74],⟨areaIndex (2,5,7),true,(136973/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 94, 7, 4, 59, 97, 31],⟨areaIndex (2,3,7),true,(170213/1000000)⟩⟩, .regular ⟨.polynomial 19,[130, 95, 108, 17, 24, 7, 77],⟨areaIndex (0,3,7),true,(82923/500000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 30, 114, 14, 126, 96, 84],⟨areaIndex (1,7,9),true,(2253/20000)⟩⟩, .regular ⟨.polynomial 42,[102, 28, 17, 97, 121, 92, 86],⟨areaIndex (7,8,9),true,(102143/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[97, 15, 110, 12, 112, 89, 79],⟨areaIndex (5,8,9),true,(151859/1000000)⟩⟩, .regular ⟨.polynomial 24,[122, 6, 95],⟨areaIndex (0,3,5),true,(510659/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(510659/1000000)⟩, ⟨areaIndex (5,8,9),true,(151859/1000000)⟩, ⟨areaIndex (7,8,9),true,(102143/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(2253/20000)⟩, ⟨areaIndex (0,3,7),true,(82923/500000)⟩, ⟨areaIndex (2,3,7),true,(170213/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(136973/1000000)⟩, ⟨areaIndex (0,5,8),true,(324659/1000000)⟩, ⟨areaIndex (5,7,8),true,(216689/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(103323/500000)⟩, ⟨areaIndex (1,2,7),true,(45263/250000)⟩, ⟨areaIndex (0,2,5),true,(79769/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[4, 118, 38],⟨areaIndex (0,3,9),true,(392053/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 114, 6],⟨areaIndex (1,2,3),true,(88853/200000)⟩⟩,
   .regular ⟨.polynomial 27,[105, 102, 11],⟨areaIndex (2,4,8),true,(196323/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 103, 11],⟨areaIndex (2,5,8),true,(223331/500000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 99, 13],⟨areaIndex (3,4,7),true,(204757/500000)⟩⟩, .regular ⟨.polynomial 30,[101, 19, 6],⟨areaIndex (3,5,9),true,(21183/62500)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(88853/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[95, 107, 38, 133, 6, 112, 21],⟨areaIndex (3,7,9),true,(139559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[95, 104, 15, 131, 37, 121, 118],⟨areaIndex (1,7,8),true,(32479/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[96, 105, 16, 132, 8, 3],⟨areaIndex (3,8,9),true,(48421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[94, 15, 123, 20, 38, 32, 133],⟨areaIndex (0,7,8),true,(175913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[95, 16, 124, 21, 123, 115, 110],⟨areaIndex (4,5,7),true,(155969/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(155969/1000000)⟩, ⟨areaIndex (0,7,8),true,(175913/1000000)⟩, ⟨areaIndex (3,8,9),true,(48421/500000)⟩,
   ⟨areaIndex (1,7,8),true,(32479/250000)⟩, ⟨areaIndex (3,7,9),true,(139559/1000000)⟩, ⟨areaIndex (1,2,5),true,(88853/200000)⟩,
   ⟨areaIndex (3,5,9),true,(21183/62500)⟩, ⟨areaIndex (3,4,7),true,(204757/500000)⟩, ⟨areaIndex (2,5,8),true,(223331/500000)⟩,
   ⟨areaIndex (2,4,8),true,(196323/500000)⟩, ⟨areaIndex (1,2,3),true,(88853/200000)⟩, ⟨areaIndex (0,3,9),true,(392053/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[89, 7, 115, 17, 148, 147, 146],⟨areaIndex (0,1,7),true,(23209/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[90, 8, 116, 18, 6, 127, 125],⟨areaIndex (1,5,7),true,(183231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[91, 27, 11, 26, 150, 149, 148],⟨areaIndex (0,1,8),true,(162591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[92, 28, 12, 27, 26, 15, 137],⟨areaIndex (0,5,8),true,(167541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[92, 112, 12, 28, 124, 115],⟨areaIndex (3,4,8),true,(109991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[90, 26, 112, 0, 125, 22],⟨areaIndex (2,3,8),true,(3431/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[90, 26, 113, 114, 91, 6],⟨areaIndex (4,7,8),false,(134827/500000)⟩⟩, .regular ⟨.polynomial 32,[145, 8, 119],⟨areaIndex (0,2,8),true,(24241/50000)⟩⟩,
   .regular ⟨.polynomial 0,[143, 4, 116],⟨areaIndex (0,3,5),true,(260541/500000)⟩⟩, .regular ⟨.polynomial 33,[25, 139, 13],⟨areaIndex (0,3,9),true,(79681/200000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 13, 122],⟨areaIndex (1,2,8),true,(6312/15625)⟩⟩, .regular ⟨.polynomial 36,[14, 26, 25],⟨areaIndex (1,8,9),true,(344709/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(344709/1000000)⟩, ⟨areaIndex (1,2,8),true,(6312/15625)⟩, ⟨areaIndex (0,3,9),true,(79681/200000)⟩,
   ⟨areaIndex (0,3,5),true,(260541/500000)⟩, ⟨areaIndex (0,2,8),true,(24241/50000)⟩, ⟨areaIndex (4,7,8),false,(134827/500000)⟩,
   ⟨areaIndex (2,3,8),true,(3431/20000)⟩, ⟨areaIndex (3,4,8),true,(109991/1000000)⟩, ⟨areaIndex (0,5,8),true,(167541/500000)⟩,
   ⟨areaIndex (0,1,8),true,(162591/1000000)⟩, ⟨areaIndex (1,5,7),true,(183231/500000)⟩, ⟨areaIndex (0,1,7),true,(23209/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 43,[7, 119, 33],⟨areaIndex (3,4,7),true,(409637/1000000)⟩⟩, .regular ⟨.polynomial 44,[121, 15, 26],⟨areaIndex (3,5,9),true,(341701/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[149, 0, 4, 122, 113],⟨areaIndex (3,8,9),true,(98051/1000000)⟩⟩, .regular ⟨.polynomial 8,[135, 123, 9, 126, 103],⟨areaIndex (3,4,8),true,(55021/500000)⟩⟩,
   .regular ⟨.polynomial 39,[161, 135, 7, 21, 108],⟨areaIndex (0,2,5),true,(22263/62500)⟩⟩, .regular ⟨.polynomial 45,[132, 124, 129, 4, 10],⟨areaIndex (2,3,7),true,(21669/125000)⟩⟩,
   .regular ⟨.polynomial 46,[27, 125, 130, 2, 11],⟨areaIndex (2,3,8),true,(17337/100000)⟩⟩, .regular ⟨.polynomial 10,[29, 149, 1, 161, 144, 155, 117],⟨areaIndex (1,2,7),true,(184953/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[135, 97, 132, 147, 29, 145, 116],⟨areaIndex (4,7,8),true,(208811/1000000)⟩⟩, .regular ⟨.polynomial 14,[39, 98, 133, 147, 29, 146, 117],⟨areaIndex (5,7,8),true,(44037/200000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 31, 130, 162, 157, 138, 111],⟨areaIndex (0,5,8),true,(69747/200000)⟩⟩, .regular ⟨.polynomial 17,[134, 3, 147, 5, 149, 138, 116],⟨areaIndex (2,5,7),true,(13833/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(13833/100000)⟩, ⟨areaIndex (0,5,8),true,(69747/200000)⟩, ⟨areaIndex (5,7,8),true,(44037/200000)⟩,
   ⟨areaIndex (4,7,8),true,(208811/1000000)⟩, ⟨areaIndex (1,2,7),true,(184953/1000000)⟩, ⟨areaIndex (2,3,8),true,(17337/100000)⟩,
   ⟨areaIndex (2,3,7),true,(21669/125000)⟩, ⟨areaIndex (0,2,5),true,(22263/62500)⟩, ⟨areaIndex (3,4,8),true,(55021/500000)⟩,
   ⟨areaIndex (3,8,9),true,(98051/1000000)⟩, ⟨areaIndex (3,5,9),true,(341701/1000000)⟩, ⟨areaIndex (3,4,7),true,(409637/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[171, 136, 149, 16, 23, 5, 118],⟨areaIndex (0,3,7),true,(167717/1000000)⟩⟩, .regular ⟨.polynomial 41,[24, 71, 155, 14, 167, 137, 125],⟨areaIndex (1,7,9),true,(114727/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[143, 27, 16, 138, 162, 133, 127],⟨areaIndex (7,8,9),true,(2629/25000)⟩⟩, .regular ⟨.polynomial 22,[138, 15, 151, 12, 153, 130, 120],⟨areaIndex (5,8,9),true,(78293/500000)⟩⟩,
   .regular ⟨.polynomial 24,[163, 5, 136],⟨areaIndex (0,3,5),true,(106947/200000)⟩⟩, .regular ⟨.polynomial 25,[4, 159, 33],⟨areaIndex (0,3,9),true,(100069/250000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 155, 12],⟨areaIndex (1,2,3),true,(90261/200000)⟩⟩, .regular ⟨.polynomial 27,[146, 143, 10],⟨areaIndex (2,4,8),true,(394811/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 144, 10],⟨areaIndex (2,5,8),true,(90303/200000)⟩⟩, .regular ⟨.polynomial 29,[17, 140, 12],⟨areaIndex (3,4,7),true,(411853/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[142, 19, 6],⟨areaIndex (3,5,9),true,(347637/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(90261/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(90261/200000)⟩, ⟨areaIndex (3,5,9),true,(347637/1000000)⟩, ⟨areaIndex (3,4,7),true,(411853/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(90303/200000)⟩, ⟨areaIndex (2,4,8),true,(394811/1000000)⟩, ⟨areaIndex (1,2,3),true,(90261/200000)⟩,
   ⟨areaIndex (0,3,9),true,(100069/250000)⟩, ⟨areaIndex (0,3,5),true,(106947/200000)⟩, ⟨areaIndex (5,8,9),true,(78293/500000)⟩,
   ⟨areaIndex (7,8,9),true,(2629/25000)⟩, ⟨areaIndex (1,7,9),true,(114727/1000000)⟩, ⟨areaIndex (0,3,7),true,(167717/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[136, 148, 37, 174, 6, 153, 21],⟨areaIndex (3,7,9),true,(142257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[136, 145, 14, 172, 36, 162, 35],⟨areaIndex (1,7,8),true,(66141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[137, 146, 15, 173, 8, 3],⟨areaIndex (3,8,9),true,(49543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[135, 21, 164, 19, 36, 31, 174],⟨areaIndex (0,7,8),true,(22247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[136, 22, 165, 20, 164, 156, 151],⟨areaIndex (4,5,7),true,(156167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[130, 7, 156, 23, 189, 188, 187],⟨areaIndex (0,1,7),true,(29051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[131, 8, 157, 24, 6, 168, 166],⟨areaIndex (1,5,7),true,(185557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[132, 27, 11, 24, 191, 190, 189],⟨areaIndex (0,1,8),true,(163033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[133, 28, 12, 25, 27, 15, 178],⟨areaIndex (0,5,8),true,(88429/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[133, 153, 12, 26, 165, 156],⟨areaIndex (3,4,8),true,(110393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[130, 24, 153, 154, 131, 5],⟨areaIndex (4,7,8),false,(16851/62500)⟩⟩, .regular ⟨.polynomial 32,[185, 7, 159],⟨areaIndex (0,2,8),true,(486883/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(486883/1000000)⟩, ⟨areaIndex (4,7,8),false,(16851/62500)⟩, ⟨areaIndex (3,4,8),true,(110393/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(88429/250000)⟩, ⟨areaIndex (0,1,8),true,(163033/1000000)⟩, ⟨areaIndex (1,5,7),true,(185557/500000)⟩,
   ⟨areaIndex (0,1,7),true,(29051/250000)⟩, ⟨areaIndex (4,5,7),true,(156167/1000000)⟩, ⟨areaIndex (0,7,8),true,(22247/125000)⟩,
   ⟨areaIndex (3,8,9),true,(49543/500000)⟩, ⟨areaIndex (1,7,8),true,(66141/500000)⟩, ⟨areaIndex (3,7,9),true,(142257/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 0,[183, 3, 156],⟨areaIndex (0,3,5),true,(134929/250000)⟩⟩, .regular ⟨.polynomial 33,[24, 179, 12],⟨areaIndex (0,3,9),true,(201487/500000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 12, 162],⟨areaIndex (1,2,8),true,(82047/200000)⟩⟩, .regular ⟨.polynomial 36,[13, 25, 24],⟨areaIndex (1,8,9),true,(352169/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 159, 31],⟨areaIndex (3,4,7),true,(103051/250000)⟩⟩, .regular ⟨.polynomial 44,[161, 14, 25],⟨areaIndex (3,5,9),true,(5448/15625)⟩⟩,
   .regular ⟨.polynomial 37,[189, 0, 4, 162, 153],⟨areaIndex (3,8,9),true,(4979/50000)⟩⟩, .regular ⟨.polynomial 39,[200, 174, 6, 19, 147],⟨areaIndex (0,2,5),true,(370613/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[171, 163, 168, 3, 9],⟨areaIndex (2,3,7),true,(87131/500000)⟩⟩, .regular ⟨.polynomial 46,[25, 164, 169, 11, 10],⟨areaIndex (2,3,8),true,(87131/500000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 188, 1, 200, 183, 194, 156],⟨areaIndex (1,2,7),true,(93273/500000)⟩⟩, .regular ⟨.polynomial 13,[174, 136, 171, 186, 27, 184, 155],⟨areaIndex (4,7,8),true,(52291/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(52291/250000)⟩, ⟨areaIndex (1,2,7),true,(93273/500000)⟩, ⟨areaIndex (2,3,8),true,(87131/500000)⟩,
   ⟨areaIndex (2,3,7),true,(87131/500000)⟩, ⟨areaIndex (0,2,5),true,(370613/1000000)⟩, ⟨areaIndex (3,8,9),true,(4979/50000)⟩,
   ⟨areaIndex (3,5,9),true,(5448/15625)⟩, ⟨areaIndex (3,4,7),true,(103051/250000)⟩, ⟨areaIndex (1,8,9),true,(352169/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(82047/200000)⟩, ⟨areaIndex (0,3,9),true,(201487/500000)⟩, ⟨areaIndex (0,3,5),true,(134929/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[36, 137, 172, 186, 27, 185, 156],⟨areaIndex (5,7,8),true,(221271/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 29, 169, 201, 196, 177, 150],⟨areaIndex (0,5,8),true,(359613/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[173, 3, 186, 5, 188, 177, 155],⟨areaIndex (2,5,7),true,(27753/200000)⟩⟩, .regular ⟨.polynomial 19,[210, 175, 188, 15, 21, 5, 157],⟨areaIndex (0,3,7),true,(168353/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 110, 194, 13, 206, 176, 164],⟨areaIndex (1,7,9),true,(23147/200000)⟩⟩, .regular ⟨.polynomial 42,[182, 25, 15, 177, 201, 172, 166],⟨areaIndex (7,8,9),true,(52997/500000)⟩⟩,
   .regular ⟨.polynomial 22,[177, 14, 190, 11, 192, 169, 159],⟨areaIndex (5,8,9),true,(158209/1000000)⟩⟩, .regular ⟨.polynomial 24,[202, 5, 175],⟨areaIndex (0,3,5),true,(545613/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 198, 31],⟨areaIndex (0,3,9),true,(40361/100000)⟩⟩, .regular ⟨.polynomial 26,[10, 194, 12],⟨areaIndex (1,2,3),true,(28363/62500)⟩⟩,
   .regular ⟨.polynomial 27,[185, 182, 10],⟨areaIndex (2,4,8),true,(98791/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 183, 10],⟨areaIndex (2,5,8),true,(113259/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(113259/250000)⟩, ⟨areaIndex (2,4,8),true,(98791/250000)⟩, ⟨areaIndex (1,2,3),true,(28363/62500)⟩,
   ⟨areaIndex (0,3,9),true,(40361/100000)⟩, ⟨areaIndex (0,3,5),true,(545613/1000000)⟩, ⟨areaIndex (5,8,9),true,(158209/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(52997/500000)⟩, ⟨areaIndex (1,7,9),true,(23147/200000)⟩, ⟨areaIndex (0,3,7),true,(168353/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(27753/200000)⟩, ⟨areaIndex (0,5,8),true,(359613/1000000)⟩, ⟨areaIndex (5,7,8),true,(221271/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[26, 179, 12],⟨areaIndex (3,4,7),true,(412557/1000000)⟩⟩, .regular ⟨.polynomial 30,[181, 18, 6],⟨areaIndex (3,5,9),true,(350789/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(28363/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[175, 187, 35, 213, 6, 192, 20],⟨areaIndex (3,7,9),true,(3583/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[175, 184, 14, 211, 34, 201, 33],⟨areaIndex (1,7,8),true,(132919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[176, 185, 15, 212, 8, 3],⟨areaIndex (3,8,9),true,(19989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[174, 21, 203, 19, 34, 30, 213],⟨areaIndex (0,7,8),true,(89279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[175, 22, 204, 20, 203, 195, 190],⟨areaIndex (4,5,7),true,(156249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[169, 7, 195, 23, 228, 227, 226],⟨areaIndex (0,1,7),true,(93/800)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[170, 8, 196, 24, 6, 207, 205],⟨areaIndex (1,5,7),true,(186363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[171, 36, 11, 24, 230, 229, 228],⟨areaIndex (0,1,8),true,(163133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[172, 37, 12, 25, 27, 15, 217],⟨areaIndex (0,5,8),true,(22599/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(22599/62500)⟩, ⟨areaIndex (0,1,8),true,(163133/1000000)⟩, ⟨areaIndex (1,5,7),true,(186363/500000)⟩,
   ⟨areaIndex (0,1,7),true,(93/800)⟩, ⟨areaIndex (4,5,7),true,(156249/1000000)⟩, ⟨areaIndex (0,7,8),true,(89279/500000)⟩,
   ⟨areaIndex (3,8,9),true,(19989/200000)⟩, ⟨areaIndex (1,7,8),true,(132919/1000000)⟩, ⟨areaIndex (3,7,9),true,(3583/25000)⟩,
   ⟨areaIndex (1,2,5),true,(28363/62500)⟩, ⟨areaIndex (3,5,9),true,(350789/1000000)⟩, ⟨areaIndex (3,4,7),true,(412557/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[172, 192, 12, 26, 204, 195],⟨areaIndex (3,4,8),true,(22113/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[169, 24, 192, 193, 170, 5],⟨areaIndex (4,7,8),false,(337/1250)⟩⟩,
   .regular ⟨.polynomial 32,[224, 7, 198],⟨areaIndex (0,2,8),true,(97493/200000)⟩⟩, .regular ⟨.polynomial 0,[222, 3, 195],⟨areaIndex (0,3,5),true,(8556/15625)⟩⟩,
   .regular ⟨.polynomial 33,[24, 218, 12],⟨areaIndex (0,3,9),true,(404673/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 12, 201],⟨areaIndex (1,2,8),true,(82493/200000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 25, 24],⟨areaIndex (1,8,9),true,(44331/125000)⟩⟩, .regular ⟨.polynomial 43,[6, 198, 31],⟨areaIndex (3,4,7),true,(412729/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[200, 14, 25],⟨areaIndex (3,5,9),true,(175577/500000)⟩⟩, .regular ⟨.polynomial 37,[228, 0, 4, 201, 192],⟨areaIndex (3,8,9),true,(50067/500000)⟩⟩,
   .regular ⟨.polynomial 39,[239, 213, 6, 19, 186],⟨areaIndex (0,2,5),true,(376483/1000000)⟩⟩, .regular ⟨.polynomial 45,[210, 202, 207, 3, 9],⟨areaIndex (2,3,7),true,(174453/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(174453/1000000)⟩, ⟨areaIndex (0,2,5),true,(376483/1000000)⟩, ⟨areaIndex (3,8,9),true,(50067/500000)⟩,
   ⟨areaIndex (3,5,9),true,(175577/500000)⟩, ⟨areaIndex (3,4,7),true,(412729/1000000)⟩, ⟨areaIndex (1,8,9),true,(44331/125000)⟩,
   ⟨areaIndex (1,2,8),true,(82493/200000)⟩, ⟨areaIndex (0,3,9),true,(404673/1000000)⟩, ⟨areaIndex (0,3,5),true,(8556/15625)⟩,
   ⟨areaIndex (0,2,8),true,(97493/200000)⟩, ⟨areaIndex (4,7,8),false,(337/1250)⟩, ⟨areaIndex (3,4,8),true,(22113/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[25, 203, 208, 11, 10],⟨areaIndex (2,3,8),true,(174453/1000000)⟩⟩, .regular ⟨.polynomial 10,[27, 227, 1, 239, 222, 233, 195],⟨areaIndex (1,2,7),true,(187071/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[213, 175, 210, 225, 27, 223, 194],⟨areaIndex (4,7,8),true,(209221/1000000)⟩⟩, .regular ⟨.polynomial 14,[36, 176, 211, 225, 27, 224, 195],⟨areaIndex (5,7,8),true,(221613/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 29, 208, 240, 235, 216, 189],⟨areaIndex (0,5,8),true,(363843/1000000)⟩⟩, .regular ⟨.polynomial 17,[212, 3, 225, 5, 227, 216, 194],⟨areaIndex (2,5,7),true,(34723/250000)⟩⟩,
   .regular ⟨.polynomial 19,[249, 214, 227, 15, 21, 5, 196],⟨areaIndex (0,3,7),true,(168519/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 149, 233, 13, 245, 215, 203],⟨areaIndex (1,7,9),true,(11609/100000)⟩⟩,
   .regular ⟨.polynomial 42,[221, 25, 15, 216, 240, 211, 205],⟨areaIndex (7,8,9),true,(2657/25000)⟩⟩, .regular ⟨.polynomial 22,[216, 14, 229, 11, 231, 208, 198],⟨areaIndex (5,8,9),true,(39689/250000)⟩⟩,
   .regular ⟨.polynomial 24,[241, 5, 214],⟨areaIndex (0,3,5),true,(549843/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 237, 31],⟨areaIndex (0,3,9),true,(404839/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(404839/1000000)⟩, ⟨areaIndex (0,3,5),true,(549843/1000000)⟩, ⟨areaIndex (5,8,9),true,(39689/250000)⟩,
   ⟨areaIndex (7,8,9),true,(2657/25000)⟩, ⟨areaIndex (1,7,9),true,(11609/100000)⟩, ⟨areaIndex (0,3,7),true,(168519/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(34723/250000)⟩, ⟨areaIndex (0,5,8),true,(363843/1000000)⟩, ⟨areaIndex (5,7,8),true,(221613/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(209221/1000000)⟩, ⟨areaIndex (1,2,7),true,(187071/1000000)⟩, ⟨areaIndex (2,3,8),true,(174453/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[10, 233, 12],⟨areaIndex (1,2,3),true,(113631/250000)⟩⟩, .regular ⟨.polynomial 27,[224, 221, 10],⟨areaIndex (2,4,8),true,(395221/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 222, 10],⟨areaIndex (2,5,8),true,(90701/200000)⟩⟩, .regular ⟨.polynomial 29,[26, 218, 12],⟨areaIndex (3,4,7),true,(206393/500000)⟩⟩,
   .regular ⟨.polynomial 30,[220, 18, 6],⟨areaIndex (3,5,9),true,(35189/100000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(113631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[214, 226, 35, 252, 6, 231, 20],⟨areaIndex (3,7,9),true,(35927/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[214, 223, 14, 250, 34, 240, 33],⟨areaIndex (1,7,8),true,(133139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[215, 224, 15, 251, 8, 3],⟨areaIndex (3,8,9),true,(100253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[213, 21, 242, 19, 34, 30, 252],⟨areaIndex (0,7,8),true,(178707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[214, 22, 243, 20, 242, 234, 229],⟨areaIndex (4,5,7),true,(6251/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[208, 7, 234, 23, 267, 266, 265],⟨areaIndex (0,1,7),true,(116259/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116259/1000000)⟩, ⟨areaIndex (4,5,7),true,(6251/40000)⟩, ⟨areaIndex (0,7,8),true,(178707/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(100253/1000000)⟩, ⟨areaIndex (1,7,8),true,(133139/1000000)⟩, ⟨areaIndex (3,7,9),true,(35927/250000)⟩,
   ⟨areaIndex (1,2,5),true,(113631/250000)⟩, ⟨areaIndex (3,5,9),true,(35189/100000)⟩, ⟨areaIndex (3,4,7),true,(206393/500000)⟩,
   ⟨areaIndex (2,5,8),true,(90701/200000)⟩, ⟨areaIndex (2,4,8),true,(395221/1000000)⟩, ⟨areaIndex (1,2,3),true,(113631/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[209, 8, 235, 24, 6, 246, 244],⟨areaIndex (1,5,7),true,(373199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[210, 36, 11, 24, 269, 268, 267],⟨areaIndex (0,1,8),true,(163151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[211, 37, 12, 25, 27, 15, 256],⟨areaIndex (0,5,8),true,(182327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[211, 231, 12, 26, 243, 234],⟨areaIndex (3,4,8),true,(55301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[208, 24, 231, 232, 209, 5],⟨areaIndex (4,7,8),false,(53919/200000)⟩⟩, .regular ⟨.polynomial 32,[263, 7, 237],⟨areaIndex (0,2,8),true,(243807/500000)⟩⟩,
   .regular ⟨.polynomial 0,[261, 3, 234],⟨areaIndex (0,3,5),true,(275327/500000)⟩⟩, .regular ⟨.polynomial 33,[24, 257, 12],⟨areaIndex (0,3,9),true,(405227/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 12, 240],⟨areaIndex (1,2,8),true,(41321/100000)⟩⟩, .regular ⟨.polynomial 36,[13, 25, 24],⟨areaIndex (1,8,9),true,(355509/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 237, 31],⟨areaIndex (3,4,7),true,(412823/1000000)⟩⟩, .regular ⟨.polynomial 44,[239, 14, 25],⟨areaIndex (3,5,9),true,(352009/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(352009/1000000)⟩, ⟨areaIndex (3,4,7),true,(412823/1000000)⟩, ⟨areaIndex (1,8,9),true,(355509/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(41321/100000)⟩, ⟨areaIndex (0,3,9),true,(405227/1000000)⟩, ⟨areaIndex (0,3,5),true,(275327/500000)⟩,
   ⟨areaIndex (0,2,8),true,(243807/500000)⟩, ⟨areaIndex (4,7,8),false,(53919/200000)⟩, ⟨areaIndex (3,4,8),true,(55301/500000)⟩,
   ⟨areaIndex (0,5,8),true,(182327/500000)⟩, ⟨areaIndex (0,1,8),true,(163151/1000000)⟩, ⟨areaIndex (1,5,7),true,(373199/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[267, 0, 4, 240, 231],⟨areaIndex (3,8,9),true,(100321/1000000)⟩⟩, .regular ⟨.polynomial 39,[278, 252, 6, 19, 225],⟨areaIndex (0,2,5),true,(75723/200000)⟩⟩,
   .regular ⟨.polynomial 45,[249, 241, 246, 3, 9],⟨areaIndex (2,3,7),true,(174489/1000000)⟩⟩, .regular ⟨.polynomial 46,[25, 242, 247, 11, 10],⟨areaIndex (2,3,8),true,(174489/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 266, 1, 278, 261, 272, 234],⟨areaIndex (1,2,7),true,(11701/62500)⟩⟩, .regular ⟨.polynomial 13,[252, 214, 249, 264, 27, 262, 233],⟨areaIndex (4,7,8),true,(209231/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 215, 250, 264, 27, 263, 234],⟨areaIndex (5,7,8),true,(221717/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 29, 247, 279, 274, 255, 228],⟨areaIndex (0,5,8),true,(182719/500000)⟩⟩,
   .regular ⟨.polynomial 17,[251, 3, 264, 5, 266, 255, 233],⟨areaIndex (2,5,7),true,(5557/40000)⟩⟩, .regular ⟨.polynomial 19,[288, 253, 266, 15, 21, 5, 235],⟨areaIndex (0,3,7),true,(84279/500000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 188, 272, 13, 284, 254, 242],⟨areaIndex (1,7,9),true,(7263/62500)⟩⟩, .regular ⟨.polynomial 42,[260, 25, 15, 255, 279, 250, 244],⟨areaIndex (7,8,9),true,(1662/15625)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1662/15625)⟩, ⟨areaIndex (1,7,9),true,(7263/62500)⟩, ⟨areaIndex (0,3,7),true,(84279/500000)⟩,
   ⟨areaIndex (2,5,7),true,(5557/40000)⟩, ⟨areaIndex (0,5,8),true,(182719/500000)⟩, ⟨areaIndex (5,7,8),true,(221717/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(209231/1000000)⟩, ⟨areaIndex (1,2,7),true,(11701/62500)⟩, ⟨areaIndex (2,3,8),true,(174489/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(174489/1000000)⟩, ⟨areaIndex (0,2,5),true,(75723/200000)⟩, ⟨areaIndex (3,8,9),true,(100321/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[255, 14, 268, 11, 270, 247, 237],⟨areaIndex (5,8,9),true,(4967/31250)⟩⟩, .regular ⟨.polynomial 24,[280, 5, 253],⟨areaIndex (0,3,5),true,(275719/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 276, 31],⟨areaIndex (0,3,9),true,(202633/500000)⟩⟩, .regular ⟨.polynomial 26,[10, 272, 12],⟨areaIndex (1,2,3),true,(90941/200000)⟩⟩,
   .regular ⟨.polynomial 27,[263, 260, 10],⟨areaIndex (2,4,8),true,(395231/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 261, 10],⟨areaIndex (2,5,8),true,(226821/500000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 257, 12],⟨areaIndex (3,4,7),true,(412833/1000000)⟩⟩, .regular ⟨.polynomial 30,[259, 18, 6],⟨areaIndex (3,5,9),true,(70453/200000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(90941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[253, 265, 35, 291, 6, 270, 20],⟨areaIndex (3,7,9),true,(143841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[253, 262, 14, 289, 34, 279, 33],⟨areaIndex (1,7,8),true,(133203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[254, 263, 15, 290, 8, 3],⟨areaIndex (3,8,9),true,(2509/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(2509/25000)⟩, ⟨areaIndex (1,7,8),true,(133203/1000000)⟩, ⟨areaIndex (3,7,9),true,(143841/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(90941/200000)⟩, ⟨areaIndex (3,5,9),true,(70453/200000)⟩, ⟨areaIndex (3,4,7),true,(412833/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(226821/500000)⟩, ⟨areaIndex (2,4,8),true,(395231/1000000)⟩, ⟨areaIndex (1,2,3),true,(90941/200000)⟩,
   ⟨areaIndex (0,3,9),true,(202633/500000)⟩, ⟨areaIndex (0,3,5),true,(275719/500000)⟩, ⟨areaIndex (5,8,9),true,(4967/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[252, 21, 281, 19, 34, 30, 291],⟨areaIndex (0,7,8),true,(178741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[253, 22, 282, 20, 281, 273, 268],⟨areaIndex (4,5,7),true,(156283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[247, 7, 273, 23, 306, 305, 304],⟨areaIndex (0,1,7),true,(116261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[248, 8, 274, 24, 6, 285, 283],⟨areaIndex (1,5,7),true,(186657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[249, 36, 11, 24, 308, 307, 306],⟨areaIndex (0,1,8),true,(81577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[250, 37, 12, 25, 27, 15, 295],⟨areaIndex (0,5,8),true,(365783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[250, 270, 12, 26, 282, 273],⟨areaIndex (3,4,8),true,(110609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[247, 24, 270, 271, 248, 5],⟨areaIndex (4,7,8),false,(134797/500000)⟩⟩,
   .regular ⟨.polynomial 32,[302, 7, 276],⟨areaIndex (0,2,8),true,(15239/31250)⟩⟩, .regular ⟨.polynomial 0,[300, 3, 273],⟨areaIndex (0,3,5),true,(551783/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 296, 12],⟨areaIndex (0,3,9),true,(405399/1000000)⟩⟩, .regular ⟨.polynomial 35,[30, 12, 279],⟨areaIndex (1,2,8),true,(413419/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(413419/1000000)⟩, ⟨areaIndex (0,3,9),true,(405399/1000000)⟩, ⟨areaIndex (0,3,5),true,(551783/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(15239/31250)⟩, ⟨areaIndex (4,7,8),false,(134797/500000)⟩, ⟨areaIndex (3,4,8),true,(110609/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(365783/1000000)⟩, ⟨areaIndex (0,1,8),true,(81577/500000)⟩, ⟨areaIndex (1,5,7),true,(186657/500000)⟩,
   ⟨areaIndex (0,1,7),true,(116261/1000000)⟩, ⟨areaIndex (4,5,7),true,(156283/1000000)⟩, ⟨areaIndex (0,7,8),true,(178741/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[13, 25, 24],⟨areaIndex (1,8,9),true,(355779/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 276, 31],⟨areaIndex (3,4,7),true,(10321/25000)⟩⟩,
   .regular ⟨.polynomial 44,[278, 14, 25],⟨areaIndex (3,5,9),true,(22019/62500)⟩⟩, .regular ⟨.polynomial 37,[306, 0, 4, 279, 270],⟨areaIndex (3,8,9),true,(100383/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[317, 291, 6, 19, 264],⟨areaIndex (0,2,5),true,(189673/500000)⟩⟩, .regular ⟨.polynomial 45,[288, 280, 285, 3, 9],⟨areaIndex (2,3,7),true,(5453/31250)⟩⟩,
   .regular ⟨.polynomial 46,[25, 281, 286, 11, 10],⟨areaIndex (2,3,8),true,(5453/31250)⟩⟩, .regular ⟨.polynomial 10,[27, 305, 1, 317, 300, 311, 273],⟨areaIndex (1,2,7),true,(46813/250000)⟩⟩,
   .regular ⟨.polynomial 13,[291, 253, 288, 303, 27, 301, 272],⟨areaIndex (4,7,8),true,(13077/62500)⟩⟩, .regular ⟨.polynomial 14,[36, 254, 289, 303, 27, 302, 273],⟨areaIndex (5,7,8),true,(221747/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 29, 286, 318, 313, 294, 267],⟨areaIndex (0,5,8),true,(183009/500000)⟩⟩, .regular ⟨.polynomial 17,[290, 3, 303, 5, 305, 294, 272],⟨areaIndex (2,5,7),true,(34733/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(34733/250000)⟩, ⟨areaIndex (0,5,8),true,(183009/500000)⟩, ⟨areaIndex (5,7,8),true,(221747/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(13077/62500)⟩, ⟨areaIndex (1,2,7),true,(46813/250000)⟩, ⟨areaIndex (2,3,8),true,(5453/31250)⟩,
   ⟨areaIndex (2,3,7),true,(5453/31250)⟩, ⟨areaIndex (0,2,5),true,(189673/500000)⟩, ⟨areaIndex (3,8,9),true,(100383/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(22019/62500)⟩, ⟨areaIndex (3,4,7),true,(10321/25000)⟩, ⟨areaIndex (1,8,9),true,(355779/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[327, 292, 305, 15, 21, 5, 274],⟨areaIndex (0,3,7),true,(168567/1000000)⟩⟩, .regular ⟨.polynomial 41,[22, 227, 311, 13, 323, 293, 281],⟨areaIndex (1,7,9),true,(1453/12500)⟩⟩,
   .regular ⟨.polynomial 42,[299, 25, 15, 294, 318, 289, 283],⟨areaIndex (7,8,9),true,(53197/500000)⟩⟩, .regular ⟨.polynomial 22,[294, 14, 307, 11, 309, 286, 276],⟨areaIndex (5,8,9),true,(39751/250000)⟩⟩,
   .regular ⟨.polynomial 24,[319, 5, 292],⟨areaIndex (0,3,5),true,(276009/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 315, 31],⟨areaIndex (0,3,9),true,(12669/31250)⟩⟩,
   .regular ⟨.polynomial 26,[10, 311, 12],⟨areaIndex (1,2,3),true,(113687/250000)⟩⟩, .regular ⟨.polynomial 27,[302, 299, 10],⟨areaIndex (2,4,8),true,(12351/31250)⟩⟩,
   .regular ⟨.polynomial 28,[8, 300, 10],⟨areaIndex (2,5,8),true,(453679/1000000)⟩⟩, .regular ⟨.polynomial 29,[26, 296, 12],⟨areaIndex (3,4,7),true,(412841/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[298, 18, 6],⟨areaIndex (3,5,9),true,(352387/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(113687/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(113687/250000)⟩, ⟨areaIndex (3,5,9),true,(352387/1000000)⟩, ⟨areaIndex (3,4,7),true,(412841/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(453679/1000000)⟩, ⟨areaIndex (2,4,8),true,(12351/31250)⟩, ⟨areaIndex (1,2,3),true,(113687/250000)⟩,
   ⟨areaIndex (0,3,9),true,(12669/31250)⟩, ⟨areaIndex (0,3,5),true,(276009/500000)⟩, ⟨areaIndex (5,8,9),true,(39751/250000)⟩,
   ⟨areaIndex (7,8,9),true,(53197/500000)⟩, ⟨areaIndex (1,7,9),true,(1453/12500)⟩, ⟨areaIndex (0,3,7),true,(168567/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[292, 304, 35, 330, 6, 309, 20],⟨areaIndex (3,7,9),true,(28777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[292, 301, 14, 328, 34, 318, 33],⟨areaIndex (1,7,8),true,(66609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[293, 302, 15, 329, 8, 3],⟨areaIndex (3,8,9),true,(20079/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[291, 21, 320, 19, 34, 30, 330],⟨areaIndex (0,7,8),true,(44687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[292, 22, 321, 20, 320, 312, 307],⟨areaIndex (4,5,7),true,(31257/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[286, 7, 312, 23, 345, 344, 343],⟨areaIndex (0,1,7),true,(58131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[287, 35, 10, 23, 346, 345, 344],⟨areaIndex (0,1,8),true,(32631/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[288, 36, 11, 24, 26, 14, 333],⟨areaIndex (0,5,8),true,(45773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[288, 308, 11, 25, 320, 311],⟨areaIndex (3,4,8),true,(11061/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[285, 23, 308, 309, 286, 4],⟨areaIndex (4,7,8),false,(269593/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[340, 6, 314],⟨areaIndex (0,2,8),true,(97531/200000)⟩⟩, .regular ⟨.polynomial 0,[338, 3, 311],⟨areaIndex (0,3,5),true,(69023/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(69023/125000)⟩, ⟨areaIndex (0,2,8),true,(97531/200000)⟩, ⟨areaIndex (4,7,8),false,(269593/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(11061/100000)⟩, ⟨areaIndex (0,5,8),true,(45773/125000)⟩, ⟨areaIndex (0,1,8),true,(32631/200000)⟩,
   ⟨areaIndex (0,1,7),true,(58131/500000)⟩, ⟨areaIndex (4,5,7),true,(31257/200000)⟩, ⟨areaIndex (0,7,8),true,(44687/250000)⟩,
   ⟨areaIndex (3,8,9),true,(20079/200000)⟩, ⟨areaIndex (1,7,8),true,(66609/500000)⟩, ⟨areaIndex (3,7,9),true,(28777/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[23, 334, 11],⟨areaIndex (0,3,9),true,(101363/250000)⟩⟩, .regular ⟨.polynomial 36,[11, 23, 22],⟨areaIndex (1,8,9),true,(88963/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 313, 29],⟨areaIndex (3,4,7),true,(206421/500000)⟩⟩, .regular ⟨.polynomial 44,[315, 12, 23],⟨areaIndex (3,5,9),true,(352399/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[343, 0, 3, 316, 307],⟨areaIndex (3,8,9),true,(50201/500000)⟩⟩, .regular ⟨.polynomial 39,[354, 328, 5, 17, 301],⟨areaIndex (0,2,5),true,(47449/125000)⟩⟩,
   .regular ⟨.polynomial 45,[325, 317, 322, 3, 8],⟨areaIndex (2,3,7),true,(174497/1000000)⟩⟩, .regular ⟨.polynomial 46,[23, 318, 323, 10, 9],⟨areaIndex (2,3,8),true,(174497/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 342, 1, 354, 337, 348, 310],⟨areaIndex (1,2,7),true,(9363/50000)⟩⟩, .regular ⟨.polynomial 13,[328, 290, 325, 340, 25, 338, 309],⟨areaIndex (4,7,8),true,(209233/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 26, 322, 354, 349, 330, 303],⟨areaIndex (0,5,8),true,(366221/1000000)⟩⟩, .regular ⟨.polynomial 19,[362, 327, 340, 12, 17, 3, 309],⟨areaIndex (0,3,7),true,(21071/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(21071/125000)⟩, ⟨areaIndex (0,5,8),true,(366221/1000000)⟩, ⟨areaIndex (4,7,8),true,(209233/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9363/50000)⟩, ⟨areaIndex (2,3,8),true,(174497/1000000)⟩, ⟨areaIndex (2,3,7),true,(174497/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(47449/125000)⟩, ⟨areaIndex (3,8,9),true,(50201/500000)⟩, ⟨areaIndex (3,5,9),true,(352399/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(206421/500000)⟩, ⟨areaIndex (1,8,9),true,(88963/250000)⟩, ⟨areaIndex (0,3,9),true,(101363/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[327, 10, 340, 7, 342, 319, 309],⟨areaIndex (5,8,9),true,(159021/1000000)⟩⟩, .regular ⟨.polynomial 24,[352, 2, 325],⟨areaIndex (0,3,5),true,(552221/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 348, 25],⟨areaIndex (0,3,9),true,(405453/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 344, 8],⟨areaIndex (1,2,3),true,(454757/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[335, 332, 6],⟨areaIndex (2,4,8),true,(395233/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 328, 7],⟨areaIndex (3,4,7),true,(412843/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[330, 13, 5],⟨areaIndex (3,5,9),true,(352423/1000000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(454757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[324, 336, 28, 362, 5, 341, 15],⟨areaIndex (3,7,9),true,(143899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[324, 333, 10, 360, 6, 2],⟨areaIndex (3,8,9),true,(20081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[322, 15, 351, 13, 27, 23, 361],⟨areaIndex (0,7,8),true,(143/800)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[316, 5, 342, 16, 3, 353, 351],⟨areaIndex (1,5,7),true,(186673/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(186673/500000)⟩, ⟨areaIndex (0,7,8),true,(143/800)⟩, ⟨areaIndex (3,8,9),true,(20081/200000)⟩,
   ⟨areaIndex (3,7,9),true,(143899/1000000)⟩, ⟨areaIndex (1,2,5),true,(454757/1000000)⟩, ⟨areaIndex (3,5,9),true,(352423/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(412843/1000000)⟩, ⟨areaIndex (2,4,8),true,(395233/1000000)⟩, ⟨areaIndex (1,2,3),true,(454757/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(405453/1000000)⟩, ⟨areaIndex (0,3,5),true,(552221/1000000)⟩, ⟨areaIndex (5,8,9),true,(159021/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[317, 27, 7, 16, 18, 10, 362],⟨areaIndex (0,5,8),true,(366323/1000000)⟩⟩, .regular ⟨.polynomial 32,[367, 2, 341],⟨areaIndex (0,2,8),true,(487657/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[365, 1, 338],⟨areaIndex (0,3,5),true,(552323/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 361, 6],⟨areaIndex (0,3,9),true,(405467/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[340, 6, 15],⟨areaIndex (3,5,9),true,(176213/500000)⟩⟩, .regular ⟨.polynomial 37,[368, 0, 1, 341, 332],⟨areaIndex (3,8,9),true,(12551/125000)⟩⟩,
   .regular ⟨.polynomial 39,[379, 353, 3, 10, 326],⟨areaIndex (0,2,5),true,(189837/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 365, 24, 377, 360, 371, 333],⟨areaIndex (1,2,7),true,(93631/500000)⟩⟩,
   .regular ⟨.polynomial 19,[383, 348, 361, 6, 38, 24, 330],⟨areaIndex (0,3,7),true,(168569/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 367, 12],⟨areaIndex (0,3,9),true,(101367/250000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 363, 27],⟨areaIndex (1,2,3),true,(454759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[339, 351, 12, 377, 1, 356, 5],⟨areaIndex (3,7,9),true,(143903/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(143903/1000000)⟩, ⟨areaIndex (1,2,3),true,(454759/1000000)⟩, ⟨areaIndex (0,3,9),true,(101367/250000)⟩,
   ⟨areaIndex (0,3,7),true,(168569/1000000)⟩, ⟨areaIndex (1,2,7),true,(93631/500000)⟩, ⟨areaIndex (0,2,5),true,(189837/500000)⟩,
   ⟨areaIndex (3,8,9),true,(12551/125000)⟩, ⟨areaIndex (3,5,9),true,(176213/500000)⟩, ⟨areaIndex (0,3,9),true,(405467/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(552323/1000000)⟩, ⟨areaIndex (0,2,8),true,(487657/1000000)⟩, ⟨areaIndex (0,5,8),true,(366323/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[339, 348, 11, 375, 42, 365, 12],⟨areaIndex (1,7,8),true,(133223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[330, 40, 20, 29, 6, 10, 375],⟨areaIndex (0,5,8),true,(183193/500000)⟩⟩,
   .regular ⟨.polynomial 0,[377, 0, 350],⟨areaIndex (0,3,5),true,(276193/500000)⟩⟩, .regular ⟨.polynomial 33,[6, 373, 3],⟨areaIndex (0,3,9),true,(12671/31250)⟩⟩,
   .regular ⟨.polynomial 35,[8, 3, 356],⟨areaIndex (1,2,8),true,(82697/200000)⟩⟩, .regular ⟨.polynomial 41,[47, 291, 375, 0, 387, 357, 345],⟨areaIndex (1,7,9),true,(116251/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[371, 0, 6],⟨areaIndex (1,3,9),true,(176577/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(176577/500000)⟩, ⟨areaIndex (1,7,9),true,(116251/1000000)⟩, ⟨areaIndex (1,2,8),true,(82697/200000)⟩,
   ⟨areaIndex (0,3,9),true,(12671/31250)⟩, ⟨areaIndex (0,3,5),true,(276193/500000)⟩, ⟨areaIndex (0,5,8),true,(183193/500000)⟩,
   ⟨areaIndex (1,7,8),true,(133223/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(276193/500000)⟩,
   ⟨areaIndex (0,3,9),true,(12671/31250)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(454759/1000000)⟩, ⟨areaIndex (1,2,4),false,(170197/250000)⟩, ⟨areaIndex (1,2,8),true,(82697/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(176577/500000)⟩, ⟨areaIndex (1,7,8),true,(133223/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,8),true,(174497/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(395233/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhlStage1
