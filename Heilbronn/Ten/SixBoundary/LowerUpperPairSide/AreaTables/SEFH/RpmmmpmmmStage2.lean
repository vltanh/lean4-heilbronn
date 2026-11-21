module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_FH/rpmmmpmmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2429/20000),(292979/1000000)), ((1654/15625),(7779/20000)), ((129159/250000),(34861/40000)), ((10401/25000),(211279/250000)), ((1654/15625),(586943/1000000)), ((515411/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((447459/1000000),(907/1000)), ((277/800),(407571/500000)), ((24857/125000),(155757/250000)), ((54649/100000),(907/1000)), ((71/100),(1)), ((24291/200000),(505067/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(9607217/12500000)⟩, ⟨areaIndex (3,4,9),false,(2703021489/3906250000)⟩, ⟨areaIndex (3,4,5),false,(542914112853/1000000000000)⟩,
   ⟨areaIndex (2,3,9),false,(87447918901/250000000000)⟩, ⟨areaIndex (2,3,4),false,(10381509381/12500000000)⟩, ⟨areaIndex (1,4,9),false,(13971/15625)⟩,
   ⟨areaIndex (1,4,5),false,(586943/1000000)⟩, ⟨areaIndex (1,3,5),false,(1921102733/1953125000)⟩, ⟨areaIndex (1,3,4),false,(13971/15625)⟩,
   ⟨areaIndex (1,2,9),false,(386714144823/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(765669/1000000)⟩, ⟨areaIndex (1,2,3),false,(161769780651/250000000000)⟩,
   ⟨areaIndex (0,4,9),false,(343183387/390625000)⟩, ⟨areaIndex (0,4,5),false,(10313175453/20000000000)⟩, ⟨areaIndex (0,3,5),false,(17571/20000)⟩,
   ⟨areaIndex (0,3,4),false,(1324009189/1562500000)⟩, ⟨areaIndex (0,2,4),false,(8369625161/10000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(17152267569/40000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(1063563119/5000000000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(9535212991/20000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(493521/3125000)⟩,
   ⟨areaIndex (0,5,7),true,(3110287509/31250000000)⟩, ⟨areaIndex (0,4,9),true,(47187667877/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(19814304319/50000000000)⟩, ⟨areaIndex (0,2,3),true,(6841144981/25000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(1654/15625)⟩,
   ⟨areaIndex (0,1,3),true,(238490811/1562500000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (9607217/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (2703021489/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (542914112853/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (87447918901/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (10381509381/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (13971/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (586943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1921102733/1953125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (13971/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (386714144823/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (765669/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (161769780651/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (343183387/390625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (10313175453/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (17571/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (1324009189/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (8369625161/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (17152267569/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (1063563119/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (9535212991/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (493521/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (3110287509/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (47187667877/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (19814304319/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6841144981/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (1654/15625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (238490811/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,2,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 4 5 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 0 2 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 5 0 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 1 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 1 4 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 1 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 7 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 9 0 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (4,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((175709/200000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((175709/200000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,4,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,8,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 1 4 3 5 8 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 3 5 2 4 7 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 9 1 2 3 4

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,2,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 4 2 3 5 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation58 : Relation := .six 3 5 0 7 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 5 8 0 2 3 4

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 5 8 0 3 4 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 8 0 1 3 4

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,3,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def terms66 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hbox hs,
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   clause66_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 20],⟨areaIndex (3,7,8),false,(61879/250000)⟩⟩, .regular ⟨.polynomial 1,[16, 54, 32],⟨areaIndex (0,3,8),false,(330683/500000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 53, 31],⟨areaIndex (0,3,5),true,(285529/1000000)⟩⟩, .regular ⟨.polynomial 2,[17, 59, 32],⟨areaIndex (0,5,7),false,(13851/20000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 48, 39],⟨areaIndex (1,2,8),false,(579669/1000000)⟩⟩, .regular ⟨.polynomial 4,[7, 33, 27],⟨areaIndex (3,4,8),false,(71383/200000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 36, 63, 43, 10],⟨areaIndex (0,3,9),true,(169639/1000000)⟩⟩, .regular ⟨.polynomial 6,[64, 33, 63, 38, 5],⟨areaIndex (3,4,7),true,(55333/500000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 43, 52, 49, 18],⟨areaIndex (3,4,8),true,(59091/500000)⟩⟩, .regular ⟨.polynomial 8,[49, 31, 45, 37, 11],⟨areaIndex (2,5,8),true,(24249/200000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 3, 29, 7, 31, 66, 25],⟨areaIndex (5,7,9),true,(29453/250000)⟩⟩, .regular ⟨.polynomial 10,[39, 63, 35, 66, 38, 64, 26],⟨areaIndex (5,8,9),true,(102673/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(102673/1000000)⟩, ⟨areaIndex (5,7,9),true,(29453/250000)⟩, ⟨areaIndex (2,5,8),true,(24249/200000)⟩,
   ⟨areaIndex (3,4,8),true,(59091/500000)⟩, ⟨areaIndex (3,4,7),true,(55333/500000)⟩, ⟨areaIndex (0,3,9),true,(169639/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(71383/200000)⟩, ⟨areaIndex (1,2,8),false,(579669/1000000)⟩, ⟨areaIndex (0,5,7),false,(13851/20000)⟩,
   ⟨areaIndex (0,3,5),true,(285529/1000000)⟩, ⟨areaIndex (0,3,8),false,(330683/500000)⟩, ⟨areaIndex (3,7,8),false,(61879/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[70, 40, 47, 9, 65, 52, 14],⟨areaIndex (0,2,8),true,(190247/1000000)⟩⟩, .regular ⟨.polynomial 12,[67, 41, 33, 10, 66, 42, 15],⟨areaIndex (0,7,8),true,(112633/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[63, 42, 49, 60, 58, 54, 16],⟨areaIndex (1,2,8),true,(202913/1000000)⟩⟩, .regular ⟨.polynomial 14,[60, 43, 35, 61, 59, 44, 17],⟨areaIndex (1,7,8),true,(14539/100000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 43, 34, 62, 59, 44, 18],⟨areaIndex (1,8,9),true,(44313/250000)⟩⟩, .regular ⟨.polynomial 16,[57, 36, 51, 9, 54, 40, 17],⟨areaIndex (2,4,7),true,(99037/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 37, 47, 70, 74, 39, 19],⟨areaIndex (0,5,7),true,(126607/1000000)⟩⟩, .regular ⟨.polynomial 18,[78, 38, 76, 52, 77, 44, 23],⟨areaIndex (0,7,9),true,(15273/100000)⟩⟩,
   .regular ⟨.polynomial 19,[76, 1, 49],⟨areaIndex (0,3,5),true,(312607/1000000)⟩⟩, .regular ⟨.polynomial 20,[74, 7, 41],⟨areaIndex (0,4,7),true,(298633/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 66, 57],⟨areaIndex (1,2,4),true,(388913/1000000)⟩⟩, .regular ⟨.polynomial 22,[67, 7, 43],⟨areaIndex (1,4,7),true,(33139/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(33139/100000)⟩, ⟨areaIndex (1,2,4),true,(388913/1000000)⟩, ⟨areaIndex (0,4,7),true,(298633/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(312607/1000000)⟩, ⟨areaIndex (0,7,9),true,(15273/100000)⟩, ⟨areaIndex (0,5,7),true,(126607/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(99037/1000000)⟩, ⟨areaIndex (1,8,9),true,(44313/250000)⟩, ⟨areaIndex (1,7,8),true,(14539/100000)⟩,
   ⟨areaIndex (1,2,8),true,(202913/1000000)⟩, ⟨areaIndex (0,7,8),true,(112633/1000000)⟩, ⟨areaIndex (0,2,8),true,(190247/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[68, 7, 42],⟨areaIndex (1,4,9),true,(90813/250000)⟩⟩, .regular ⟨.polynomial 24,[64, 7, 17],⟨areaIndex (2,3,4),true,(302703/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[61, 16, 48],⟨areaIndex (2,4,5),true,(61449/200000)⟩⟩, .regular ⟨.polynomial 26,[18, 55, 49],⟨areaIndex (3,4,5),true,(152091/500000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 53, 47],⟨areaIndex (3,4,9),true,(148333/500000)⟩⟩, .regular ⟨.polynomial 28,[58, 54, 18],⟨areaIndex (3,5,9),true,(75953/250000)⟩⟩,
   .regular ⟨.polynomial 29,[52, 48, 18],⟨areaIndex (4,5,9),true,(288673/1000000)⟩⟩, .regular ⟨.polynomial 30,[88],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[79],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (3,4,9),false,(36867/62500)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (4,5,9),false,(581879/1000000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (3,5,9),false,(574363/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(574363/1000000)⟩, ⟨areaIndex (4,5,9),false,(581879/1000000)⟩, ⟨areaIndex (3,4,9),false,(36867/62500)⟩,
   ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(288673/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(75953/250000)⟩, ⟨areaIndex (3,4,9),true,(148333/500000)⟩, ⟨areaIndex (3,4,5),true,(152091/500000)⟩,
   ⟨areaIndex (2,4,5),true,(61449/200000)⟩, ⟨areaIndex (2,3,4),true,(302703/1000000)⟩, ⟨areaIndex (1,4,9),true,(90813/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 34 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [29, 4] ⟨areaIndex (1,3,9),true,(7431/62500)⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(138551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, true⟩,[54, 73, 91, 25, 97, 53],⟨areaIndex (0,3,8),false,(78581/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[55, 74, 92, 26, 19, 72, 58],⟨areaIndex (7,8,9),true,(24909/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[55, 32, 18, 96, 103, 87],⟨areaIndex (1,3,7),true,(96101/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[56, 33, 19, 97, 101, 4, 16],⟨areaIndex (1,7,9),true,(131787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[56, 71, 23, 98, 103, 49],⟨areaIndex (1,5,7),false,(765519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[4, 69, 29, 99, 100, 34],⟨areaIndex (3,4,7),true,(120151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,3, true⟩,[54, 79, 88, 29, 107, 103, 59],⟨areaIndex (0,3,8),false,(589743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[55, 80, 89, 30, 92, 19],⟨areaIndex (3,4,8),true,(121061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[54, 2, 22, 5, 107, 25, 101],⟨areaIndex (0,5,7),true,(174391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[49, 69, 75, 1, 110, 109, 108],⟨areaIndex (0,1,8),true,(105417/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(105417/1000000)⟩, ⟨areaIndex (0,5,7),true,(174391/1000000)⟩, ⟨areaIndex (3,4,8),true,(121061/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(589743/1000000)⟩, ⟨areaIndex (3,4,7),true,(120151/1000000)⟩, ⟨areaIndex (1,5,7),false,(765519/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(131787/1000000)⟩, ⟨areaIndex (1,3,7),true,(96101/1000000)⟩, ⟨areaIndex (7,8,9),true,(24909/250000)⟩,
   ⟨areaIndex (0,3,8),false,(78581/125000)⟩, ⟨areaIndex (2,3,4),false,(138551/200000)⟩, ⟨areaIndex (1,3,9),true,(7431/62500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[50, 70, 76, 2, 41, 100, 98],⟨areaIndex (0,8,9),true,(39509/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[51, 71, 77, 3, 89, 22],⟨areaIndex (2,5,8),true,(31521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 69, 75, 6, 88, 85, 82],⟨areaIndex (2,7,8),true,(4893/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[15, 40, 76, 80, 53, 16],⟨areaIndex (4,5,7),false,(47967/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 69, 72, 74, 65, 48],⟨areaIndex (0,5,8),false,(26199/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[1, 70, 73, 75, 59, 10],⟨areaIndex (1,5,8),false,(23299/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[2, 71, 74, 76, 29, 96, 12],⟨areaIndex (1,8,9),true,(96177/500000)⟩⟩, .regular ⟨.polynomial 2,[111, 8, 84],⟨areaIndex (0,3,5),true,(360391/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 112, 82],⟨areaIndex (0,7,8),false,(403743/1000000)⟩⟩, .regular ⟨.polynomial 37,[110, 8, 75],⟨areaIndex (0,4,9),true,(76709/200000)⟩⟩,
   .regular ⟨.polynomial 38,[102, 3, 76],⟨areaIndex (1,4,9),true,(189177/500000)⟩⟩, .regular ⟨.polynomial 39,[98, 41, 15],⟨areaIndex (2,3,4),true,(78047/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(78047/250000)⟩, ⟨areaIndex (1,4,9),true,(189177/500000)⟩, ⟨areaIndex (0,4,9),true,(76709/200000)⟩,
   ⟨areaIndex (0,7,8),false,(403743/1000000)⟩, ⟨areaIndex (0,3,5),true,(360391/1000000)⟩, ⟨areaIndex (1,8,9),true,(96177/500000)⟩,
   ⟨areaIndex (1,5,8),false,(23299/40000)⟩, ⟨areaIndex (0,5,8),false,(26199/50000)⟩, ⟨areaIndex (4,5,7),false,(47967/100000)⟩,
   ⟨areaIndex (2,7,8),true,(4893/40000)⟩, ⟨areaIndex (2,5,8),true,(31521/250000)⟩, ⟨areaIndex (0,8,9),true,(39509/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[99, 9, 86],⟨areaIndex (2,3,8),true,(12333/40000)⟩⟩, .regular ⟨.polynomial 41,[96, 11, 83],⟨areaIndex (2,4,5),true,(78021/250000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 90, 84],⟨areaIndex (3,4,5),true,(307061/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 88, 82],⟨areaIndex (3,4,9),true,(306151/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[90, 89, 24],⟨areaIndex (3,8,9),true,(71409/250000)⟩⟩, .regular ⟨.polynomial 44,[129, 9, 126, 124, 33],⟨areaIndex (0,2,5),true,(192697/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[127, 59, 126, 10, 34],⟨areaIndex (0,5,9),true,(161087/1000000)⟩⟩, .regular ⟨.polynomial 46,[44, 30, 115, 114, 72],⟨areaIndex (1,2,3),true,(123897/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[45, 105, 116, 8, 79],⟨areaIndex (2,4,9),true,(25191/250000)⟩⟩, .regular ⟨.polynomial 48,[132, 25, 125, 116, 84],⟨areaIndex (1,3,7),true,(9781/100000)⟩⟩,
   .regular ⟨.polynomial 5,[129, 6, 127, 107, 32],⟨areaIndex (0,3,9),true,(2141/10000)⟩⟩, .regular ⟨.polynomial 6,[128, 97, 127, 25, 26],⟨areaIndex (3,4,7),true,(128531/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(128531/1000000)⟩, ⟨areaIndex (0,3,9),true,(2141/10000)⟩, ⟨areaIndex (1,3,7),true,(9781/100000)⟩,
   ⟨areaIndex (2,4,9),true,(25191/250000)⟩, ⟨areaIndex (1,2,3),true,(123897/1000000)⟩, ⟨areaIndex (0,5,9),true,(161087/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(192697/1000000)⟩, ⟨areaIndex (3,8,9),true,(71409/250000)⟩, ⟨areaIndex (3,4,9),true,(306151/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(307061/1000000)⟩, ⟨areaIndex (2,4,5),true,(78021/250000)⟩, ⟨areaIndex (2,3,8),true,(12333/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[134, 9, 127, 119, 87],⟨areaIndex (1,4,5),true,(57263/500000)⟩⟩, .regular ⟨.polynomial 7,[120, 108, 117, 13, 83],⟨areaIndex (3,4,8),true,(61107/500000)⟩⟩,
   .regular ⟨.polynomial 8,[114, 96, 12, 102, 76],⟨areaIndex (2,5,8),true,(1983/15625)⟩⟩, .regular ⟨.polynomial 9,[98, 4, 94, 19, 44, 131, 90],⟨areaIndex (5,7,9),true,(141729/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[104, 17, 11, 3, 46, 120, 84],⟨areaIndex (5,8,9),true,(107537/1000000)⟩⟩, .regular ⟨.polynomial 11,[135, 105, 112, 21, 130, 117, 79],⟨areaIndex (0,2,8),true,(20307/100000)⟩⟩,
   .regular ⟨.polynomial 12,[56, 106, 98, 22, 131, 107, 80],⟨areaIndex (0,7,8),true,(6441/50000)⟩⟩, .regular ⟨.polynomial 13,[56, 107, 114, 125, 123, 119, 81],⟨areaIndex (1,2,8),true,(221741/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 108, 100, 126, 124, 109, 82],⟨areaIndex (1,7,8),true,(30873/200000)⟩⟩, .regular ⟨.polynomial 15,[125, 51, 99, 127, 22, 109, 83],⟨areaIndex (1,8,9),true,(198521/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[101, 122, 115, 19, 13, 111, 46],⟨areaIndex (2,4,7),true,(67733/500000)⟩⟩, .regular ⟨.polynomial 18,[142, 102, 140, 116, 141, 108, 45],⟨areaIndex (0,7,9),true,(183103/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(183103/1000000)⟩, ⟨areaIndex (2,4,7),true,(67733/500000)⟩, ⟨areaIndex (1,8,9),true,(198521/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(30873/200000)⟩, ⟨areaIndex (1,2,8),true,(221741/1000000)⟩, ⟨areaIndex (0,7,8),true,(6441/50000)⟩,
   ⟨areaIndex (0,2,8),true,(20307/100000)⟩, ⟨areaIndex (5,8,9),true,(107537/1000000)⟩, ⟨areaIndex (5,7,9),true,(141729/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1983/15625)⟩, ⟨areaIndex (3,4,8),true,(61107/500000)⟩, ⟨areaIndex (1,4,5),true,(57263/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[16, 103, 131, 117, 61, 109, 46],⟨areaIndex (1,7,9),true,(16201/100000)⟩⟩, .regular ⟨.polynomial 20,[138, 6, 105],⟨areaIndex (0,4,7),true,(15741/50000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 130, 121],⟨areaIndex (1,2,4),true,(407741/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 6, 113],⟨areaIndex (1,3,8),true,(13807/40000)⟩⟩,
   .regular ⟨.polynomial 22,[132, 7, 108],⟨areaIndex (1,4,7),true,(68073/200000)⟩⟩, .regular ⟨.polynomial 23,[133, 7, 107],⟨areaIndex (1,4,9),true,(384521/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[129, 7, 18],⟨areaIndex (2,3,4),true,(356997/1000000)⟩⟩, .regular ⟨.polynomial 25,[126, 16, 113],⟨areaIndex (2,4,5),true,(19557/62500)⟩⟩,
   .regular ⟨.polynomial 26,[18, 120, 114],⟨areaIndex (3,4,5),true,(154107/500000)⟩⟩, .regular ⟨.polynomial 27,[21, 118, 112],⟨areaIndex (3,4,9),true,(314531/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[123, 119, 18],⟨areaIndex (3,5,9),true,(327729/1000000)⟩⟩, .regular ⟨.polynomial 29,[117, 113, 18],⟨areaIndex (4,5,9),true,(293537/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(293537/1000000)⟩, ⟨areaIndex (3,5,9),true,(327729/1000000)⟩, ⟨areaIndex (3,4,9),true,(314531/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(154107/500000)⟩, ⟨areaIndex (2,4,5),true,(19557/62500)⟩, ⟨areaIndex (2,3,4),true,(356997/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(384521/1000000)⟩, ⟨areaIndex (1,4,7),true,(68073/200000)⟩, ⟨areaIndex (1,3,8),true,(13807/40000)⟩,
   ⟨areaIndex (1,2,4),true,(407741/1000000)⟩, ⟨areaIndex (0,4,7),true,(15741/50000)⟩, ⟨areaIndex (1,7,9),true,(16201/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(36563/62500)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (4,5,9),false,(282007/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (3,5,9),false,(570331/1000000)⟩⟩, .support 34 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [28, 67] ⟨areaIndex (1,3,9),true,(75029/500000)⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (2,3,4),false,(42943/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[117, 136, 154, 23, 17, 134, 120],⟨areaIndex (7,8,9),true,(103011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[117, 30, 16, 158, 165, 149],⟨areaIndex (1,3,7),true,(99319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[58, 129, 24, 159, 117, 50],⟨areaIndex (0,5,7),false,(684093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[59, 130, 25, 160, 165, 111, 50],⟨areaIndex (1,5,7),false,(750573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[60, 131, 26, 161, 162, 31],⟨areaIndex (3,4,7),true,(128713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[116, 141, 150, 26, 153, 15],⟨areaIndex (3,4,8),true,(15957/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[115, 1, 18, 4, 168, 51, 162],⟨areaIndex (0,5,7),true,(38957/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(38957/200000)⟩, ⟨areaIndex (3,4,8),true,(15957/125000)⟩, ⟨areaIndex (3,4,7),true,(128713/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(750573/1000000)⟩, ⟨areaIndex (0,5,7),false,(684093/1000000)⟩, ⟨areaIndex (1,3,7),true,(99319/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(103011/1000000)⟩, ⟨areaIndex (2,3,4),false,(42943/62500)⟩, ⟨areaIndex (1,3,9),true,(75029/500000)⟩,
   ⟨areaIndex (3,5,9),false,(570331/1000000)⟩, ⟨areaIndex (4,5,9),false,(282007/500000)⟩, ⟨areaIndex (3,4,9),false,(36563/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[116, 2, 19, 5, 156, 145, 39],⟨areaIndex (2,7,9),true,(46931/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[117, 2, 153, 21, 157, 146, 40],⟨areaIndex (2,8,9),true,(95997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[112, 132, 138, 3, 169, 168, 44],⟨areaIndex (0,2,8),true,(241437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 130, 136, 5, 50, 146, 1],⟨areaIndex (2,7,8),true,(12789/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[13, 36, 137, 141, 114, 14],⟨areaIndex (4,5,7),false,(466801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 130, 133, 135, 126, 9],⟨areaIndex (0,5,8),false,(257123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[1, 131, 134, 136, 56, 47, 30],⟨areaIndex (0,8,9),true,(209793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 132, 135, 137, 121, 10],⟨areaIndex (1,5,8),false,(284219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 133, 136, 138, 26, 158, 31],⟨areaIndex (1,8,9),true,(216441/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 170, 152],⟨areaIndex (0,2,4),true,(427437/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[174, 10, 147],⟨areaIndex (0,3,5),true,(76157/200000)⟩⟩, .regular ⟨.polynomial 37,[172, 4, 137],⟨areaIndex (0,4,9),true,(395793/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(395793/1000000)⟩, ⟨areaIndex (0,3,5),true,(76157/200000)⟩, ⟨areaIndex (0,2,4),true,(427437/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(216441/1000000)⟩, ⟨areaIndex (1,5,8),false,(284219/500000)⟩, ⟨areaIndex (0,8,9),true,(209793/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(257123/500000)⟩, ⟨areaIndex (4,5,7),false,(466801/1000000)⟩, ⟨areaIndex (2,7,8),true,(12789/100000)⟩,
   ⟨areaIndex (0,2,8),true,(241437/1000000)⟩, ⟨areaIndex (2,8,9),true,(95997/1000000)⟩, ⟨areaIndex (2,7,9),true,(46931/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[164, 3, 138],⟨areaIndex (1,4,9),true,(402441/1000000)⟩⟩, .regular ⟨.polynomial 39,[160, 38, 15],⟨areaIndex (2,3,4),true,(357179/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[161, 10, 148],⟨areaIndex (2,3,8),true,(31389/100000)⟩⟩, .regular ⟨.polynomial 4,[16, 151, 145],⟨areaIndex (3,4,5),true,(39207/125000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 149, 143],⟨areaIndex (3,4,9),true,(314713/1000000)⟩⟩, .regular ⟨.polynomial 43,[151, 150, 23],⟨areaIndex (3,8,9),true,(289011/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[190, 7, 187, 185, 94],⟨areaIndex (0,2,5),true,(39779/200000)⟩⟩, .regular ⟨.polynomial 45,[188, 56, 187, 8, 95],⟨areaIndex (0,5,9),true,(90399/500000)⟩⟩,
   .regular ⟨.polynomial 46,[41, 28, 176, 175, 133],⟨areaIndex (1,2,3),true,(140611/1000000)⟩⟩, .regular ⟨.polynomial 47,[42, 166, 177, 7, 140],⟨areaIndex (2,4,9),true,(6871/62500)⟩⟩,
   .regular ⟨.polynomial 48,[193, 24, 186, 177, 145],⟨areaIndex (1,3,7),true,(12419/125000)⟩⟩, .regular ⟨.polynomial 5,[190, 6, 188, 168, 30],⟨areaIndex (0,3,9),true,(8771/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(8771/40000)⟩, ⟨areaIndex (1,3,7),true,(12419/125000)⟩, ⟨areaIndex (2,4,9),true,(6871/62500)⟩,
   ⟨areaIndex (1,2,3),true,(140611/1000000)⟩, ⟨areaIndex (0,5,9),true,(90399/500000)⟩, ⟨areaIndex (0,2,5),true,(39779/200000)⟩,
   ⟨areaIndex (3,8,9),true,(289011/1000000)⟩, ⟨areaIndex (3,4,9),true,(314713/1000000)⟩, ⟨areaIndex (3,4,5),true,(39207/125000)⟩,
   ⟨areaIndex (2,3,8),true,(31389/100000)⟩, ⟨areaIndex (2,3,4),true,(357179/1000000)⟩, ⟨areaIndex (1,4,9),true,(402441/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[189, 158, 188, 25, 87],⟨areaIndex (3,4,7),true,(129571/1000000)⟩⟩, .regular ⟨.polynomial 55,[4, 8, 180, 170, 32],⟨areaIndex (1,3,9),true,(7917/50000)⟩⟩,
   .regular ⟨.polynomial 49,[196, 10, 189, 181, 149],⟨areaIndex (1,4,5),true,(2307/20000)⟩⟩, .regular ⟨.polynomial 7,[182, 170, 179, 13, 145],⟨areaIndex (3,4,8),true,(63839/500000)⟩⟩,
   .regular ⟨.polynomial 9,[159, 4, 155, 17, 40, 192, 151],⟨areaIndex (5,7,9),true,(29241/200000)⟩⟩, .regular ⟨.polynomial 56,[177, 190, 165, 19, 14, 192, 152],⟨areaIndex (2,5,8),true,(16053/125000)⟩⟩,
   .regular ⟨.polynomial 50,[166, 17, 12, 3, 43, 182, 146],⟨areaIndex (5,8,9),true,(113229/1000000)⟩⟩, .regular ⟨.polynomial 12,[53, 167, 159, 20, 192, 168, 141],⟨areaIndex (0,7,8),true,(67543/500000)⟩⟩,
   .regular ⟨.polynomial 13,[53, 168, 175, 186, 184, 180, 142],⟨areaIndex (1,2,8),true,(112483/500000)⟩⟩, .regular ⟨.polynomial 14,[52, 169, 161, 187, 185, 170, 143],⟨areaIndex (1,7,8),true,(77951/500000)⟩⟩,
   .regular ⟨.polynomial 51,[161, 182, 33, 18, 12, 171, 43],⟨areaIndex (2,4,7),true,(34867/250000)⟩⟩, .regular ⟨.polynomial 18,[202, 162, 200, 34, 25, 168, 42],⟨areaIndex (0,7,9),true,(1897/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(1897/10000)⟩, ⟨areaIndex (2,4,7),true,(34867/250000)⟩, ⟨areaIndex (1,7,8),true,(77951/500000)⟩,
   ⟨areaIndex (1,2,8),true,(112483/500000)⟩, ⟨areaIndex (0,7,8),true,(67543/500000)⟩, ⟨areaIndex (5,8,9),true,(113229/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(16053/125000)⟩, ⟨areaIndex (5,7,9),true,(29241/200000)⟩, ⟨areaIndex (3,4,8),true,(63839/500000)⟩,
   ⟨areaIndex (1,4,5),true,(2307/20000)⟩, ⟨areaIndex (1,3,9),true,(7917/50000)⟩, ⟨areaIndex (3,4,7),true,(129571/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[15, 163, 191, 35, 57, 169, 43],⟨areaIndex (1,7,9),true,(169027/1000000)⟩⟩, .regular ⟨.polynomial 20,[198, 5, 165],⟨areaIndex (0,4,7),true,(160543/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 190, 181],⟨areaIndex (1,2,4),true,(205483/500000)⟩⟩, .regular ⟨.polynomial 53,[16, 5, 173],⟨areaIndex (1,3,8),true,(174127/500000)⟩⟩,
   .regular ⟨.polynomial 22,[192, 6, 168],⟨areaIndex (1,4,7),true,(170951/500000)⟩⟩, .regular ⟨.polynomial 24,[188, 6, 16],⟨areaIndex (2,3,4),true,(362039/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[185, 12, 172],⟨areaIndex (2,4,5),true,(39303/125000)⟩⟩, .regular ⟨.polynomial 26,[15, 179, 173],⟨areaIndex (3,4,5),true,(156839/500000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 177, 171],⟨areaIndex (3,4,9),true,(315571/1000000)⟩⟩, .regular ⟨.polynomial 29,[175, 171, 14],⟨areaIndex (4,5,9),true,(299229/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(144829/250000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(281487/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(281487/500000)⟩, ⟨areaIndex (3,4,9),false,(144829/250000)⟩, ⟨areaIndex (4,5,9),true,(299229/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(315571/1000000)⟩, ⟨areaIndex (3,4,5),true,(156839/500000)⟩, ⟨areaIndex (2,4,5),true,(39303/125000)⟩,
   ⟨areaIndex (2,3,4),true,(362039/1000000)⟩, ⟨areaIndex (1,4,7),true,(170951/500000)⟩, ⟨areaIndex (1,3,8),true,(174127/500000)⟩,
   ⟨areaIndex (1,2,4),true,(205483/500000)⟩, ⟨areaIndex (0,4,7),true,(160543/500000)⟩, ⟨areaIndex (1,7,9),true,(169027/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[4],⟨areaIndex (3,5,9),false,(564867/1000000)⟩⟩, .support 57 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [203, 0] ⟨areaIndex (1,5,9),true,(213509/1000000)⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,3,4),false,(85697/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[175, 194, 212, 48, 15, 50, 178],⟨areaIndex (7,8,9),true,(649/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[175, 27, 14, 216, 223, 207],⟨areaIndex (1,3,7),true,(99507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[116, 187, 21, 217, 175, 47],⟨areaIndex (0,5,7),false,(341279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[117, 188, 22, 218, 223, 169, 46],⟨areaIndex (1,5,7),false,(748359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[118, 189, 23, 219, 220, 27],⟨areaIndex (3,4,7),true,(5183/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[174, 199, 208, 23, 211, 14],⟨areaIndex (3,4,8),true,(128269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[173, 1, 16, 4, 226, 46, 220],⟨areaIndex (0,5,7),true,(101521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[174, 2, 17, 5, 214, 203, 36],⟨areaIndex (2,7,9),true,(23721/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[175, 2, 211, 19, 228, 48, 222],⟨areaIndex (0,5,8),true,(30733/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30733/250000)⟩, ⟨areaIndex (2,7,9),true,(23721/250000)⟩, ⟨areaIndex (0,5,7),true,(101521/500000)⟩,
   ⟨areaIndex (3,4,8),true,(128269/1000000)⟩, ⟨areaIndex (3,4,7),true,(5183/40000)⟩, ⟨areaIndex (1,5,7),false,(748359/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(341279/500000)⟩, ⟨areaIndex (1,3,7),true,(99507/1000000)⟩, ⟨areaIndex (7,8,9),true,(649/6250)⟩,
   ⟨areaIndex (2,3,4),false,(85697/125000)⟩, ⟨areaIndex (1,5,9),true,(213509/1000000)⟩, ⟨areaIndex (3,5,9),false,(564867/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[176, 3, 212, 20, 216, 205, 38],⟨areaIndex (2,8,9),true,(24899/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[171, 191, 197, 4, 228, 51, 42],⟨areaIndex (0,2,8),true,(7839/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[15, 189, 195, 6, 47, 205, 1],⟨areaIndex (2,7,8),true,(25987/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[14, 34, 196, 200, 173, 15],⟨areaIndex (4,5,7),false,(232547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 189, 192, 194, 185, 10],⟨areaIndex (0,5,8),false,(512701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[1, 190, 193, 195, 53, 45, 29],⟨areaIndex (0,8,9),true,(7049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 191, 194, 196, 180, 11],⟨areaIndex (1,5,8),false,(566441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 192, 195, 197, 54, 17, 30],⟨areaIndex (1,8,9),true,(112297/500000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 229, 211],⟨areaIndex (0,2,4),true,(27303/62500)⟩⟩, .regular ⟨.polynomial 2,[233, 11, 206],⟨areaIndex (0,3,5),true,(194521/500000)⟩⟩,
   .regular ⟨.polynomial 37,[231, 4, 196],⟨areaIndex (0,4,9),true,(25723/62500)⟩⟩, .regular ⟨.polynomial 38,[223, 3, 197],⟨areaIndex (1,4,9),true,(205297/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(205297/500000)⟩, ⟨areaIndex (0,4,9),true,(25723/62500)⟩, ⟨areaIndex (0,3,5),true,(194521/500000)⟩,
   ⟨areaIndex (0,2,4),true,(27303/62500)⟩, ⟨areaIndex (1,8,9),true,(112297/500000)⟩, ⟨areaIndex (1,5,8),false,(566441/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(7049/31250)⟩, ⟨areaIndex (0,5,8),false,(512701/1000000)⟩, ⟨areaIndex (4,5,7),false,(232547/500000)⟩,
   ⟨areaIndex (2,7,8),true,(25987/200000)⟩, ⟨areaIndex (0,2,8),true,(7839/31250)⟩, ⟨areaIndex (2,8,9),true,(24899/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[219, 37, 16],⟨areaIndex (2,3,4),true,(362043/1000000)⟩⟩, .regular ⟨.polynomial 40,[220, 10, 207],⟨areaIndex (2,3,8),true,(63187/200000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 210, 204],⟨areaIndex (3,4,5),true,(314269/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 208, 202],⟨areaIndex (3,4,9),true,(12623/40000)⟩⟩,
   .regular ⟨.polynomial 44,[248, 6, 245, 243, 152],⟨areaIndex (0,2,5),true,(40281/200000)⟩⟩, .regular ⟨.polynomial 45,[246, 53, 245, 7, 153],⟨areaIndex (0,5,9),true,(2311/12500)⟩⟩,
   .regular ⟨.polynomial 46,[39, 52, 234, 233, 191],⟨areaIndex (1,2,3),true,(144959/1000000)⟩⟩, .regular ⟨.polynomial 47,[40, 224, 235, 6, 198],⟨areaIndex (2,4,9),true,(55549/500000)⟩⟩,
   .regular ⟨.polynomial 5,[247, 4, 245, 225, 29],⟨areaIndex (0,3,9),true,(220103/1000000)⟩⟩, .regular ⟨.polynomial 6,[246, 215, 245, 24, 144],⟨areaIndex (3,4,7),true,(32417/250000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 6, 237, 227, 31],⟨areaIndex (1,3,9),true,(40217/250000)⟩⟩, .regular ⟨.polynomial 9,[214, 2, 210, 13, 37, 247, 206],⟨areaIndex (5,7,9),true,(148009/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(148009/1000000)⟩, ⟨areaIndex (1,3,9),true,(40217/250000)⟩, ⟨areaIndex (3,4,7),true,(32417/250000)⟩,
   ⟨areaIndex (0,3,9),true,(220103/1000000)⟩, ⟨areaIndex (2,4,9),true,(55549/500000)⟩, ⟨areaIndex (1,2,3),true,(144959/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(2311/12500)⟩, ⟨areaIndex (0,2,5),true,(40281/200000)⟩, ⟨areaIndex (3,4,9),true,(12623/40000)⟩,
   ⟨areaIndex (3,4,5),true,(314269/1000000)⟩, ⟨areaIndex (2,3,8),true,(63187/200000)⟩, ⟨areaIndex (2,3,4),true,(362043/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 58,[32, 14, 18, 221, 48, 220, 35],⟨areaIndex (0,7,8),true,(139887/1000000)⟩⟩, .regular ⟨.polynomial 13,[46, 221, 228, 239, 237, 233, 195],⟨areaIndex (1,2,8),true,(225519/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 222, 214, 240, 238, 223, 196],⟨areaIndex (1,7,8),true,(31233/200000)⟩⟩, .regular ⟨.polynomial 51,[214, 235, 28, 12, 7, 224, 38],⟨areaIndex (2,4,7),true,(141679/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[255, 218, 15, 28, 19, 224, 211],⟨areaIndex (2,5,8),true,(130501/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 29, 18, 225, 8, 219, 212],⟨areaIndex (5,8,9),true,(115109/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[257, 217, 255, 31, 21, 223, 39],⟨areaIndex (0,7,9),true,(19243/100000)⟩⟩, .regular ⟨.polynomial 52,[12, 218, 246, 32, 52, 224, 40],⟨areaIndex (1,7,9),true,(85731/500000)⟩⟩,
   .regular ⟨.polynomial 20,[253, 7, 220],⟨areaIndex (0,4,7),true,(325887/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 245, 236],⟨areaIndex (1,2,4),true,(411519/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[41, 7, 228],⟨areaIndex (1,3,8),true,(5448/15625)⟩⟩, .regular ⟨.polynomial 22,[247, 8, 223],⟨areaIndex (1,4,7),true,(68433/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(68433/200000)⟩, ⟨areaIndex (1,3,8),true,(5448/15625)⟩, ⟨areaIndex (1,2,4),true,(411519/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(325887/1000000)⟩, ⟨areaIndex (1,7,9),true,(85731/500000)⟩, ⟨areaIndex (0,7,9),true,(19243/100000)⟩,
   ⟨areaIndex (5,8,9),true,(115109/1000000)⟩, ⟨areaIndex (2,5,8),true,(130501/1000000)⟩, ⟨areaIndex (2,4,7),true,(141679/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(31233/200000)⟩, ⟨areaIndex (1,2,8),true,(225519/1000000)⟩, ⟨areaIndex (0,7,8),true,(139887/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 24,[243, 8, 14],⟨areaIndex (2,3,4),true,(364347/1000000)⟩⟩, .regular ⟨.polynomial 25,[240, 8, 227],⟨areaIndex (2,4,5),true,(316501/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 231, 225],⟨areaIndex (3,4,9),true,(78917/250000)⟩⟩, .regular ⟨.polynomial 29,[229, 225, 9],⟨areaIndex (4,5,9),true,(301109/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(144359/250000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(562877/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[27],⟨areaIndex (3,5,9),false,(141069/250000)⟩⟩, .support 57 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [257, 0] ⟨areaIndex (1,5,9),true,(26723/125000)⟩,
   .regular ⟨.polynomial 35,[6],⟨areaIndex (2,3,4),false,(683499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[229, 248, 266, 43, 14, 46, 232],⟨areaIndex (7,8,9),true,(104257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[229, 24, 13, 270, 277, 261],⟨areaIndex (1,3,7),true,(24881/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[170, 241, 22, 271, 229, 42],⟨areaIndex (0,5,7),false,(341157/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(341157/500000)⟩, ⟨areaIndex (1,3,7),true,(24881/250000)⟩, ⟨areaIndex (7,8,9),true,(104257/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(683499/1000000)⟩, ⟨areaIndex (1,5,9),true,(26723/125000)⟩, ⟨areaIndex (3,5,9),false,(141069/250000)⟩,
   ⟨areaIndex (4,5,9),false,(562877/1000000)⟩, ⟨areaIndex (3,4,9),false,(144359/250000)⟩, ⟨areaIndex (4,5,9),true,(301109/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(78917/250000)⟩, ⟨areaIndex (2,4,5),true,(316501/1000000)⟩, ⟨areaIndex (2,3,4),true,(364347/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[171, 242, 23, 272, 277, 223, 41],⟨areaIndex (1,5,7),false,(187011/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[227, 252, 261, 23, 264, 12],⟨areaIndex (3,4,8),true,(128549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[226, 28, 14, 3, 279, 40, 273],⟨areaIndex (0,5,7),true,(206287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[227, 29, 15, 4, 267, 256, 31],⟨areaIndex (2,7,9),true,(47507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[228, 2, 264, 17, 281, 42, 275],⟨areaIndex (0,5,8),true,(123791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[229, 3, 265, 18, 269, 258, 33],⟨areaIndex (2,8,9),true,(100057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[224, 244, 250, 4, 281, 45, 37],⟨areaIndex (0,2,8),true,(25411/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 242, 248, 33, 41, 258, 1],⟨areaIndex (2,7,8),true,(130489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[13, 32, 249, 253, 226, 14],⟨areaIndex (4,5,7),false,(58109/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 242, 245, 247, 238, 9],⟨areaIndex (0,5,8),false,(256237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[1, 243, 246, 248, 47, 40, 27],⟨areaIndex (0,8,9),true,(11587/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 244, 247, 249, 233, 10],⟨areaIndex (1,5,8),false,(113233/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(113233/200000)⟩, ⟨areaIndex (0,8,9),true,(11587/50000)⟩, ⟨areaIndex (0,5,8),false,(256237/500000)⟩,
   ⟨areaIndex (4,5,7),false,(58109/125000)⟩, ⟨areaIndex (2,7,8),true,(130489/1000000)⟩, ⟨areaIndex (0,2,8),true,(25411/100000)⟩,
   ⟨areaIndex (2,8,9),true,(100057/1000000)⟩, ⟨areaIndex (0,5,8),true,(123791/1000000)⟩, ⟨areaIndex (2,7,9),true,(47507/500000)⟩,
   ⟨areaIndex (0,5,7),true,(206287/1000000)⟩, ⟨areaIndex (3,4,8),true,(128549/1000000)⟩, ⟨areaIndex (1,5,7),false,(187011/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 245, 248, 250, 48, 16, 28],⟨areaIndex (1,8,9),true,(28471/125000)⟩⟩, .regular ⟨.polynomial 54,[6, 282, 264],⟨areaIndex (0,2,4),true,(44011/100000)⟩⟩,
   .regular ⟨.polynomial 2,[286, 11, 259],⟨areaIndex (0,3,5),true,(392287/1000000)⟩⟩, .regular ⟨.polynomial 37,[284, 4, 249],⟨areaIndex (0,4,9),true,(20887/50000)⟩⟩,
   .regular ⟨.polynomial 38,[276, 3, 250],⟨areaIndex (1,4,9),true,(51721/125000)⟩⟩, .regular ⟨.polynomial 40,[272, 9, 259],⟨areaIndex (2,3,8),true,(316489/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 262, 256],⟨areaIndex (3,4,5),true,(314549/1000000)⟩⟩, .regular ⟨.polynomial 44,[299, 4, 296, 294, 203],⟨areaIndex (0,2,5),true,(202391/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[297, 47, 296, 5, 204],⟨areaIndex (0,5,9),true,(93059/500000)⟩⟩, .regular ⟨.polynomial 46,[35, 46, 285, 284, 242],⟨areaIndex (1,2,3),true,(7311/50000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 275, 286, 33, 249],⟨areaIndex (2,4,9),true,(111509/1000000)⟩⟩, .regular ⟨.polynomial 5,[298, 32, 296, 276, 26],⟨areaIndex (0,3,9),true,(220809/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(220809/1000000)⟩, ⟨areaIndex (2,4,9),true,(111509/1000000)⟩, ⟨areaIndex (1,2,3),true,(7311/50000)⟩,
   ⟨areaIndex (0,5,9),true,(93059/500000)⟩, ⟨areaIndex (0,2,5),true,(202391/1000000)⟩, ⟨areaIndex (3,4,5),true,(314549/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(316489/1000000)⟩, ⟨areaIndex (1,4,9),true,(51721/125000)⟩, ⟨areaIndex (0,4,9),true,(20887/50000)⟩,
   ⟨areaIndex (0,3,5),true,(392287/1000000)⟩, ⟨areaIndex (0,2,4),true,(44011/100000)⟩, ⟨areaIndex (1,8,9),true,(28471/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 61,[299, 266, 296, 6, 195],⟨areaIndex (2,3,7),true,(93061/1000000)⟩⟩, .regular ⟨.polynomial 6,[298, 267, 297, 23, 196],⟨areaIndex (3,4,7),true,(8107/62500)⟩⟩,
   .regular ⟨.polynomial 55,[4, 35, 289, 279, 29],⟨areaIndex (1,3,9),true,(161959/1000000)⟩⟩, .regular ⟨.polynomial 9,[266, 3, 262, 12, 35, 299, 258],⟨areaIndex (5,7,9),true,(37201/250000)⟩⟩,
   .regular ⟨.polynomial 58,[30, 13, 17, 273, 45, 272, 33],⟨areaIndex (0,7,8),true,(35597/250000)⟩⟩, .regular ⟨.polynomial 13,[43, 273, 280, 291, 289, 285, 247],⟨areaIndex (1,2,8),true,(112807/500000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 274, 266, 292, 290, 275, 248],⟨areaIndex (1,7,8),true,(15621/100000)⟩⟩, .regular ⟨.polynomial 51,[266, 287, 27, 12, 8, 276, 36],⟨areaIndex (2,4,7),true,(28403/200000)⟩⟩,
   .regular ⟨.polynomial 59,[307, 270, 43, 27, 18, 276, 263],⟨areaIndex (2,5,8),true,(131563/1000000)⟩⟩, .regular ⟨.polynomial 60,[42, 28, 17, 277, 9, 271, 264],⟨areaIndex (5,8,9),true,(116197/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[309, 269, 307, 30, 20, 275, 37],⟨areaIndex (0,7,9),true,(19359/100000)⟩⟩, .regular ⟨.polynomial 52,[13, 270, 298, 31, 49, 276, 38],⟨areaIndex (1,7,9),true,(86181/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(86181/500000)⟩, ⟨areaIndex (0,7,9),true,(19359/100000)⟩, ⟨areaIndex (5,8,9),true,(116197/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(131563/1000000)⟩, ⟨areaIndex (2,4,7),true,(28403/200000)⟩, ⟨areaIndex (1,7,8),true,(15621/100000)⟩,
   ⟨areaIndex (1,2,8),true,(112807/500000)⟩, ⟨areaIndex (0,7,8),true,(35597/250000)⟩, ⟨areaIndex (5,7,9),true,(37201/250000)⟩,
   ⟨areaIndex (1,3,9),true,(161959/1000000)⟩, ⟨areaIndex (3,4,7),true,(8107/62500)⟩, ⟨areaIndex (2,3,7),true,(93061/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[305, 7, 272],⟨areaIndex (0,4,7),true,(82097/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 297, 288],⟨areaIndex (1,2,4),true,(205807/500000)⟩⟩,
   .regular ⟨.polynomial 53,[39, 7, 280],⟨areaIndex (1,3,8),true,(174367/500000)⟩⟩, .regular ⟨.polynomial 22,[299, 8, 275],⟨areaIndex (1,4,7),true,(34221/100000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 8, 14],⟨areaIndex (2,3,4),true,(91197/250000)⟩⟩, .regular ⟨.polynomial 62,[16, 33, 283],⟨areaIndex (2,3,8),true,(6331/20000)⟩⟩,
   .regular ⟨.polynomial 25,[293, 9, 280],⟨areaIndex (2,4,5),true,(317563/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 284, 278],⟨areaIndex (3,4,9),true,(4933/15625)⟩⟩,
   .regular ⟨.polynomial 29,[282, 278, 10],⟨areaIndex (4,5,9),true,(302197/1000000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(144087/250000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(562833/1000000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (3,5,9),false,(140999/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(140999/250000)⟩, ⟨areaIndex (4,5,9),false,(562833/1000000)⟩, ⟨areaIndex (3,4,9),false,(144087/250000)⟩,
   ⟨areaIndex (4,5,9),true,(302197/1000000)⟩, ⟨areaIndex (3,4,9),true,(4933/15625)⟩, ⟨areaIndex (2,4,5),true,(317563/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6331/20000)⟩, ⟨areaIndex (2,3,4),true,(91197/250000)⟩, ⟨areaIndex (1,4,7),true,(34221/100000)⟩,
   ⟨areaIndex (1,3,8),true,(174367/500000)⟩, ⟨areaIndex (1,2,4),true,(205807/500000)⟩, ⟨areaIndex (0,4,7),true,(82097/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 57 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [310, 0] ⟨areaIndex (1,5,9),true,(42783/200000)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,3,4),false,(682437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[282, 301, 319, 43, 15, 46, 285],⟨areaIndex (7,8,9),true,(261/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[282, 25, 14, 323, 330, 314],⟨areaIndex (1,3,7),true,(24883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[223, 294, 23, 324, 282, 42],⟨areaIndex (0,5,7),false,(341139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[224, 295, 24, 325, 330, 276, 41],⟨areaIndex (1,5,7),false,(748001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[225, 296, 25, 326, 329, 12],⟨areaIndex (2,3,7),true,(93071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[281, 306, 315, 25, 318, 14],⟨areaIndex (3,4,8),true,(64301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[280, 30, 16, 4, 333, 41, 327],⟨areaIndex (0,5,7),true,(25943/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[281, 31, 17, 5, 321, 310, 34],⟨areaIndex (2,7,9),true,(4753/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[282, 2, 318, 19, 335, 43, 329],⟨areaIndex (0,5,8),true,(3879/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[283, 3, 319, 20, 323, 312, 36],⟨areaIndex (2,8,9),true,(50109/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(50109/500000)⟩, ⟨areaIndex (0,5,8),true,(3879/31250)⟩, ⟨areaIndex (2,7,9),true,(4753/50000)⟩,
   ⟨areaIndex (0,5,7),true,(25943/125000)⟩, ⟨areaIndex (3,4,8),true,(64301/500000)⟩, ⟨areaIndex (2,3,7),true,(93071/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(748001/1000000)⟩, ⟨areaIndex (0,5,7),false,(341139/500000)⟩, ⟨areaIndex (1,3,7),true,(24883/250000)⟩,
   ⟨areaIndex (7,8,9),true,(261/2500)⟩, ⟨areaIndex (2,3,4),false,(682437/1000000)⟩, ⟨areaIndex (1,5,9),true,(42783/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[278, 298, 304, 4, 335, 46, 40],⟨areaIndex (0,2,8),true,(255317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[15, 296, 302, 35, 19, 312, 1],⟨areaIndex (2,7,8),true,(16337/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[14, 34, 303, 307, 280, 15],⟨areaIndex (4,5,7),false,(46477/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 296, 299, 301, 292, 10],⟨areaIndex (0,5,8),false,(102483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[1, 297, 300, 302, 48, 43, 29],⟨areaIndex (0,8,9),true,(5849/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 298, 301, 303, 287, 11],⟨areaIndex (1,5,8),false,(5661/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 299, 302, 304, 49, 17, 30],⟨areaIndex (1,8,9),true,(228981/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 336, 318],⟨areaIndex (0,2,4),true,(441317/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[340, 11, 313],⟨areaIndex (0,3,5),true,(49193/125000)⟩⟩, .regular ⟨.polynomial 37,[338, 4, 303],⟨areaIndex (0,4,9),true,(10499/25000)⟩⟩,
   .regular ⟨.polynomial 38,[330, 3, 304],⟨areaIndex (1,4,9),true,(414981/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 39, 45],⟨areaIndex (2,3,4),true,(182399/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(182399/500000)⟩, ⟨areaIndex (1,4,9),true,(414981/1000000)⟩, ⟨areaIndex (0,4,9),true,(10499/25000)⟩,
   ⟨areaIndex (0,3,5),true,(49193/125000)⟩, ⟨areaIndex (0,2,4),true,(441317/1000000)⟩, ⟨areaIndex (1,8,9),true,(228981/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(5661/10000)⟩, ⟨areaIndex (0,8,9),true,(5849/25000)⟩, ⟨areaIndex (0,5,8),false,(102483/200000)⟩,
   ⟨areaIndex (4,5,7),false,(46477/100000)⟩, ⟨areaIndex (2,7,8),true,(16337/125000)⟩, ⟨areaIndex (0,2,8),true,(255317/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[17, 10, 314],⟨areaIndex (2,3,8),true,(316767/1000000)⟩⟩, .regular ⟨.polynomial 4,[17, 317, 311],⟨areaIndex (3,4,5),true,(157301/500000)⟩⟩,
   .regular ⟨.polynomial 44,[354, 5, 351, 349, 258],⟨areaIndex (0,2,5),true,(202773/1000000)⟩⟩, .regular ⟨.polynomial 45,[352, 51, 351, 6, 259],⟨areaIndex (0,5,9),true,(37343/200000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 49, 340, 339, 297],⟨areaIndex (1,2,3),true,(146739/1000000)⟩⟩, .regular ⟨.polynomial 47,[39, 330, 341, 5, 304],⟨areaIndex (2,4,9),true,(27897/250000)⟩⟩,
   .regular ⟨.polynomial 5,[353, 34, 351, 331, 28],⟨areaIndex (0,3,9),true,(22117/100000)⟩⟩, .regular ⟨.polynomial 61,[354, 321, 351, 6, 250],⟨areaIndex (2,3,7),true,(18621/200000)⟩⟩,
   .regular ⟨.polynomial 6,[353, 322, 352, 24, 251],⟨areaIndex (3,4,7),true,(3243/25000)⟩⟩, .regular ⟨.polynomial 55,[4, 37, 344, 334, 31],⟨areaIndex (1,3,9),true,(8123/50000)⟩⟩,
   .regular ⟨.polynomial 7,[345, 333, 342, 10, 308],⟨areaIndex (3,4,8),true,(32151/250000)⟩⟩, .regular ⟨.polynomial 9,[322, 4, 318, 14, 38, 355, 314],⟨areaIndex (5,7,9),true,(7459/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(7459/50000)⟩, ⟨areaIndex (3,4,8),true,(32151/250000)⟩, ⟨areaIndex (1,3,9),true,(8123/50000)⟩,
   ⟨areaIndex (3,4,7),true,(3243/25000)⟩, ⟨areaIndex (2,3,7),true,(18621/200000)⟩, ⟨areaIndex (0,3,9),true,(22117/100000)⟩,
   ⟨areaIndex (2,4,9),true,(27897/250000)⟩, ⟨areaIndex (1,2,3),true,(146739/1000000)⟩, ⟨areaIndex (0,5,9),true,(37343/200000)⟩,
   ⟨areaIndex (0,2,5),true,(202773/1000000)⟩, ⟨areaIndex (3,4,5),true,(157301/500000)⟩, ⟨areaIndex (2,3,8),true,(316767/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 58,[33, 15, 19, 329, 49, 328, 36],⟨areaIndex (0,7,8),true,(35837/250000)⟩⟩, .regular ⟨.polynomial 13,[47, 329, 336, 347, 345, 341, 303],⟨areaIndex (1,2,8),true,(22563/100000)⟩⟩,
   .regular ⟨.polynomial 14,[46, 330, 322, 348, 346, 331, 304],⟨areaIndex (1,7,8),true,(78109/500000)⟩⟩, .regular ⟨.polynomial 51,[322, 343, 29, 13, 9, 332, 39],⟨areaIndex (2,4,7),true,(142133/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[363, 326, 16, 29, 20, 332, 319],⟨areaIndex (2,5,8),true,(65953/500000)⟩⟩, .regular ⟨.polynomial 60,[45, 30, 19, 333, 10, 327, 320],⟨areaIndex (5,8,9),true,(29153/250000)⟩⟩,
   .regular ⟨.polynomial 18,[365, 325, 363, 32, 22, 331, 40],⟨areaIndex (0,7,9),true,(194103/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 326, 354, 33, 53, 332, 41],⟨areaIndex (1,7,9),true,(4319/25000)⟩⟩,
   .regular ⟨.polynomial 20,[361, 7, 328],⟨areaIndex (0,4,7),true,(82337/250000)⟩⟩, .regular ⟨.polynomial 21,[7, 353, 344],⟨areaIndex (1,2,4),true,(41163/100000)⟩⟩,
   .regular ⟨.polynomial 53,[42, 7, 336],⟨areaIndex (1,3,8),true,(279/800)⟩⟩, .regular ⟨.polynomial 22,[355, 8, 331],⟨areaIndex (1,4,7),true,(171109/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(171109/500000)⟩, ⟨areaIndex (1,3,8),true,(279/800)⟩, ⟨areaIndex (1,2,4),true,(41163/100000)⟩,
   ⟨areaIndex (0,4,7),true,(82337/250000)⟩, ⟨areaIndex (1,7,9),true,(4319/25000)⟩, ⟨areaIndex (0,7,9),true,(194103/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(29153/250000)⟩, ⟨areaIndex (2,5,8),true,(65953/500000)⟩, ⟨areaIndex (2,4,7),true,(142133/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(78109/500000)⟩, ⟨areaIndex (1,2,8),true,(22563/100000)⟩, ⟨areaIndex (0,7,8),true,(35837/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 24,[16, 8, 15],⟨areaIndex (2,3,4),true,(182479/500000)⟩⟩, .regular ⟨.polynomial 62,[17, 35, 339],⟨areaIndex (2,3,8),true,(316801/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[349, 9, 336],⟨areaIndex (2,4,5),true,(158953/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 343, 337],⟨areaIndex (3,4,5),true,(78651/250000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 341, 335],⟨areaIndex (3,4,9),true,(7893/25000)⟩⟩, .regular ⟨.polynomial 29,[339, 335, 11],⟨areaIndex (4,5,9),true,(75653/250000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(575933/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(22513/40000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (3,5,9),false,(563941/1000000)⟩⟩, .support 57 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [367, 0] ⟨areaIndex (1,5,9),true,(10697/50000)⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,3,4),false,(341047/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[339, 358, 376, 46, 16, 49, 342],⟨areaIndex (7,8,9),true,(104463/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(104463/1000000)⟩, ⟨areaIndex (2,3,4),false,(341047/500000)⟩, ⟨areaIndex (1,5,9),true,(10697/50000)⟩,
   ⟨areaIndex (3,5,9),false,(563941/1000000)⟩, ⟨areaIndex (4,5,9),false,(22513/40000)⟩, ⟨areaIndex (3,4,9),false,(575933/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(75653/250000)⟩, ⟨areaIndex (3,4,9),true,(7893/25000)⟩, ⟨areaIndex (3,4,5),true,(78651/250000)⟩,
   ⟨areaIndex (2,4,5),true,(158953/500000)⟩, ⟨areaIndex (2,3,8),true,(316801/1000000)⟩, ⟨areaIndex (2,3,4),true,(182479/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,3, false⟩,[339, 27, 15, 380, 387, 371],⟨areaIndex (1,3,7),true,(99533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[280, 351, 24, 381, 339, 45],⟨areaIndex (0,5,7),false,(682269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[281, 352, 25, 382, 387, 333, 44],⟨areaIndex (1,5,7),false,(74799/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[282, 353, 26, 383, 386, 13],⟨areaIndex (2,3,7),true,(9311/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,3,4, false⟩,[283, 354, 27, 384, 385, 29],⟨areaIndex (3,4,7),true,(129721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[339, 364, 373, 27, 376, 16],⟨areaIndex (3,4,8),true,(128623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[338, 1, 18, 5, 391, 45, 385],⟨areaIndex (0,5,7),true,(208027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[339, 2, 19, 6, 379, 368, 37],⟨areaIndex (2,7,9),true,(95069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[340, 2, 376, 21, 393, 47, 387],⟨areaIndex (0,5,8),true,(124259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[341, 3, 377, 22, 381, 370, 39],⟨areaIndex (2,8,9),true,(401/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[336, 356, 362, 4, 393, 50, 43],⟨areaIndex (0,2,8),true,(10231/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 354, 360, 6, 21, 370, 1],⟨areaIndex (2,7,8),true,(130771/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(130771/1000000)⟩, ⟨areaIndex (0,2,8),true,(10231/40000)⟩, ⟨areaIndex (2,8,9),true,(401/4000)⟩,
   ⟨areaIndex (0,5,8),true,(124259/1000000)⟩, ⟨areaIndex (2,7,9),true,(95069/1000000)⟩, ⟨areaIndex (0,5,7),true,(208027/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(128623/1000000)⟩, ⟨areaIndex (3,4,7),true,(129721/1000000)⟩, ⟨areaIndex (2,3,7),true,(9311/100000)⟩,
   ⟨areaIndex (1,5,7),false,(74799/100000)⟩, ⟨areaIndex (0,5,7),false,(682269/1000000)⟩, ⟨areaIndex (1,3,7),true,(99533/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[15, 36, 361, 365, 338, 16],⟨areaIndex (4,5,7),false,(232371/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 354, 357, 359, 350, 11],⟨areaIndex (0,5,8),false,(512399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[1, 355, 358, 360, 52, 46, 31],⟨areaIndex (0,8,9),true,(58717/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 356, 359, 361, 345, 12],⟨areaIndex (1,5,8),false,(283041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 357, 360, 362, 53, 18, 32],⟨areaIndex (1,8,9),true,(229471/1000000)⟩⟩, .regular ⟨.polynomial 54,[6, 394, 376],⟨areaIndex (0,2,4),true,(17671/40000)⟩⟩,
   .regular ⟨.polynomial 2,[398, 11, 371],⟨areaIndex (0,3,5),true,(394027/1000000)⟩⟩, .regular ⟨.polynomial 37,[396, 4, 361],⟨areaIndex (0,4,9),true,(105217/250000)⟩⟩,
   .regular ⟨.polynomial 38,[388, 3, 362],⟨areaIndex (1,4,9),true,(415471/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 41, 16],⟨areaIndex (2,3,4),true,(91241/250000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 10, 372],⟨areaIndex (2,3,8),true,(316881/1000000)⟩⟩, .regular ⟨.polynomial 4,[17, 375, 369],⟨areaIndex (3,4,5),true,(314623/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(314623/1000000)⟩, ⟨areaIndex (2,3,8),true,(316881/1000000)⟩, ⟨areaIndex (2,3,4),true,(91241/250000)⟩,
   ⟨areaIndex (1,4,9),true,(415471/1000000)⟩, ⟨areaIndex (0,4,9),true,(105217/250000)⟩, ⟨areaIndex (0,3,5),true,(394027/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(17671/40000)⟩, ⟨areaIndex (1,8,9),true,(229471/1000000)⟩, ⟨areaIndex (1,5,8),false,(283041/500000)⟩,
   ⟨areaIndex (0,8,9),true,(58717/250000)⟩, ⟨areaIndex (0,5,8),false,(512399/1000000)⟩, ⟨areaIndex (4,5,7),false,(232371/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 42,[19, 373, 367],⟨areaIndex (3,4,9),true,(315721/1000000)⟩⟩, .regular ⟨.polynomial 44,[413, 6, 410, 408, 317],⟨areaIndex (0,2,5),true,(5073/25000)⟩⟩,
   .regular ⟨.polynomial 45,[411, 55, 410, 7, 318],⟨areaIndex (0,5,9),true,(186971/1000000)⟩⟩, .regular ⟨.polynomial 46,[41, 53, 399, 398, 356],⟨areaIndex (1,2,3),true,(146973/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 389, 400, 6, 363],⟨areaIndex (2,4,9),true,(55807/500000)⟩⟩, .regular ⟨.polynomial 48,[416, 24, 409, 400, 368],⟨areaIndex (1,3,7),true,(49767/500000)⟩⟩,
   .regular ⟨.polynomial 5,[413, 5, 411, 391, 31],⟨areaIndex (0,3,9),true,(44257/200000)⟩⟩, .regular ⟨.polynomial 61,[414, 381, 411, 8, 310],⟨areaIndex (2,3,7),true,(93123/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[413, 382, 412, 26, 311],⟨areaIndex (3,4,7),true,(32431/250000)⟩⟩, .regular ⟨.polynomial 55,[5, 8, 404, 394, 34],⟨areaIndex (1,3,9),true,(40663/250000)⟩⟩,
   .regular ⟨.polynomial 7,[405, 393, 402, 12, 368],⟨areaIndex (3,4,8),true,(8039/62500)⟩⟩, .regular ⟨.polynomial 9,[382, 4, 378, 16, 41, 415, 374],⟨areaIndex (5,7,9),true,(37329/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(37329/250000)⟩, ⟨areaIndex (3,4,8),true,(8039/62500)⟩, ⟨areaIndex (1,3,9),true,(40663/250000)⟩,
   ⟨areaIndex (3,4,7),true,(32431/250000)⟩, ⟨areaIndex (2,3,7),true,(93123/1000000)⟩, ⟨areaIndex (0,3,9),true,(44257/200000)⟩,
   ⟨areaIndex (1,3,7),true,(49767/500000)⟩, ⟨areaIndex (2,4,9),true,(55807/500000)⟩, ⟨areaIndex (1,2,3),true,(146973/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(186971/1000000)⟩, ⟨areaIndex (0,2,5),true,(5073/25000)⟩, ⟨areaIndex (3,4,9),true,(315721/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 58,[36, 17, 21, 389, 53, 388, 39],⟨areaIndex (0,7,8),true,(14373/100000)⟩⟩, .regular ⟨.polynomial 13,[51, 389, 396, 407, 405, 401, 363],⟨areaIndex (1,2,8),true,(225633/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 390, 382, 408, 406, 391, 364],⟨areaIndex (1,7,8),true,(156219/1000000)⟩⟩, .regular ⟨.polynomial 51,[382, 403, 31, 15, 10, 392, 42],⟨areaIndex (2,4,7),true,(1777/12500)⟩⟩,
   .regular ⟨.polynomial 59,[423, 386, 18, 31, 22, 392, 379],⟨areaIndex (2,5,8),true,(132037/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 32, 21, 393, 10, 387, 380],⟨areaIndex (5,8,9),true,(4671/40000)⟩⟩,
   .regular ⟨.polynomial 18,[425, 385, 423, 34, 24, 391, 43],⟨areaIndex (0,7,9),true,(6071/31250)⟩⟩, .regular ⟨.polynomial 52,[15, 386, 414, 35, 57, 392, 44],⟨areaIndex (1,7,9),true,(172891/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 412, 403],⟨areaIndex (1,2,4),true,(411633/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 6, 395],⟨areaIndex (1,3,8),true,(348753/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[414, 7, 390],⟨areaIndex (1,4,7),true,(342219/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 7, 14],⟨areaIndex (2,3,4),true,(365007/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(365007/1000000)⟩, ⟨areaIndex (1,4,7),true,(342219/1000000)⟩, ⟨areaIndex (1,3,8),true,(348753/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(411633/1000000)⟩, ⟨areaIndex (1,7,9),true,(172891/1000000)⟩, ⟨areaIndex (0,7,9),true,(6071/31250)⟩,
   ⟨areaIndex (5,8,9),true,(4671/40000)⟩, ⟨areaIndex (2,5,8),true,(132037/1000000)⟩, ⟨areaIndex (2,4,7),true,(1777/12500)⟩,
   ⟨areaIndex (1,7,8),true,(156219/1000000)⟩, ⟨areaIndex (1,2,8),true,(225633/1000000)⟩, ⟨areaIndex (0,7,8),true,(14373/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 62,[16, 36, 398],⟨areaIndex (2,3,8),true,(158447/500000)⟩⟩, .regular ⟨.polynomial 25,[408, 8, 395],⟨areaIndex (2,4,5),true,(318037/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 402, 396],⟨areaIndex (3,4,5),true,(4916/15625)⟩⟩, .regular ⟨.polynomial 27,[18, 400, 394],⟨areaIndex (3,4,9),true,(78931/250000)⟩⟩,
   .regular ⟨.polynomial 29,[398, 394, 10],⟨areaIndex (4,5,9),true,(12111/40000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(57577/100000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(562821/1000000)⟩⟩, .regular ⟨.polynomial 33,[4],⟨areaIndex (3,5,9),false,(563921/1000000)⟩⟩,
   .support 57 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [426, 0] ⟨areaIndex (1,5,9),true,(213949/1000000)⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (2,3,4),false,(681963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[398, 417, 435, 47, 15, 50, 401],⟨areaIndex (7,8,9),true,(52241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[338, 409, 22, 439, 397, 45],⟨areaIndex (0,5,7),false,(341133/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(341133/500000)⟩, ⟨areaIndex (7,8,9),true,(52241/500000)⟩, ⟨areaIndex (2,3,4),false,(681963/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(213949/1000000)⟩, ⟨areaIndex (3,5,9),false,(563921/1000000)⟩, ⟨areaIndex (4,5,9),false,(562821/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(57577/100000)⟩, ⟨areaIndex (4,5,9),true,(12111/40000)⟩, ⟨areaIndex (3,4,9),true,(78931/250000)⟩,
   ⟨areaIndex (3,4,5),true,(4916/15625)⟩, ⟨areaIndex (2,4,5),true,(318037/1000000)⟩, ⟨areaIndex (2,3,8),true,(158447/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[339, 410, 23, 440, 445, 391, 44],⟨areaIndex (1,5,7),false,(186997/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[340, 411, 24, 441, 444, 12],⟨areaIndex (2,3,7),true,(149/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[396, 421, 430, 24, 433, 14],⟨areaIndex (3,4,8),true,(128629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[395, 30, 16, 33, 448, 44, 442],⟨areaIndex (0,5,7),true,(208213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[396, 31, 17, 34, 436, 425, 35],⟨areaIndex (2,7,9),true,(2971/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[397, 2, 433, 19, 450, 46, 444],⟨areaIndex (0,5,8),true,(124309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[398, 3, 434, 20, 438, 427, 37],⟨areaIndex (2,8,9),true,(5013/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[393, 413, 419, 4, 450, 49, 41],⟨areaIndex (0,2,8),true,(5119/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 411, 417, 35, 19, 427, 1],⟨areaIndex (2,7,8),true,(130799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[13, 33, 418, 422, 395, 14],⟨areaIndex (4,5,7),false,(116183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 411, 414, 416, 50, 43, 27],⟨areaIndex (0,8,9),true,(117619/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[1, 412, 415, 417, 401, 10],⟨areaIndex (1,5,8),false,(566077/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(566077/1000000)⟩, ⟨areaIndex (0,8,9),true,(117619/500000)⟩, ⟨areaIndex (4,5,7),false,(116183/250000)⟩,
   ⟨areaIndex (2,7,8),true,(130799/1000000)⟩, ⟨areaIndex (0,2,8),true,(5119/20000)⟩, ⟨areaIndex (2,8,9),true,(5013/50000)⟩,
   ⟨areaIndex (0,5,8),true,(124309/1000000)⟩, ⟨areaIndex (2,7,9),true,(2971/31250)⟩, ⟨areaIndex (0,5,7),true,(208213/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(128629/1000000)⟩, ⟨areaIndex (2,3,7),true,(149/1600)⟩, ⟨areaIndex (1,5,7),false,(186997/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[2, 413, 416, 418, 51, 15, 28],⟨areaIndex (1,8,9),true,(229651/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 450, 432],⟨areaIndex (0,2,4),true,(8839/20000)⟩⟩,
   .regular ⟨.polynomial 2,[454, 10, 427],⟨areaIndex (0,3,5),true,(394213/1000000)⟩⟩, .regular ⟨.polynomial 37,[452, 4, 417],⟨areaIndex (0,4,9),true,(210619/500000)⟩⟩,
   .regular ⟨.polynomial 38,[444, 3, 418],⟨areaIndex (1,4,9),true,(415651/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 37, 44],⟨areaIndex (2,3,4),true,(365009/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 9, 428],⟨areaIndex (2,3,8),true,(79231/250000)⟩⟩, .regular ⟨.polynomial 4,[16, 431, 425],⟨areaIndex (3,4,5),true,(314629/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[468, 5, 465, 463, 372],⟨areaIndex (0,2,5),true,(6343/31250)⟩⟩, .regular ⟨.polynomial 45,[466, 50, 465, 6, 373],⟨areaIndex (0,5,9),true,(187063/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[37, 48, 454, 453, 411],⟨areaIndex (1,2,3),true,(73531/500000)⟩⟩, .regular ⟨.polynomial 47,[38, 444, 455, 5, 418],⟨areaIndex (2,4,9),true,(111621/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(111621/1000000)⟩, ⟨areaIndex (1,2,3),true,(73531/500000)⟩, ⟨areaIndex (0,5,9),true,(187063/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(6343/31250)⟩, ⟨areaIndex (3,4,5),true,(314629/1000000)⟩, ⟨areaIndex (2,3,8),true,(79231/250000)⟩,
   ⟨areaIndex (2,3,4),true,(365009/1000000)⟩, ⟨areaIndex (1,4,9),true,(415651/1000000)⟩, ⟨areaIndex (0,4,9),true,(210619/500000)⟩,
   ⟨areaIndex (0,3,5),true,(394213/1000000)⟩, ⟨areaIndex (0,2,4),true,(8839/20000)⟩, ⟨areaIndex (1,8,9),true,(229651/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 5,[467, 32, 465, 445, 26],⟨areaIndex (0,3,9),true,(221329/1000000)⟩⟩, .regular ⟨.polynomial 61,[468, 435, 465, 6, 364],⟨areaIndex (2,3,7),true,(9313/100000)⟩⟩,
   .regular ⟨.polynomial 6,[467, 436, 466, 23, 365],⟨areaIndex (3,4,7),true,(5189/40000)⟩⟩, .regular ⟨.polynomial 55,[4, 35, 458, 448, 29],⟨areaIndex (1,3,9),true,(6509/40000)⟩⟩,
   .regular ⟨.polynomial 9,[435, 3, 431, 13, 35, 468, 427],⟨areaIndex (5,7,9),true,(149369/1000000)⟩⟩, .regular ⟨.polynomial 58,[30, 14, 18, 442, 46, 441, 33],⟨areaIndex (0,7,8),true,(2248/15625)⟩⟩,
   .regular ⟨.polynomial 14,[43, 442, 434, 460, 458, 443, 416],⟨areaIndex (1,7,8),true,(7811/50000)⟩⟩, .regular ⟨.polynomial 51,[434, 455, 26, 11, 7, 444, 35],⟨areaIndex (2,4,7),true,(142169/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[475, 438, 14, 26, 18, 444, 431],⟨areaIndex (2,5,8),true,(33021/250000)⟩⟩, .regular ⟨.polynomial 60,[41, 27, 17, 445, 8, 439, 432],⟨areaIndex (5,8,9),true,(116839/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[477, 437, 475, 29, 20, 443, 36],⟨areaIndex (0,7,9),true,(6073/31250)⟩⟩, .regular ⟨.polynomial 52,[12, 438, 466, 30, 50, 444, 37],⟨areaIndex (1,7,9),true,(172939/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(172939/1000000)⟩, ⟨areaIndex (0,7,9),true,(6073/31250)⟩, ⟨areaIndex (5,8,9),true,(116839/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(33021/250000)⟩, ⟨areaIndex (2,4,7),true,(142169/1000000)⟩, ⟨areaIndex (1,7,8),true,(7811/50000)⟩,
   ⟨areaIndex (0,7,8),true,(2248/15625)⟩, ⟨areaIndex (5,7,9),true,(149369/1000000)⟩, ⟨areaIndex (1,3,9),true,(6509/40000)⟩,
   ⟨areaIndex (3,4,7),true,(5189/40000)⟩, ⟨areaIndex (2,3,7),true,(9313/100000)⟩, ⟨areaIndex (0,3,9),true,(221329/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 53,[66, 5, 446],⟨areaIndex (1,3,8),true,(174377/500000)⟩⟩, .regular ⟨.polynomial 22,[465, 6, 441],⟨areaIndex (1,4,7),true,(17111/50000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 6, 11],⟨areaIndex (2,3,4),true,(11407/31250)⟩⟩, .regular ⟨.polynomial 62,[13, 30, 449],⟨areaIndex (2,3,8),true,(316929/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[459, 7, 446],⟨areaIndex (2,4,5),true,(79521/250000)⟩⟩, .regular ⟨.polynomial 27,[14, 450, 444],⟨areaIndex (3,4,9),true,(12629/40000)⟩⟩,
   .regular ⟨.polynomial 29,[448, 444, 8],⟨areaIndex (4,5,9),true,(302839/1000000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(287853/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(28141/50000)⟩⟩, .regular ⟨.polynomial 33,[25],⟨areaIndex (3,5,9),false,(140979/250000)⟩⟩,
   .support 57 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [476, 0] ⟨areaIndex (1,5,9),true,(3343/15625)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (2,3,4),false,(170479/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(170479/250000)⟩, ⟨areaIndex (1,5,9),true,(3343/15625)⟩, ⟨areaIndex (3,5,9),false,(140979/250000)⟩,
   ⟨areaIndex (4,5,9),false,(28141/50000)⟩, ⟨areaIndex (3,4,9),false,(287853/500000)⟩, ⟨areaIndex (4,5,9),true,(302839/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(12629/40000)⟩, ⟨areaIndex (2,4,5),true,(79521/250000)⟩, ⟨areaIndex (2,3,8),true,(316929/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(11407/31250)⟩, ⟨areaIndex (1,4,7),true,(17111/50000)⟩, ⟨areaIndex (1,3,8),true,(174377/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[448, 467, 485, 40, 13, 43, 451],⟨areaIndex (7,8,9),true,(10449/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[388, 459, 19, 489, 494, 440, 37],⟨areaIndex (1,5,7),false,(747987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,3, false⟩,[389, 460, 20, 490, 493, 10],⟨areaIndex (2,3,7),true,(93131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[445, 470, 479, 73, 482, 12],⟨areaIndex (3,4,8),true,(128631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[444, 25, 14, 82, 497, 37, 491],⟨areaIndex (0,5,7),true,(52071/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[445, 1, 481, 16, 498, 38, 492],⟨areaIndex (0,5,8),true,(124329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[446, 2, 482, 17, 486, 475, 30],⟨areaIndex (2,8,9),true,(50131/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[441, 461, 467, 3, 498, 41, 34],⟨areaIndex (0,2,8),true,(256017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 459, 465, 29, 16, 475, 1],⟨areaIndex (2,7,8),true,(13081/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[11, 28, 466, 470, 443, 12],⟨areaIndex (4,5,7),false,(464729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[0, 459, 462, 464, 455, 58],⟨areaIndex (0,5,8),false,(512393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[1, 460, 463, 465, 43, 37, 24],⟨areaIndex (0,8,9),true,(11769/50000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(11769/50000)⟩, ⟨areaIndex (0,5,8),false,(512393/1000000)⟩, ⟨areaIndex (4,5,7),false,(464729/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13081/100000)⟩, ⟨areaIndex (0,2,8),true,(256017/1000000)⟩, ⟨areaIndex (2,8,9),true,(50131/500000)⟩,
   ⟨areaIndex (0,5,8),true,(124329/1000000)⟩, ⟨areaIndex (0,5,7),true,(52071/250000)⟩, ⟨areaIndex (3,4,8),true,(128631/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93131/1000000)⟩, ⟨areaIndex (1,5,7),false,(747987/1000000)⟩, ⟨areaIndex (7,8,9),true,(10449/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[2, 461, 464, 466, 450, 10],⟨areaIndex (1,5,8),false,(22643/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[3, 462, 465, 467, 44, 14, 25],⟨areaIndex (1,8,9),true,(229717/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 499, 481],⟨areaIndex (0,2,4),true,(442017/1000000)⟩⟩, .regular ⟨.polynomial 2,[503, 10, 476],⟨areaIndex (0,3,5),true,(98571/250000)⟩⟩,
   .regular ⟨.polynomial 37,[501, 4, 466],⟨areaIndex (0,4,9),true,(21069/50000)⟩⟩, .regular ⟨.polynomial 38,[493, 3, 467],⟨areaIndex (1,4,9),true,(415717/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 34, 39],⟨areaIndex (2,3,4),true,(14601/40000)⟩⟩, .regular ⟨.polynomial 40,[16, 10, 477],⟨areaIndex (2,3,8),true,(316941/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 480, 474],⟨areaIndex (3,4,5),true,(314631/1000000)⟩⟩, .regular ⟨.polynomial 44,[517, 5, 514, 512, 421],⟨areaIndex (0,2,5),true,(101499/500000)⟩⟩,
   .regular ⟨.polynomial 45,[515, 45, 514, 6, 422],⟨areaIndex (0,5,9),true,(93549/500000)⟩⟩, .regular ⟨.polynomial 46,[86, 43, 503, 502, 460],⟨areaIndex (1,2,3),true,(29419/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(29419/200000)⟩, ⟨areaIndex (0,5,9),true,(93549/500000)⟩, ⟨areaIndex (0,2,5),true,(101499/500000)⟩,
   ⟨areaIndex (3,4,5),true,(314631/1000000)⟩, ⟨areaIndex (2,3,8),true,(316941/1000000)⟩, ⟨areaIndex (2,3,4),true,(14601/40000)⟩,
   ⟨areaIndex (1,4,9),true,(415717/1000000)⟩, ⟨areaIndex (0,4,9),true,(21069/50000)⟩, ⟨areaIndex (0,3,5),true,(98571/250000)⟩,
   ⟨areaIndex (0,2,4),true,(442017/1000000)⟩, ⟨areaIndex (1,8,9),true,(229717/1000000)⟩, ⟨areaIndex (1,5,8),false,(22643/40000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[87, 493, 504, 5, 467],⟨areaIndex (2,4,9),true,(111623/1000000)⟩⟩, .regular ⟨.polynomial 5,[516, 31, 514, 494, 25],⟨areaIndex (0,3,9),true,(44269/200000)⟩⟩,
   .regular ⟨.polynomial 61,[517, 484, 514, 6, 413],⟨areaIndex (2,3,7),true,(93133/1000000)⟩⟩, .regular ⟨.polynomial 55,[3, 33, 506, 496, 27],⟨areaIndex (1,3,9),true,(2543/15625)⟩⟩,
   .regular ⟨.polynomial 9,[483, 2, 479, 12, 33, 516, 475],⟨areaIndex (5,7,9),true,(149389/1000000)⟩⟩, .regular ⟨.polynomial 58,[28, 13, 17, 490, 42, 489, 31],⟨areaIndex (0,7,8),true,(71963/500000)⟩⟩,
   .regular ⟨.polynomial 51,[481, 502, 73, 9, 5, 491, 32],⟨areaIndex (2,4,7),true,(142171/1000000)⟩⟩, .regular ⟨.polynomial 59,[522, 485, 12, 25, 16, 491, 478],⟨areaIndex (2,5,8),true,(132103/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[38, 26, 15, 492, 6, 486, 479],⟨areaIndex (5,8,9),true,(1826/15625)⟩⟩, .regular ⟨.polynomial 18,[524, 484, 522, 76, 18, 490, 33],⟨areaIndex (0,7,9),true,(194359/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 485, 513, 77, 97, 491, 34],⟨areaIndex (1,7,9),true,(43239/250000)⟩⟩, .regular ⟨.polynomial 24,[8, 4, 56],⟨areaIndex (2,3,4),true,(365029/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(365029/1000000)⟩, ⟨areaIndex (1,7,9),true,(43239/250000)⟩, ⟨areaIndex (0,7,9),true,(194359/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(1826/15625)⟩, ⟨areaIndex (2,5,8),true,(132103/1000000)⟩, ⟨areaIndex (2,4,7),true,(142171/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(71963/500000)⟩, ⟨areaIndex (5,7,9),true,(149389/1000000)⟩, ⟨areaIndex (1,3,9),true,(2543/15625)⟩,
   ⟨areaIndex (2,3,7),true,(93133/1000000)⟩, ⟨areaIndex (0,3,9),true,(44269/200000)⟩, ⟨areaIndex (2,4,9),true,(111623/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 62,[9, 27, 494],⟨areaIndex (2,3,8),true,(316943/1000000)⟩⟩, .regular ⟨.polynomial 25,[504, 5, 491],⟨areaIndex (2,4,5),true,(318103/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[492, 488, 5],⟨areaIndex (4,5,9),true,(18929/62500)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(575681/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19],⟨areaIndex (3,5,9),false,(281957/500000)⟩⟩, .support 57 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [519, 0] ⟨areaIndex (1,5,9),true,(213953/1000000)⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (2,3,4),false,(681897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[491, 510, 528, 35, 9, 86, 494],⟨areaIndex (7,8,9),true,(26123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,5, false⟩,[431, 502, 14, 532, 490, 33],⟨areaIndex (0,5,7),false,(136453/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,5, false⟩,[432, 503, 15, 533, 538, 484, 32],⟨areaIndex (1,5,7),false,(373993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[488, 513, 522, 116, 525, 10],⟨areaIndex (3,4,8),true,(16079/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[487, 68, 57, 125, 540, 31, 534],⟨areaIndex (0,5,7),true,(208311/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(208311/1000000)⟩, ⟨areaIndex (3,4,8),true,(16079/125000)⟩, ⟨areaIndex (1,5,7),false,(373993/500000)⟩,
   ⟨areaIndex (0,5,7),false,(136453/200000)⟩, ⟨areaIndex (7,8,9),true,(26123/250000)⟩, ⟨areaIndex (2,3,4),false,(681897/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(213953/1000000)⟩, ⟨areaIndex (3,5,9),false,(281957/500000)⟩, ⟨areaIndex (3,4,9),false,(575681/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(18929/62500)⟩, ⟨areaIndex (2,4,5),true,(318103/1000000)⟩, ⟨areaIndex (2,3,8),true,(316943/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[488, 69, 58, 126, 528, 517, 23],⟨areaIndex (2,7,9),true,(95073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[489, 2, 525, 60, 542, 33, 536],⟨areaIndex (0,5,8),true,(7771/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[490, 3, 526, 61, 530, 519, 25],⟨areaIndex (2,8,9),true,(100263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[485, 505, 511, 4, 542, 36, 29],⟨areaIndex (0,2,8),true,(256043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 503, 509, 73, 15, 519, 1],⟨areaIndex (2,7,8),true,(65407/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[12, 24, 510, 514, 487, 56],⟨areaIndex (4,5,7),false,(58091/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[0, 503, 506, 508, 37, 31, 20],⟨areaIndex (0,8,9),true,(117717/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[1, 504, 507, 509, 493, 9],⟨areaIndex (1,5,8),false,(283037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,9, false⟩,[2, 505, 508, 510, 38, 14, 21],⟨areaIndex (1,8,9),true,(11487/50000)⟩⟩, .regular ⟨.polynomial 54,[5, 542, 524],⟨areaIndex (0,2,4),true,(442043/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[546, 10, 519],⟨areaIndex (0,3,5),true,(394311/1000000)⟩⟩, .regular ⟨.polynomial 37,[544, 4, 509],⟨areaIndex (0,4,9),true,(210717/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(210717/500000)⟩, ⟨areaIndex (0,3,5),true,(394311/1000000)⟩, ⟨areaIndex (0,2,4),true,(442043/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(11487/50000)⟩, ⟨areaIndex (1,5,8),false,(283037/500000)⟩, ⟨areaIndex (0,8,9),true,(117717/500000)⟩,
   ⟨areaIndex (4,5,7),false,(58091/125000)⟩, ⟨areaIndex (2,7,8),true,(65407/500000)⟩, ⟨areaIndex (0,2,8),true,(256043/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(100263/1000000)⟩, ⟨areaIndex (0,5,8),true,(7771/62500)⟩, ⟨areaIndex (2,7,9),true,(95073/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[536, 3, 510],⟨areaIndex (1,4,9),true,(20787/50000)⟩⟩, .regular ⟨.polynomial 40,[34, 8, 519],⟨areaIndex (2,3,8),true,(316947/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[15, 522, 516],⟨areaIndex (3,4,5),true,(39329/125000)⟩⟩, .regular ⟨.polynomial 43,[521, 520, 19],⟨areaIndex (3,8,9),true,(72623/250000)⟩⟩,
   .regular ⟨.polynomial 46,[127, 36, 544, 543, 501],⟨areaIndex (1,2,3),true,(36777/250000)⟩⟩, .regular ⟨.polynomial 47,[128, 534, 545, 29, 508],⟨areaIndex (2,4,9),true,(13953/125000)⟩⟩,
   .regular ⟨.polynomial 5,[557, 72, 555, 535, 23],⟨areaIndex (0,3,9),true,(221351/1000000)⟩⟩, .regular ⟨.polynomial 61,[558, 525, 555, 5, 454],⟨areaIndex (2,3,7),true,(46567/500000)⟩⟩,
   .regular ⟨.polynomial 63,[512, 25, 10, 74, 557],⟨areaIndex (2,4,9),false,(41383/62500)⟩⟩, .regular ⟨.polynomial 9,[524, 2, 520, 10, 30, 557, 516],⟨areaIndex (5,7,9),true,(149397/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 11, 15, 531, 36, 530, 29],⟨areaIndex (0,7,8),true,(28789/200000)⟩⟩, .regular ⟨.polynomial 51,[522, 543, 22, 8, 5, 532, 30],⟨areaIndex (2,4,7),true,(35543/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(35543/250000)⟩, ⟨areaIndex (0,7,8),true,(28789/200000)⟩, ⟨areaIndex (5,7,9),true,(149397/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(41383/62500)⟩, ⟨areaIndex (2,3,7),true,(46567/500000)⟩, ⟨areaIndex (0,3,9),true,(221351/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(13953/125000)⟩, ⟨areaIndex (1,2,3),true,(36777/250000)⟩, ⟨areaIndex (3,8,9),true,(72623/250000)⟩,
   ⟨areaIndex (3,4,5),true,(39329/125000)⟩, ⟨areaIndex (2,3,8),true,(316947/1000000)⟩, ⟨areaIndex (1,4,9),true,(20787/50000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 64,[567, 526, 551, 22, 566, 532, 519],⟨areaIndex (1,5,8),true,(65101/500000)⟩⟩, .regular ⟨.polynomial 59,[564, 527, 37, 23, 15, 533, 520],⟨areaIndex (2,5,8),true,(132109/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[80, 24, 14, 534, 7, 528, 521],⟨areaIndex (5,8,9),true,(116873/1000000)⟩⟩, .regular ⟨.polynomial 18,[566, 526, 564, 26, 17, 532, 32],⟨areaIndex (0,7,9),true,(194369/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[564, 5, 534],⟨areaIndex (0,3,8),true,(65989/200000)⟩⟩, .regular ⟨.polynomial 62,[9, 24, 535],⟨areaIndex (2,3,8),true,(79237/250000)⟩⟩,
   .regular ⟨.polynomial 25,[545, 4, 532],⟨areaIndex (2,4,5),true,(318109/1000000)⟩⟩, .regular ⟨.polynomial 28,[540, 536, 9],⟨areaIndex (3,5,9),true,(335397/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[534, 530, 5],⟨areaIndex (4,5,9),true,(302873/1000000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (3,4,9),false,(71959/125000)⟩⟩,
   .regular ⟨.polynomial 33,[19],⟨areaIndex (3,5,9),false,(563913/1000000)⟩⟩, .regular ⟨.polynomial 66,[20],⟨areaIndex (2,3,5),false,(85671/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(85671/125000)⟩, ⟨areaIndex (3,5,9),false,(563913/1000000)⟩, ⟨areaIndex (3,4,9),false,(71959/125000)⟩,
   ⟨areaIndex (4,5,9),true,(302873/1000000)⟩, ⟨areaIndex (3,5,9),true,(335397/1000000)⟩, ⟨areaIndex (2,4,5),true,(318109/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(79237/250000)⟩, ⟨areaIndex (0,3,8),true,(65989/200000)⟩, ⟨areaIndex (0,7,9),true,(194369/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(116873/1000000)⟩, ⟨areaIndex (2,5,8),true,(132109/1000000)⟩, ⟨areaIndex (1,5,8),true,(65101/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 35,[5],⟨areaIndex (2,3,4),false,(681891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[533, 552, 570, 33, 9, 36, 536],⟨areaIndex (7,8,9),true,(52247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,4, false⟩,[473, 544, 15, 574, 28, 1, 553],⟨areaIndex (2,4,7),false,(76491/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[529, 554, 563, 157, 22, 527],⟨areaIndex (1,3,8),false,(659067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[530, 555, 564, 158, 529, 19],⟨areaIndex (2,8,9),false,(137063/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[523, 543, 549, 42, 7, 6],⟨areaIndex (3,8,9),false,(18971/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[0, 4, 547, 548, 525, 1],⟨areaIndex (2,7,9),false,(397021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,9, false⟩,[1, 5, 548, 549, 1],⟨areaIndex (3,7,9),false,(276781/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(276781/1000000)⟩, ⟨areaIndex (2,7,9),false,(397021/1000000)⟩, ⟨areaIndex (3,8,9),false,(18971/40000)⟩,
   ⟨areaIndex (2,8,9),false,(137063/250000)⟩, ⟨areaIndex (1,3,8),false,(659067/1000000)⟩, ⟨areaIndex (2,4,7),false,(76491/200000)⟩,
   ⟨areaIndex (7,8,9),true,(52247/500000)⟩, ⟨areaIndex (2,3,4),false,(681891/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(238490811/1562500000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (0,1,4),true,(1654/15625)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(105417/1000000)⟩, ⟨areaIndex (0,2,3),true,(6841144981/25000000000)⟩, ⟨areaIndex (0,3,4),false,(1324009189/1562500000)⟩,
   ⟨areaIndex (0,3,5),true,(394311/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(65989/200000)⟩,
   ⟨areaIndex (0,3,8),false,(589743/1000000)⟩, ⟨areaIndex (0,3,9),true,(221351/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(210717/500000)⟩, ⟨areaIndex (0,4,9),false,(343183387/390625000)⟩, ⟨areaIndex (0,5,7),false,(136453/200000)⟩,
   ⟨areaIndex (0,7,8),true,(28789/200000)⟩, ⟨areaIndex (0,7,8),false,(403743/1000000)⟩, ⟨areaIndex (1,2,4),true,(411633/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(765669/1000000)⟩, ⟨areaIndex (1,2,8),false,(579669/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(9535212991/20000000000)⟩, ⟨areaIndex (1,3,5),false,(1921102733/1953125000)⟩, ⟨areaIndex (1,3,8),true,(174377/500000)⟩,
   ⟨areaIndex (1,3,8),false,(659067/1000000)⟩, ⟨areaIndex (1,4,5),false,(586943/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(20787/50000)⟩, ⟨areaIndex (1,4,9),false,(13971/15625)⟩, ⟨areaIndex (1,5,8),true,(65101/500000)⟩,
   ⟨areaIndex (1,5,8),false,(283037/500000)⟩, ⟨areaIndex (2,3,5),true,(17152267569/40000000000)⟩, ⟨areaIndex (2,3,5),false,(85671/125000)⟩,
   ⟨areaIndex (2,3,7),true,(46567/500000)⟩, ⟨areaIndex (2,3,8),true,(79237/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(35543/250000)⟩, ⟨areaIndex (2,4,7),false,(76491/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(13953/125000)⟩, ⟨areaIndex (2,7,9),true,(95073/1000000)⟩, ⟨areaIndex (2,7,9),false,(397021/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(39329/125000)⟩, ⟨areaIndex (3,4,8),true,(16079/125000)⟩, ⟨areaIndex (3,4,8),false,(71383/200000)⟩,
   ⟨areaIndex (3,4,9),true,(12629/40000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(335397/1000000)⟩, ⟨areaIndex (3,5,9),false,(563913/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(61879/250000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(276781/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(72623/250000)⟩, ⟨areaIndex (3,8,9),false,(18971/40000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(302873/1000000)⟩, ⟨areaIndex (4,5,9),false,(28141/50000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(149397/1000000)⟩]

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
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmmmpmmmStage2
