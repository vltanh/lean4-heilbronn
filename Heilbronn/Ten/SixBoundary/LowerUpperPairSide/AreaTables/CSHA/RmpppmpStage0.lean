module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(589097/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((158757/500000),(107767/125000)), ((309849/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((84713/200000),(907/1000)), ((121299/1000000),(380229/500000)), ((52917/500000),(303281/500000)), ((168517/500000),(847387/1000000)), ((12322/15625),(1)), ((177419/1000000),(11651/15625))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(1768334/1953125)⟩, ⟨areaIndex (2,4,9),false,(5223658193/7812500000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(338709401/500000000)⟩, ⟨areaIndex (1,5,9),false,(3801103921/3906250000)⟩, ⟨areaIndex (1,4,5),false,(107767/125000)⟩,
   ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩, ⟨areaIndex (0,4,5),false,(94694970667/125000000000)⟩,
   ⟨areaIndex (0,3,5),false,(878701/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(86647690459/100000000000)⟩,
   ⟨areaIndex (0,1,9),false,(681449140919/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(518307935757/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(776614309871/1000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(158757/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(17103422399/125000000000)⟩, ⟨areaIndex (0,2,4),true,(169951230429/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1768334/1953125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (5223658193/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (338709401/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (3801103921/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (107767/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (94694970667/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (86647690459/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (681449140919/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (518307935757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (776614309871/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (158757/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17103422399/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (169951230429/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 1 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 1 4 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 9 1 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 0 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 9 0 2 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 9 1 3 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 0 1 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 1 2 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,3,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (2,8,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,5,7,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,0,5,8,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 1 7 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 3 4 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 0 3 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 7 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 7 1 2 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 4 7 1 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 4 8 0 2 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 9 0 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 7 9 2 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,2,3,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,5,8,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,5,7,8)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (2,3,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,4,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,2,3) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,5,7) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,2,7,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 0 9 2 3 4 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 5 0 1 3 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 5 0 3 7 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 5 0 4 8 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 4 8 0 2 3 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,4,5,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,5,7,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (2,3,5,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (2,4,5) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 0 3 2 5 7 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (2,5,7,8)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (2,3,5) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (2,3,8) 7

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 7 9 2 3 4 8

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (2,3,7,8)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (1,3,5) 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (1,3,8) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (2,5,9) 8

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 1 3 0 2 5 7

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 3 8 1 2 4 7

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (0,1,3,5)

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (0,3,7,8)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (1,3,5,8)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (2,5,7,9)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .fan (2,3,5) 7

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨2,0,1,5,7⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (2,3,5,8)

def clause112 : Clause := [(relation112.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 24, 15],⟨areaIndex (2,5,7),false,(179847/250000)⟩⟩, .regular ⟨.polynomial 0,[1, 28, 25],⟨areaIndex (5,7,9),false,(133347/250000)⟩⟩,
   .regular ⟨.polynomial 1,[65, 37, 63, 45, 14],⟨areaIndex (1,2,5),true,(26851/250000)⟩⟩, .regular ⟨.polynomial 2,[34, 28, 33, 30, 5],⟨areaIndex (2,7,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[60, 44, 59, 45, 18],⟨areaIndex (3,5,7),true,(116517/1000000)⟩⟩, .regular ⟨.polynomial 4,[37, 25, 35, 28, 8],⟨areaIndex (3,5,9),true,(108043/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 31, 55, 3, 10],⟨areaIndex (0,2,5),true,(97121/1000000)⟩⟩, .regular ⟨.polynomial 6,[36, 1, 32, 30, 9],⟨areaIndex (4,5,9),true,(102389/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[40, 24, 34, 3, 7],⟨areaIndex (3,5,8),true,(5239/50000)⟩⟩, .regular ⟨.polynomial 8,[60, 5, 56, 36, 7],⟨areaIndex (0,2,7),true,(97673/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[59, 44, 57, 45, 22],⟨areaIndex (5,7,9),true,(132789/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 3, 36, 31, 12],⟨areaIndex (3,5,9),true,(11077/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(11077/100000)⟩, ⟨areaIndex (5,7,9),true,(132789/1000000)⟩, ⟨areaIndex (0,2,7),true,(97673/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(5239/50000)⟩, ⟨areaIndex (4,5,9),true,(102389/1000000)⟩, ⟨areaIndex (0,2,5),true,(97121/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(108043/1000000)⟩, ⟨areaIndex (3,5,7),true,(116517/1000000)⟩, ⟨areaIndex (2,7,9),true,(93731/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(26851/250000)⟩, ⟨areaIndex (5,7,9),false,(133347/250000)⟩, ⟨areaIndex (2,5,7),false,(179847/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[39, 71, 1, 75, 8, 73, 12],⟨areaIndex (0,1,7),true,(109243/1000000)⟩⟩, .regular ⟨.polynomial 12,[45, 60, 1, 3, 43, 64, 13],⟨areaIndex (0,3,7),true,(55947/500000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 64, 37, 74, 55, 66, 19],⟨areaIndex (0,3,8),true,(114991/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 75, 50, 67, 53, 65, 20],⟨areaIndex (0,8,9),true,(116003/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 63, 53, 70, 56, 65, 28],⟨areaIndex (3,5,7),true,(34173/200000)⟩⟩, .regular ⟨.polynomial 16,[68, 56, 64, 58, 66, 57, 31],⟨areaIndex (5,7,9),true,(149927/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 62, 43, 58, 48, 55, 20],⟨areaIndex (1,7,9),true,(52201/500000)⟩⟩, .regular ⟨.polynomial 18,[12, 0, 46, 78, 70, 62, 23],⟨areaIndex (0,2,7),true,(117079/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3, 63, 57, 50, 60, 45, 26],⟨areaIndex (2,7,9),true,(26859/250000)⟩⟩, .regular ⟨.polynomial 20,[83, 39, 62, 73, 82, 42, 30],⟨areaIndex (1,4,8),true,(112823/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[67, 4, 50, 57, 66, 14, 22],⟨areaIndex (1,4,7),true,(24301/250000)⟩⟩, .regular ⟨.polynomial 22,[10, 9, 63],⟨areaIndex (0,1,3),true,(314137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(314137/1000000)⟩, ⟨areaIndex (1,4,7),true,(24301/250000)⟩, ⟨areaIndex (1,4,8),true,(112823/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(26859/250000)⟩, ⟨areaIndex (0,2,7),true,(117079/1000000)⟩, ⟨areaIndex (1,7,9),true,(52201/500000)⟩,
   ⟨areaIndex (5,7,9),true,(149927/1000000)⟩, ⟨areaIndex (3,5,7),true,(34173/200000)⟩, ⟨areaIndex (0,8,9),true,(116003/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(114991/1000000)⟩, ⟨areaIndex (0,3,7),true,(55947/500000)⟩, ⟨areaIndex (0,1,7),true,(109243/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[11, 71, 5],⟨areaIndex (0,1,9),true,(61329/200000)⟩⟩, .regular ⟨.polynomial 24,[5, 72, 4],⟨areaIndex (0,2,9),true,(63503/200000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 76, 17],⟨areaIndex (0,3,5),true,(312771/1000000)⟩⟩, .regular ⟨.polynomial 26,[67, 4, 49],⟨areaIndex (1,3,4),true,(70801/250000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 9, 45],⟨areaIndex (1,4,9),true,(147303/500000)⟩⟩, .regular ⟨.polynomial 28,[57, 8, 46],⟨areaIndex (2,4,9),true,(73359/250000)⟩⟩,
   .regular ⟨.polynomial 29,[83],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 30,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[65],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[47, 73, 19, 20, 7, 76, 63],⟨areaIndex (2,7,9),true,(23977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[46, 15, 81, 21, 47, 41],⟨areaIndex (0,5,7),false,(138979/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[47, 16, 82, 22, 92, 7, 55],⟨areaIndex (3,4,7),true,(15709/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(15709/125000)⟩, ⟨areaIndex (0,5,7),false,(138979/200000)⟩, ⟨areaIndex (2,7,9),true,(23977/200000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(73359/250000)⟩, ⟨areaIndex (1,4,9),true,(147303/500000)⟩, ⟨areaIndex (1,3,4),true,(70801/250000)⟩,
   ⟨areaIndex (0,3,5),true,(312771/1000000)⟩, ⟨areaIndex (0,2,9),true,(63503/200000)⟩, ⟨areaIndex (0,1,9),true,(61329/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[46, 2, 83, 16, 5, 36],⟨areaIndex (2,5,7),false,(72433/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[47, 3, 84, 17, 10, 69, 25],⟨areaIndex (3,5,7),true,(11191/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[48, 4, 85, 18, 91, 67, 30],⟨areaIndex (4,5,7),true,(6469/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[48, 30, 89, 24, 86, 58, 21],⟨areaIndex (7,8,9),true,(100449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[48, 58, 90, 92, 15, 11, 75],⟨areaIndex (1,8,9),true,(172557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[49, 59, 91, 93, 21, 69, 68],⟨areaIndex (2,7,8),true,(118789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[50, 60, 92, 94, 16, 12, 67],⟨areaIndex (2,8,9),true,(172783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[51, 61, 93, 95, 29, 7, 5],⟨areaIndex (3,7,8),true,(5093/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[9, 60, 92, 94, 107, 41, 88],⟨areaIndex (1,2,8),true,(94927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 7, 82, 85, 88, 75, 70],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 8, 73, 77, 109, 22, 107],⟨areaIndex (0,1,7),true,(161023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[48, 64, 1, 75, 2, 25, 6],⟨areaIndex (1,7,8),true,(5349/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(5349/40000)⟩, ⟨areaIndex (0,1,7),true,(161023/1000000)⟩, ⟨areaIndex (2,7,9),true,(18681/125000)⟩,
   ⟨areaIndex (1,2,8),true,(94927/1000000)⟩, ⟨areaIndex (3,7,8),true,(5093/40000)⟩, ⟨areaIndex (2,8,9),true,(172783/500000)⟩,
   ⟨areaIndex (2,7,8),true,(118789/1000000)⟩, ⟨areaIndex (1,8,9),true,(172557/500000)⟩, ⟨areaIndex (7,8,9),true,(100449/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(6469/40000)⟩, ⟨areaIndex (3,5,7),true,(11191/50000)⟩, ⟨areaIndex (2,5,7),false,(72433/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 64, 6, 74, 81, 71, 12],⟨areaIndex (3,4,8),true,(25619/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 65, 7, 75, 81, 11],⟨areaIndex (3,5,8),true,(147303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[13, 66, 8, 76, 80, 38, 69],⟨areaIndex (3,8,9),true,(48321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[14, 67, 9, 77, 21, 43, 68],⟨areaIndex (4,8,9),true,(127093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 68, 10, 78, 77, 34],⟨areaIndex (5,8,9),true,(33861/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[53, 35, 7, 80, 22, 27],⟨areaIndex (0,2,7),true,(143897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[54, 1, 11, 80, 54],⟨areaIndex (2,8,9),false,(42309/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 15, 9, 13, 88, 6, 75],⟨areaIndex (3,4,7),true,(128347/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 72],⟨areaIndex (1,3,5),true,(29087/40000)⟩⟩, .regular ⟨.polynomial 33,[73, 17],⟨areaIndex (1,5,9),true,(700299/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 74],⟨areaIndex (2,3,5),true,(29087/40000)⟩⟩, .regular ⟨.polynomial 35,[75, 19],⟨areaIndex (2,5,9),true,(700299/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(700299/1000000)⟩, ⟨areaIndex (2,3,5),true,(29087/40000)⟩, ⟨areaIndex (1,5,9),true,(700299/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(29087/40000)⟩, ⟨areaIndex (3,4,7),true,(128347/1000000)⟩, ⟨areaIndex (2,8,9),false,(42309/62500)⟩,
   ⟨areaIndex (0,2,7),true,(143897/1000000)⟩, ⟨areaIndex (5,8,9),true,(33861/250000)⟩, ⟨areaIndex (4,8,9),true,(127093/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(48321/500000)⟩, ⟨areaIndex (3,5,8),true,(147303/1000000)⟩, ⟨areaIndex (3,4,8),true,(25619/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[13, 46, 100],⟨areaIndex (0,1,3),true,(365917/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 108, 42],⟨areaIndex (0,1,9),true,(14337/40000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 109, 16],⟨areaIndex (0,2,9),true,(77269/200000)⟩⟩, .regular ⟨.polynomial 39,[48, 113, 13],⟨areaIndex (0,3,5),true,(177647/500000)⟩⟩,
   .regular ⟨.polynomial 40,[114, 48, 11],⟨areaIndex (0,5,9),true,(344447/1000000)⟩⟩, .regular ⟨.polynomial 41,[101, 17, 81],⟨areaIndex (1,5,7),true,(12789/40000)⟩⟩,
   .regular ⟨.polynomial 42,[97, 94, 10],⟨areaIndex (2,3,4),true,(314347/1000000)⟩⟩, .regular ⟨.polynomial 43,[93, 25, 83],⟨areaIndex (2,5,7),true,(304789/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[68, 0, 22],⟨areaIndex (5,7,9),false,(451151/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 23, 29],⟨areaIndex (2,8,9),true,(184343/500000)⟩⟩,
   .regular ⟨.polynomial 45,[133, 10, 39, 113, 80],⟨areaIndex (1,2,5),true,(131231/1000000)⟩⟩, .regular ⟨.polynomial 46,[40, 25, 8, 3, 71],⟨areaIndex (0,2,7),true,(11007/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(11007/62500)⟩, ⟨areaIndex (1,2,5),true,(131231/1000000)⟩, ⟨areaIndex (2,8,9),true,(184343/500000)⟩,
   ⟨areaIndex (5,7,9),false,(451151/1000000)⟩, ⟨areaIndex (2,5,7),true,(304789/1000000)⟩, ⟨areaIndex (2,3,4),true,(314347/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(12789/40000)⟩, ⟨areaIndex (0,5,9),true,(344447/1000000)⟩, ⟨areaIndex (0,3,5),true,(177647/500000)⟩,
   ⟨areaIndex (0,2,9),true,(77269/200000)⟩, ⟨areaIndex (0,1,9),true,(14337/40000)⟩, ⟨areaIndex (0,1,3),true,(365917/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[41, 2, 9, 98, 72],⟨areaIndex (0,2,8),true,(153297/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 93, 103, 96, 76],⟨areaIndex (3,5,9),true,(56299/500000)⟩⟩,
   .regular ⟨.polynomial 48,[132, 97, 127, 7, 41],⟨areaIndex (0,3,4),true,(165483/1000000)⟩⟩, .regular ⟨.polynomial 49,[4, 25, 18, 101, 43],⟨areaIndex (1,5,8),true,(47937/500000)⟩⟩,
   .regular ⟨.polynomial 6,[105, 2, 16, 99, 44],⟨areaIndex (4,5,9),true,(55611/500000)⟩⟩, .regular ⟨.polynomial 7,[18, 93, 103, 39, 40],⟨areaIndex (3,5,8),true,(38157/250000)⟩⟩,
   .regular ⟨.polynomial 50,[104, 60, 18, 94, 41],⟨areaIndex (5,8,9),true,(27291/200000)⟩⟩, .regular ⟨.polynomial 51,[14, 98, 126, 5, 10],⟨areaIndex (0,3,9),true,(47107/500000)⟩⟩,
   .regular ⟨.polynomial 10,[110, 3, 20, 100, 81],⟨areaIndex (3,5,9),true,(903/8000)⟩⟩, .regular ⟨.polynomial 17,[0, 125, 21, 121, 111, 15, 49],⟨areaIndex (1,7,9),true,(58081/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 51, 129, 11, 20, 14, 82],⟨areaIndex (0,1,7),true,(33987/200000)⟩⟩, .regular ⟨.polynomial 53,[8, 109, 34, 52, 135, 24, 50],⟨areaIndex (0,3,8),true,(164709/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(164709/1000000)⟩, ⟨areaIndex (0,1,7),true,(33987/200000)⟩, ⟨areaIndex (1,7,9),true,(58081/500000)⟩,
   ⟨areaIndex (3,5,9),true,(903/8000)⟩, ⟨areaIndex (0,3,9),true,(47107/500000)⟩, ⟨areaIndex (5,8,9),true,(27291/200000)⟩,
   ⟨areaIndex (3,5,8),true,(38157/250000)⟩, ⟨areaIndex (4,5,9),true,(55611/500000)⟩, ⟨areaIndex (1,5,8),true,(47937/500000)⟩,
   ⟨areaIndex (0,3,4),true,(165483/1000000)⟩, ⟨areaIndex (3,5,9),true,(56299/500000)⟩, ⟨areaIndex (0,2,8),true,(153297/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[103, 53, 131, 25, 4, 16, 84],⟨areaIndex (0,3,7),true,(33767/250000)⟩⟩, .regular ⟨.polynomial 55,[1, 25, 34, 54, 5, 111, 53],⟨areaIndex (0,8,9),true,(1041/6250)⟩⟩,
   .regular ⟨.polynomial 56,[126, 26, 105, 15, 125, 18, 54],⟨areaIndex (1,7,9),true,(116513/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 106, 27, 127, 130, 49, 91],⟨areaIndex (2,3,7),true,(50431/500000)⟩⟩,
   .regular ⟨.polynomial 58,[134, 49, 31, 116, 17, 32, 56],⟨areaIndex (1,4,7),true,(54857/500000)⟩⟩, .regular ⟨.polynomial 20,[28, 107, 32, 141, 150, 40, 98],⟨areaIndex (1,4,8),true,(4039/31250)⟩⟩,
   .regular ⟨.polynomial 59,[59, 38, 30, 142, 27, 108, 97],⟨areaIndex (2,4,8),true,(77681/500000)⟩⟩, .regular ⟨.polynomial 60,[32, 138, 27, 45, 60, 110, 102],⟨areaIndex (5,7,9),true,(84637/500000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 0, 115, 46, 121, 111, 60],⟨areaIndex (4,7,9),true,(106547/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 8, 133],⟨areaIndex (0,1,3),true,(398003/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 141, 7],⟨areaIndex (0,1,9),true,(47431/125000)⟩⟩, .regular ⟨.polynomial 62,[23, 10, 7],⟨areaIndex (0,2,3),true,(206021/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(206021/500000)⟩, ⟨areaIndex (0,1,9),true,(47431/125000)⟩, ⟨areaIndex (0,1,3),true,(398003/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(106547/1000000)⟩, ⟨areaIndex (5,7,9),true,(84637/500000)⟩, ⟨areaIndex (2,4,8),true,(77681/500000)⟩,
   ⟨areaIndex (1,4,8),true,(4039/31250)⟩, ⟨areaIndex (1,4,7),true,(54857/500000)⟩, ⟨areaIndex (2,3,7),true,(50431/500000)⟩,
   ⟨areaIndex (1,7,9),true,(116513/1000000)⟩, ⟨areaIndex (0,8,9),true,(1041/6250)⟩, ⟨areaIndex (0,3,7),true,(33767/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[24, 143, 50],⟨areaIndex (0,2,9),true,(1308/3125)⟩⟩, .regular ⟨.polynomial 25,[13, 147, 19],⟨areaIndex (0,3,5),true,(410337/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[148, 12, 19],⟨areaIndex (0,5,9),true,(79203/200000)⟩⟩, .regular ⟨.polynomial 27,[10, 12, 6],⟨areaIndex (1,4,9),true,(166387/500000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 52, 116],⟨areaIndex (1,5,7),true,(322599/1000000)⟩⟩, .regular ⟨.polynomial 65,[13, 129, 45],⟨areaIndex (2,3,4),true,(322209/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 128, 120],⟨areaIndex (2,4,5),true,(170681/500000)⟩⟩, .regular ⟨.polynomial 28,[131, 57, 10],⟨areaIndex (2,4,9),true,(69799/200000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,4,5),false,(677791/1000000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,4),false,(329319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,2,5, false⟩,[116, 60, 153, 34, 75, 106],⟨areaIndex (2,5,7),false,(529011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[117, 61, 154, 35, 32, 5, 127],⟨areaIndex (3,4,7),true,(34831/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(34831/250000)⟩, ⟨areaIndex (2,5,7),false,(529011/1000000)⟩, ⟨areaIndex (2,3,4),false,(329319/500000)⟩,
   ⟨areaIndex (2,4,5),false,(677791/1000000)⟩, ⟨areaIndex (2,4,9),true,(69799/200000)⟩, ⟨areaIndex (2,4,5),true,(170681/500000)⟩,
   ⟨areaIndex (2,3,4),true,(322209/1000000)⟩, ⟨areaIndex (1,5,7),true,(322599/1000000)⟩, ⟨areaIndex (1,4,9),true,(166387/500000)⟩,
   ⟨areaIndex (0,5,9),true,(79203/200000)⟩, ⟨areaIndex (0,3,5),true,(410337/1000000)⟩, ⟨areaIndex (0,2,9),true,(1308/3125)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[118, 62, 155, 36, 10, 49, 27],⟨areaIndex (3,5,7),true,(259251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[119, 63, 156, 37, 162, 6, 32],⟨areaIndex (4,5,7),true,(178191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[120, 64, 157, 38, 11, 50],⟨areaIndex (5,7,9),true,(179123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[120, 33, 161, 27, 158, 130, 0],⟨areaIndex (7,8,9),true,(109143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[120, 130, 162, 164, 17, 12, 54],⟨areaIndex (1,8,9),true,(191811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[121, 131, 163, 165, 17, 11, 54],⟨areaIndex (2,3,8),true,(382951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[122, 132, 164, 166, 42, 142, 46],⟨areaIndex (2,7,8),true,(64601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[123, 133, 165, 167, 18, 11, 55],⟨areaIndex (2,8,9),true,(400661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[124, 134, 166, 168, 31, 8, 7],⟨areaIndex (3,7,8),true,(30167/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[124, 38, 31, 167, 180, 46, 160],⟨areaIndex (1,2,8),true,(50123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[124, 9, 17, 158, 161, 148, 58],⟨areaIndex (2,7,9),true,(3751/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[13, 11, 147, 31, 88, 21, 172],⟨areaIndex (0,5,7),true,(37193/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(37193/125000)⟩, ⟨areaIndex (2,7,9),true,(3751/25000)⟩, ⟨areaIndex (1,2,8),true,(50123/500000)⟩,
   ⟨areaIndex (3,7,8),true,(30167/200000)⟩, ⟨areaIndex (2,8,9),true,(400661/1000000)⟩, ⟨areaIndex (2,7,8),true,(64601/500000)⟩,
   ⟨areaIndex (2,3,8),true,(382951/1000000)⟩, ⟨areaIndex (1,8,9),true,(191811/500000)⟩, ⟨areaIndex (7,8,9),true,(109143/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(179123/1000000)⟩, ⟨areaIndex (4,5,7),true,(178191/1000000)⟩, ⟨areaIndex (3,5,7),true,(259251/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[14, 12, 148, 32, 47, 36, 172],⟨areaIndex (0,7,8),true,(2897/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[89, 12, 53, 33, 184, 27, 182],⟨areaIndex (0,1,7),true,(195493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[90, 44, 148, 8, 51, 65],⟨areaIndex (1,5,8),true,(24161/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[124, 30, 4, 151, 5, 33, 10],⟨areaIndex (1,7,8),true,(146169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[17, 140, 9, 150, 93, 4],⟨areaIndex (0,5,8),true,(25339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[18, 141, 10, 151, 23, 148, 17],⟨areaIndex (3,4,8),true,(70719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[19, 142, 11, 152, 67, 17],⟨areaIndex (3,5,8),true,(173413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[20, 143, 12, 153, 23, 50, 34],⟨areaIndex (4,8,9),true,(150311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[21, 144, 13, 154, 68, 17],⟨areaIndex (5,8,9),true,(77301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[129, 18, 10, 61, 98, 32],⟨areaIndex (0,2,7),true,(187139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[130, 1, 14, 156, 130],⟨areaIndex (2,8,9),false,(328893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 19, 12, 16, 29, 5, 151],⟨areaIndex (3,4,7),true,(444/3125)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(444/3125)⟩, ⟨areaIndex (2,8,9),false,(328893/500000)⟩, ⟨areaIndex (0,2,7),true,(187139/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(77301/500000)⟩, ⟨areaIndex (4,8,9),true,(150311/1000000)⟩, ⟨areaIndex (3,5,8),true,(173413/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(70719/500000)⟩, ⟨areaIndex (0,5,8),true,(25339/250000)⟩, ⟨areaIndex (1,7,8),true,(146169/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(24161/250000)⟩, ⟨areaIndex (0,1,7),true,(195493/1000000)⟩, ⟨areaIndex (0,7,8),true,(2897/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[15, 148],⟨areaIndex (1,3,5),true,(150137/200000)⟩⟩, .regular ⟨.polynomial 34,[16, 149],⟨areaIndex (2,3,5),true,(150137/200000)⟩⟩,
   .regular ⟨.polynomial 35,[150, 22],⟨areaIndex (2,5,9),true,(708993/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 50, 175],⟨areaIndex (0,1,3),true,(423561/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[6, 51, 48],⟨areaIndex (0,2,3),true,(423069/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 184, 18],⟨areaIndex (0,2,9),true,(430179/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[54, 13, 11],⟨areaIndex (0,3,5),true,(219739/500000)⟩⟩, .regular ⟨.polynomial 68,[14, 18, 155],⟨areaIndex (0,5,7),true,(77559/250000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 54, 11],⟨areaIndex (0,5,9),true,(211259/500000)⟩⟩, .regular ⟨.polynomial 41,[18, 17, 157],⟨areaIndex (1,5,7),true,(335813/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[54, 170, 10],⟨areaIndex (2,3,4),true,(167971/500000)⟩⟩, .regular ⟨.polynomial 43,[169, 28, 159],⟨areaIndex (2,5,7),true,(157601/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(157601/500000)⟩, ⟨areaIndex (2,3,4),true,(167971/500000)⟩, ⟨areaIndex (1,5,7),true,(335813/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(211259/500000)⟩, ⟨areaIndex (0,5,7),true,(77559/250000)⟩, ⟨areaIndex (0,3,5),true,(219739/500000)⟩,
   ⟨areaIndex (0,2,9),true,(430179/1000000)⟩, ⟨areaIndex (0,2,3),true,(423069/1000000)⟩, ⟨areaIndex (0,1,3),true,(423561/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(708993/1000000)⟩, ⟨areaIndex (2,3,5),true,(150137/200000)⟩, ⟨areaIndex (1,3,5),true,(150137/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 0,[144, 0, 25],⟨areaIndex (5,7,9),false,(220073/500000)⟩⟩, .regular ⟨.polynomial 45,[208, 10, 114, 188, 155],⟨areaIndex (1,2,5),true,(33099/250000)⟩⟩,
   .regular ⟨.polynomial 46,[115, 27, 8, 2, 146],⟨areaIndex (0,2,7),true,(97999/500000)⟩⟩, .regular ⟨.polynomial 69,[10, 170, 8, 4, 115],⟨areaIndex (0,3,4),true,(206157/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 168, 178, 171, 42],⟨areaIndex (3,5,9),true,(14891/125000)⟩⟩, .regular ⟨.polynomial 70,[118, 165, 9, 175, 42],⟨areaIndex (0,5,8),true,(103587/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 23, 17, 176, 118],⟨areaIndex (1,5,8),true,(20457/200000)⟩⟩, .regular ⟨.polynomial 6,[48, 2, 16, 174, 119],⟨areaIndex (4,5,9),true,(29383/250000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 168, 178, 43, 45],⟨areaIndex (3,5,8),true,(88773/500000)⟩⟩, .regular ⟨.polynomial 50,[179, 42, 18, 169, 46],⟨areaIndex (5,8,9),true,(15613/100000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 173, 201, 5, 9],⟨areaIndex (0,3,9),true,(57223/500000)⟩⟩, .regular ⟨.polynomial 71,[12, 14, 178, 17, 52, 0, 123],⟨areaIndex (0,4,9),true,(243677/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(243677/1000000)⟩, ⟨areaIndex (0,3,9),true,(57223/500000)⟩, ⟨areaIndex (5,8,9),true,(15613/100000)⟩,
   ⟨areaIndex (3,5,8),true,(88773/500000)⟩, ⟨areaIndex (4,5,9),true,(29383/250000)⟩, ⟨areaIndex (1,5,8),true,(20457/200000)⟩,
   ⟨areaIndex (0,5,8),true,(103587/1000000)⟩, ⟨areaIndex (3,5,9),true,(14891/125000)⟩, ⟨areaIndex (0,3,4),true,(206157/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(97999/500000)⟩, ⟨areaIndex (1,2,5),true,(33099/250000)⟩, ⟨areaIndex (5,7,9),false,(220073/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 17,[7, 200, 21, 196, 186, 14, 124],⟨areaIndex (1,7,9),true,(7459/62500)⟩⟩, .regular ⟨.polynomial 72,[21, 13, 197, 126, 72, 11, 125],⟨areaIndex (0,1,7),true,(611/3125)⟩⟩,
   .regular ⟨.polynomial 53,[10, 184, 32, 127, 210, 24, 53],⟨areaIndex (0,3,8),true,(189509/1000000)⟩⟩, .regular ⟨.polynomial 73,[74, 185, 42, 128, 0, 15, 127],⟨areaIndex (0,7,8),true,(25221/200000)⟩⟩,
   .regular ⟨.polynomial 54,[179, 129, 207, 26, 5, 16, 160],⟨areaIndex (0,3,7),true,(145611/1000000)⟩⟩, .regular ⟨.polynomial 74,[213, 26, 33, 130, 5, 187, 56],⟨areaIndex (0,8,9),true,(48147/250000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 181, 27, 202, 205, 53, 166],⟨areaIndex (2,3,7),true,(10519/100000)⟩⟩, .regular ⟨.polynomial 58,[209, 53, 30, 191, 17, 31, 131],⟨areaIndex (1,4,7),true,(57991/500000)⟩⟩,
   .regular ⟨.polynomial 75,[27, 182, 30, 216, 133, 38, 173],⟨areaIndex (2,4,8),true,(10571/62500)⟩⟩, .regular ⟨.polynomial 60,[31, 212, 26, 46, 134, 184, 176],⟨areaIndex (5,7,9),true,(186617/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 0, 189, 47, 63, 185, 134],⟨areaIndex (4,7,9),true,(119507/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 6, 207],⟨areaIndex (0,1,3),true,(434131/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(434131/1000000)⟩, ⟨areaIndex (4,7,9),true,(119507/1000000)⟩, ⟨areaIndex (5,7,9),true,(186617/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(10571/62500)⟩, ⟨areaIndex (1,4,7),true,(57991/500000)⟩, ⟨areaIndex (2,3,7),true,(10519/100000)⟩,
   ⟨areaIndex (0,8,9),true,(48147/250000)⟩, ⟨areaIndex (0,3,7),true,(145611/1000000)⟩, ⟨areaIndex (0,7,8),true,(25221/200000)⟩,
   ⟨areaIndex (0,3,8),true,(189509/1000000)⟩, ⟨areaIndex (0,1,7),true,(611/3125)⟩, ⟨areaIndex (1,7,9),true,(7459/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[21, 7, 5],⟨areaIndex (0,2,3),true,(446799/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 216, 50],⟨areaIndex (0,2,9),true,(219519/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 20, 17],⟨areaIndex (0,3,5),true,(235321/500000)⟩⟩, .regular ⟨.polynomial 76,[223, 21, 189],⟨areaIndex (0,4,5),true,(289587/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[22, 12, 188],⟨areaIndex (0,5,7),true,(80673/250000)⟩⟩, .regular ⟨.polynomial 63,[23, 11, 19],⟨areaIndex (0,5,9),true,(90461/200000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 50, 190],⟨areaIndex (1,5,7),true,(170727/500000)⟩⟩, .regular ⟨.polynomial 65,[12, 203, 43],⟨areaIndex (2,3,4),true,(34027/100000)⟩⟩,
   .regular ⟨.polynomial 78,[144, 13, 32],⟨areaIndex (3,5,7),false,(30413/62500)⟩⟩, .regular ⟨.polynomial 66,[12, 203, 195],⟨areaIndex (2,4,5),true,(5549/15625)⟩⟩,
   .regular ⟨.polynomial 28,[206, 59, 11],⟨areaIndex (2,4,9),true,(362547/1000000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(289587/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(289587/1000000)⟩, ⟨areaIndex (2,4,9),true,(362547/1000000)⟩, ⟨areaIndex (2,4,5),true,(5549/15625)⟩,
   ⟨areaIndex (3,5,7),false,(30413/62500)⟩, ⟨areaIndex (2,3,4),true,(34027/100000)⟩, ⟨areaIndex (1,5,7),true,(170727/500000)⟩,
   ⟨areaIndex (0,5,9),true,(90461/200000)⟩, ⟨areaIndex (0,5,7),true,(80673/250000)⟩, ⟨areaIndex (0,4,5),true,(289587/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(235321/500000)⟩, ⟨areaIndex (0,2,9),true,(219519/500000)⟩, ⟨areaIndex (0,2,3),true,(446799/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(65973/100000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,4),false,(10076/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[192, 63, 229, 35, 34, 6, 202],⟨areaIndex (3,4,7),true,(150599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[193, 64, 230, 36, 12, 49, 34],⟨areaIndex (3,5,7),true,(69939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[194, 65, 231, 37, 12, 6, 32],⟨areaIndex (4,5,7),true,(186569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[195, 66, 232, 38, 11, 50],⟨areaIndex (5,7,9),true,(38559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[195, 33, 36, 27, 233, 205, 0],⟨areaIndex (7,8,9),true,(57261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[195, 205, 37, 239, 29, 23, 12],⟨areaIndex (1,7,8),true,(6137/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[196, 206, 38, 240, 19, 12, 54],⟨areaIndex (2,3,8),true,(403731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[197, 207, 39, 241, 42, 217, 45],⟨areaIndex (2,7,8),true,(66461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[198, 208, 40, 242, 29, 7, 6],⟨areaIndex (3,7,8),true,(162761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[197, 7, 16, 231, 234, 221, 56],⟨areaIndex (2,7,9),true,(18857/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(18857/125000)⟩, ⟨areaIndex (3,7,8),true,(162761/1000000)⟩, ⟨areaIndex (2,7,8),true,(66461/500000)⟩,
   ⟨areaIndex (2,3,8),true,(403731/1000000)⟩, ⟨areaIndex (1,7,8),true,(6137/40000)⟩, ⟨areaIndex (7,8,9),true,(57261/500000)⟩,
   ⟨areaIndex (5,7,9),true,(38559/200000)⟩, ⟨areaIndex (4,5,7),true,(186569/1000000)⟩, ⟨areaIndex (3,5,7),true,(69939/250000)⟩,
   ⟨areaIndex (3,4,7),true,(150599/1000000)⟩, ⟨areaIndex (2,3,4),false,(10076/15625)⟩, ⟨areaIndex (2,4,5),false,(65973/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[160, 8, 48, 29, 255, 24, 253],⟨areaIndex (0,1,7),true,(4231/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[161, 9, 49, 30, 161],⟨areaIndex (2,5,7),false,(261027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[162, 41, 220, 5, 48, 61],⟨areaIndex (1,5,8),true,(12861/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 211, 5, 221, 15, 22],⟨areaIndex (0,5,8),true,(6817/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 212, 6, 222, 20, 219, 13],⟨areaIndex (3,4,8),true,(14731/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 213, 7, 223, 63, 13],⟨areaIndex (3,5,8),true,(36713/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 214, 8, 224, 20, 13],⟨areaIndex (4,5,8),true,(193/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[5, 215, 9, 225, 20, 47, 32],⟨areaIndex (4,8,9),true,(161531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 216, 10, 226, 65, 14],⟨areaIndex (5,8,9),true,(80323/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[201, 15, 9, 57, 21, 31],⟨areaIndex (0,2,7),true,(100549/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 218],⟨areaIndex (1,3,5),true,(762611/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 219],⟨areaIndex (2,3,5),true,(762611/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(762611/1000000)⟩, ⟨areaIndex (1,3,5),true,(762611/1000000)⟩, ⟨areaIndex (0,2,7),true,(100549/500000)⟩,
   ⟨areaIndex (5,8,9),true,(80323/500000)⟩, ⟨areaIndex (4,8,9),true,(161531/1000000)⟩, ⟨areaIndex (4,5,8),true,(193/2000)⟩,
   ⟨areaIndex (3,5,8),true,(36713/200000)⟩, ⟨areaIndex (3,4,8),true,(14731/100000)⟩, ⟨areaIndex (0,5,8),true,(6817/62500)⟩,
   ⟨areaIndex (1,5,8),true,(12861/125000)⟩, ⟨areaIndex (2,5,7),false,(261027/500000)⟩, ⟨areaIndex (0,1,7),true,(4231/20000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 35,[220, 17],⟨areaIndex (2,5,9),true,(178593/250000)⟩⟩, .regular ⟨.polynomial 37,[12, 252, 48],⟨areaIndex (0,1,9),true,(211947/500000)⟩⟩,
   .regular ⟨.polynomial 67,[4, 45, 43],⟨areaIndex (0,2,3),true,(451899/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 254, 15],⟨areaIndex (0,2,9),true,(222477/500000)⟩⟩,
   .regular ⟨.polynomial 39,[49, 12, 10],⟨areaIndex (0,3,5),true,(241073/500000)⟩⟩, .regular ⟨.polynomial 68,[13, 49, 225],⟨areaIndex (0,5,7),true,(328177/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 48, 9],⟨areaIndex (0,5,9),true,(231153/500000)⟩⟩, .regular ⟨.polynomial 41,[16, 23, 227],⟨areaIndex (1,5,7),true,(349313/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[49, 240, 29],⟨areaIndex (2,3,4),true,(348789/1000000)⟩⟩, .regular ⟨.polynomial 79,[48, 239, 14],⟨areaIndex (2,4,5),true,(89659/250000)⟩⟩,
   .regular ⟨.polynomial 43,[240, 24, 230],⟨areaIndex (2,5,7),true,(159461/500000)⟩⟩, .regular ⟨.polynomial 45,[278, 10, 35, 258, 225],⟨areaIndex (1,2,5),true,(16817/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(16817/125000)⟩, ⟨areaIndex (2,5,7),true,(159461/500000)⟩, ⟨areaIndex (2,4,5),true,(89659/250000)⟩,
   ⟨areaIndex (2,3,4),true,(348789/1000000)⟩, ⟨areaIndex (1,5,7),true,(349313/1000000)⟩, ⟨areaIndex (0,5,9),true,(231153/500000)⟩,
   ⟨areaIndex (0,5,7),true,(328177/1000000)⟩, ⟨areaIndex (0,3,5),true,(241073/500000)⟩, ⟨areaIndex (0,2,9),true,(222477/500000)⟩,
   ⟨areaIndex (0,2,3),true,(451899/1000000)⟩, ⟨areaIndex (0,1,9),true,(211947/500000)⟩, ⟨areaIndex (2,5,9),true,(178593/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 69,[9, 239, 7, 3, 184],⟨areaIndex (0,3,4),true,(115873/500000)⟩⟩, .regular ⟨.polynomial 80,[8, 236, 56, 68, 40],⟨areaIndex (0,3,9),true,(63897/500000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 238, 248, 241, 36],⟨areaIndex (3,5,9),true,(123393/1000000)⟩⟩, .regular ⟨.polynomial 81,[228, 38, 39, 242, 15],⟨areaIndex (0,4,5),false,(181211/250000)⟩⟩,
   .regular ⟨.polynomial 70,[40, 236, 10, 246, 26],⟨areaIndex (0,5,8),true,(2201/20000)⟩⟩, .regular ⟨.polynomial 49,[5, 23, 18, 247, 189],⟨areaIndex (1,5,8),true,(105423/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 3, 17, 245, 190],⟨areaIndex (4,5,9),true,(122039/1000000)⟩⟩, .regular ⟨.polynomial 7,[19, 239, 249, 39, 29],⟨areaIndex (3,5,8),true,(185689/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 240, 250, 39, 30],⟨areaIndex (4,5,8),true,(24281/250000)⟩⟩, .regular ⟨.polynomial 50,[251, 39, 20, 241, 31],⟨areaIndex (5,8,9),true,(40401/250000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 15, 249, 18, 12, 8, 194],⟨areaIndex (0,4,9),true,(54787/200000)⟩⟩, .regular ⟨.polynomial 17,[8, 271, 22, 267, 257, 15, 195],⟨areaIndex (1,7,9),true,(60859/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(60859/500000)⟩, ⟨areaIndex (0,4,9),true,(54787/200000)⟩, ⟨areaIndex (5,8,9),true,(40401/250000)⟩,
   ⟨areaIndex (4,5,8),true,(24281/250000)⟩, ⟨areaIndex (3,5,8),true,(185689/1000000)⟩, ⟨areaIndex (4,5,9),true,(122039/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(105423/1000000)⟩, ⟨areaIndex (0,5,8),true,(2201/20000)⟩, ⟨areaIndex (0,4,5),false,(181211/250000)⟩,
   ⟨areaIndex (3,5,9),true,(123393/1000000)⟩, ⟨areaIndex (0,3,9),true,(63897/500000)⟩, ⟨areaIndex (0,3,4),true,(115873/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 18,[48, 0, 13, 22, 18, 271, 232],⟨areaIndex (0,2,7),true,(51629/250000)⟩⟩, .regular ⟨.polynomial 53,[12, 255, 32, 49, 281, 25, 48],⟨areaIndex (0,3,8),true,(6401/31250)⟩⟩,
   .regular ⟨.polynomial 73,[69, 256, 39, 50, 0, 15, 198],⟨areaIndex (0,7,8),true,(3473/25000)⟩⟩, .regular ⟨.polynomial 54,[250, 51, 278, 27, 13, 16, 231],⟨areaIndex (0,3,7),true,(30619/200000)⟩⟩,
   .regular ⟨.polynomial 74,[284, 27, 32, 52, 5, 258, 51],⟨areaIndex (0,8,9),true,(105111/500000)⟩⟩, .regular ⟨.polynomial 57,[17, 252, 28, 273, 276, 49, 237],⟨areaIndex (2,3,7),true,(107869/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[280, 49, 31, 262, 18, 51, 202],⟨areaIndex (1,4,7),true,(119663/1000000)⟩⟩, .regular ⟨.polynomial 75,[28, 10, 31, 287, 55, 38, 244],⟨areaIndex (2,4,8),true,(17921/100000)⟩⟩,
   .regular ⟨.polynomial 60,[32, 283, 27, 44, 56, 255, 247],⟨areaIndex (5,7,9),true,(49219/250000)⟩⟩, .regular ⟨.polynomial 61,[24, 0, 260, 45, 23, 256, 205],⟨areaIndex (4,7,9),true,(2559/20000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 6, 278],⟨areaIndex (0,1,3),true,(91529/200000)⟩⟩, .regular ⟨.polynomial 62,[10, 7, 5],⟨areaIndex (0,2,3),true,(11687/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(11687/25000)⟩, ⟨areaIndex (0,1,3),true,(91529/200000)⟩, ⟨areaIndex (4,7,9),true,(2559/20000)⟩,
   ⟨areaIndex (5,7,9),true,(49219/250000)⟩, ⟨areaIndex (2,4,8),true,(17921/100000)⟩, ⟨areaIndex (1,4,7),true,(119663/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(107869/1000000)⟩, ⟨areaIndex (0,8,9),true,(105111/500000)⟩, ⟨areaIndex (0,3,7),true,(30619/200000)⟩,
   ⟨areaIndex (0,7,8),true,(3473/25000)⟩, ⟨areaIndex (0,3,8),true,(6401/31250)⟩, ⟨areaIndex (0,2,7),true,(51629/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[11, 287, 48],⟨areaIndex (0,2,9),true,(112593/250000)⟩⟩, .regular ⟨.polynomial 25,[11, 20, 17],⟨areaIndex (0,3,5),true,(500571/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[294, 21, 17],⟨areaIndex (0,4,5),true,(150087/500000)⟩⟩, .regular ⟨.polynomial 77,[22, 12, 259],⟨areaIndex (0,5,7),true,(34197/100000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 11, 18],⟨areaIndex (0,5,9),true,(120469/250000)⟩⟩, .regular ⟨.polynomial 64,[23, 57, 261],⟨areaIndex (1,5,7),true,(43981/125000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 274, 63],⟨areaIndex (2,3,4),true,(87867/250000)⟩⟩, .regular ⟨.polynomial 78,[215, 13, 32],⟨areaIndex (3,5,7),false,(480209/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[12, 274, 23],⟨areaIndex (2,4,5),true,(184667/500000)⟩⟩, .regular ⟨.polynomial 28,[277, 57, 11],⟨areaIndex (2,4,9),true,(185903/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(150087/500000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(162133/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(162133/250000)⟩, ⟨areaIndex (0,2,5),true,(150087/500000)⟩, ⟨areaIndex (2,4,9),true,(185903/500000)⟩,
   ⟨areaIndex (2,4,5),true,(184667/500000)⟩, ⟨areaIndex (3,5,7),false,(480209/1000000)⟩, ⟨areaIndex (2,3,4),true,(87867/250000)⟩,
   ⟨areaIndex (1,5,7),true,(43981/125000)⟩, ⟨areaIndex (0,5,9),true,(120469/250000)⟩, ⟨areaIndex (0,5,7),true,(34197/100000)⟩,
   ⟨areaIndex (0,4,5),true,(150087/500000)⟩, ⟨areaIndex (0,3,5),true,(500571/1000000)⟩, ⟨areaIndex (0,2,9),true,(112593/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,4),false,(315333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[263, 61, 300, 24, 36, 6, 273],⟨areaIndex (3,4,7),true,(31559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[264, 62, 301, 25, 12, 50, 35],⟨areaIndex (3,5,7),true,(291039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[265, 63, 302, 26, 12, 6, 32],⟨areaIndex (4,5,7),true,(193899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[266, 64, 303, 27, 11, 51],⟨areaIndex (5,7,9),true,(50119/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[266, 33, 36, 27, 304, 276, 0],⟨areaIndex (7,8,9),true,(118053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[38, 33, 37, 310, 65, 23, 12],⟨areaIndex (1,7,8),true,(32353/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[39, 34, 38, 311, 19, 12, 55],⟨areaIndex (2,3,8),true,(419763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[40, 35, 39, 312, 31, 288, 45],⟨areaIndex (2,7,8),true,(34299/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[41, 36, 40, 313, 29, 7, 6],⟨areaIndex (3,7,8),true,(171507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[268, 7, 16, 302, 305, 292, 57],⟨areaIndex (2,7,9),true,(75681/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[231, 8, 48, 29, 326, 24, 324],⟨areaIndex (0,1,7),true,(221217/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(221217/1000000)⟩, ⟨areaIndex (2,7,9),true,(75681/500000)⟩, ⟨areaIndex (3,7,8),true,(171507/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(34299/250000)⟩, ⟨areaIndex (2,3,8),true,(419763/1000000)⟩, ⟨areaIndex (1,7,8),true,(32353/200000)⟩,
   ⟨areaIndex (7,8,9),true,(118053/1000000)⟩, ⟨areaIndex (5,7,9),true,(50119/250000)⟩, ⟨areaIndex (4,5,7),true,(193899/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(291039/1000000)⟩, ⟨areaIndex (3,4,7),true,(31559/200000)⟩, ⟨areaIndex (2,3,4),false,(315333/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[232, 9, 49, 30, 232],⟨areaIndex (2,5,7),false,(127023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[233, 41, 291, 5, 49, 62],⟨areaIndex (1,5,8),true,(52869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[1, 282, 5, 292, 15, 22],⟨areaIndex (0,5,8),true,(3673/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 283, 6, 293, 20, 290, 13],⟨areaIndex (3,4,8),true,(152169/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 284, 7, 294, 64, 13],⟨areaIndex (3,5,8),true,(192857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[4, 285, 8, 295, 20, 13],⟨areaIndex (4,5,8),true,(25773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[5, 286, 9, 296, 20, 47, 32],⟨areaIndex (4,8,9),true,(168837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 287, 10, 297, 66, 14],⟨areaIndex (5,8,9),true,(167451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[272, 15, 9, 57, 21, 31],⟨areaIndex (0,2,7),true,(104413/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 289],⟨areaIndex (1,3,5),true,(771357/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 290],⟨areaIndex (2,3,5),true,(771357/1000000)⟩⟩, .regular ⟨.polynomial 35,[291, 17],⟨areaIndex (2,5,9),true,(717903/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(717903/1000000)⟩, ⟨areaIndex (2,3,5),true,(771357/1000000)⟩, ⟨areaIndex (1,3,5),true,(771357/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(104413/500000)⟩, ⟨areaIndex (5,8,9),true,(167451/1000000)⟩, ⟨areaIndex (4,8,9),true,(168837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25773/250000)⟩, ⟨areaIndex (3,5,8),true,(192857/1000000)⟩, ⟨areaIndex (3,4,8),true,(152169/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3673/31250)⟩, ⟨areaIndex (1,5,8),true,(52869/500000)⟩, ⟨areaIndex (2,5,7),false,(127023/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[12, 323, 48],⟨areaIndex (0,1,9),true,(87187/200000)⟩⟩, .regular ⟨.polynomial 67,[4, 45, 43],⟨areaIndex (0,2,3),true,(46979/100000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 325, 15],⟨areaIndex (0,2,9),true,(113297/250000)⟩⟩, .regular ⟨.polynomial 39,[49, 12, 10],⟨areaIndex (0,3,5),true,(20609/40000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 49, 296],⟨areaIndex (0,5,7),true,(21841/62500)⟩⟩, .regular ⟨.polynomial 40,[14, 48, 9],⟨areaIndex (0,5,9),true,(495209/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 23, 298],⟨areaIndex (1,5,7),true,(360503/1000000)⟩⟩, .regular ⟨.polynomial 42,[49, 311, 29],⟨areaIndex (2,3,4),true,(44833/125000)⟩⟩,
   .regular ⟨.polynomial 79,[48, 310, 14],⟨areaIndex (2,4,5),true,(187651/500000)⟩⟩, .regular ⟨.polynomial 43,[311, 24, 301],⟨areaIndex (2,5,7),true,(80799/250000)⟩⟩,
   .regular ⟨.polynomial 45,[349, 10, 35, 329, 296],⟨areaIndex (1,2,5),true,(34107/250000)⟩⟩, .regular ⟨.polynomial 83,[0, 317, 330, 12, 287],⟨areaIndex (1,2,3),true,(46623/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(46623/500000)⟩, ⟨areaIndex (1,2,5),true,(34107/250000)⟩, ⟨areaIndex (2,5,7),true,(80799/250000)⟩,
   ⟨areaIndex (2,4,5),true,(187651/500000)⟩, ⟨areaIndex (2,3,4),true,(44833/125000)⟩, ⟨areaIndex (1,5,7),true,(360503/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(495209/1000000)⟩, ⟨areaIndex (0,5,7),true,(21841/62500)⟩, ⟨areaIndex (0,3,5),true,(20609/40000)⟩,
   ⟨areaIndex (0,2,9),true,(113297/250000)⟩, ⟨areaIndex (0,2,3),true,(46979/100000)⟩, ⟨areaIndex (0,1,9),true,(87187/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 69,[10, 311, 8, 4, 256],⟨areaIndex (0,3,4),true,(25191/100000)⟩⟩, .regular ⟨.polynomial 80,[9, 308, 57, 70, 41],⟨areaIndex (0,3,9),true,(1739/12500)⟩⟩,
   .regular ⟨.polynomial 4,[15, 310, 320, 313, 37],⟨areaIndex (3,5,9),true,(6373/50000)⟩⟩, .regular ⟨.polynomial 81,[300, 39, 40, 314, 16],⟨areaIndex (0,4,5),false,(702593/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[41, 308, 11, 318, 27],⟨areaIndex (0,5,8),true,(59453/500000)⟩⟩, .regular ⟨.polynomial 49,[6, 24, 19, 319, 261],⟨areaIndex (1,5,8),true,(1081/10000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 3, 18, 317, 262],⟨areaIndex (4,5,9),true,(126351/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 311, 321, 40, 30],⟨areaIndex (3,5,8),true,(97229/500000)⟩⟩,
   .regular ⟨.polynomial 82,[11, 312, 322, 40, 31],⟨areaIndex (4,5,8),true,(20837/200000)⟩⟩, .regular ⟨.polynomial 50,[323, 40, 21, 313, 32],⟨areaIndex (5,8,9),true,(168097/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[12, 68, 314, 20, 324, 66, 307],⟨areaIndex (2,7,8),true,(8829/62500)⟩⟩, .regular ⟨.polynomial 71,[15, 17, 322, 20, 14, 9, 267],⟨areaIndex (0,4,9),true,(299859/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(299859/1000000)⟩, ⟨areaIndex (2,7,8),true,(8829/62500)⟩, ⟨areaIndex (5,8,9),true,(168097/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20837/200000)⟩, ⟨areaIndex (3,5,8),true,(97229/500000)⟩, ⟨areaIndex (4,5,9),true,(126351/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1081/10000)⟩, ⟨areaIndex (0,5,8),true,(59453/500000)⟩, ⟨areaIndex (0,4,5),false,(702593/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(6373/50000)⟩, ⟨areaIndex (0,3,9),true,(1739/12500)⟩, ⟨areaIndex (0,3,4),true,(25191/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 17,[9, 344, 24, 340, 330, 17, 268],⟨areaIndex (1,7,9),true,(30911/250000)⟩⟩, .regular ⟨.polynomial 18,[50, 0, 15, 24, 20, 344, 305],⟨areaIndex (0,2,7),true,(216329/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 328, 34, 51, 354, 27, 50],⟨areaIndex (0,3,8),true,(13573/62500)⟩⟩, .regular ⟨.polynomial 73,[71, 329, 41, 52, 0, 17, 271],⟨areaIndex (0,7,8),true,(149843/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[323, 53, 351, 29, 14, 18, 304],⟨areaIndex (0,3,7),true,(159727/1000000)⟩⟩, .regular ⟨.polynomial 74,[357, 29, 34, 54, 5, 331, 53],⟨areaIndex (0,8,9),true,(112047/500000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 325, 30, 346, 349, 51, 310],⟨areaIndex (2,3,7),true,(21893/200000)⟩⟩, .regular ⟨.polynomial 58,[19, 51, 33, 335, 20, 53, 275],⟨areaIndex (1,4,7),true,(3069/25000)⟩⟩,
   .regular ⟨.polynomial 75,[30, 11, 33, 360, 57, 40, 317],⟨areaIndex (2,4,8),true,(189323/1000000)⟩⟩, .regular ⟨.polynomial 60,[34, 356, 29, 46, 58, 328, 320],⟨areaIndex (5,7,9),true,(205011/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[26, 0, 333, 47, 25, 329, 278],⟨areaIndex (4,7,9),true,(135071/1000000)⟩⟩, .regular ⟨.polynomial 22,[47, 6, 351],⟨areaIndex (0,1,3),true,(59243/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(59243/125000)⟩, ⟨areaIndex (4,7,9),true,(135071/1000000)⟩, ⟨areaIndex (5,7,9),true,(205011/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(189323/1000000)⟩, ⟨areaIndex (1,4,7),true,(3069/25000)⟩, ⟨areaIndex (2,3,7),true,(21893/200000)⟩,
   ⟨areaIndex (0,8,9),true,(112047/500000)⟩, ⟨areaIndex (0,3,7),true,(159727/1000000)⟩, ⟨areaIndex (0,7,8),true,(149843/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(13573/62500)⟩, ⟨areaIndex (0,2,7),true,(216329/1000000)⟩, ⟨areaIndex (1,7,9),true,(30911/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 62,[10, 7, 5],⟨areaIndex (0,2,3),true,(485521/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 360, 50],⟨areaIndex (0,2,9),true,(460691/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 21, 18],⟨areaIndex (0,3,5),true,(132633/250000)⟩⟩, .regular ⟨.polynomial 76,[367, 22, 18],⟨areaIndex (0,4,5),true,(316091/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[23, 12, 332],⟨areaIndex (0,5,7),true,(361749/1000000)⟩⟩, .regular ⟨.polynomial 63,[24, 11, 19],⟨areaIndex (0,5,9),true,(511097/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 59, 334],⟨areaIndex (1,5,7),true,(72573/200000)⟩⟩, .regular ⟨.polynomial 65,[12, 347, 65],⟨areaIndex (2,3,4),true,(18013/50000)⟩⟩,
   .regular ⟨.polynomial 66,[11, 346, 23],⟨areaIndex (2,4,5),true,(96627/250000)⟩⟩, .regular ⟨.polynomial 28,[349, 58, 10],⟨areaIndex (2,4,9),true,(379433/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[348, 23, 338],⟨areaIndex (2,5,7),true,(10227/31250)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(316091/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(316091/1000000)⟩, ⟨areaIndex (2,5,7),true,(10227/31250)⟩, ⟨areaIndex (2,4,9),true,(379433/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(96627/250000)⟩, ⟨areaIndex (2,3,4),true,(18013/50000)⟩, ⟨areaIndex (1,5,7),true,(72573/200000)⟩,
   ⟨areaIndex (0,5,9),true,(511097/1000000)⟩, ⟨areaIndex (0,5,7),true,(361749/1000000)⟩, ⟨areaIndex (0,4,5),true,(316091/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(132633/250000)⟩, ⟨areaIndex (0,2,9),true,(460691/1000000)⟩, ⟨areaIndex (0,2,3),true,(485521/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(31987/50000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(153373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[336, 63, 373, 24, 37, 6, 346],⟨areaIndex (3,4,7),true,(10217/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[337, 64, 374, 25, 12, 52, 36],⟨areaIndex (3,5,7),true,(37707/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[338, 65, 375, 26, 12, 7, 33],⟨areaIndex (4,5,7),true,(40519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[339, 66, 376, 27, 11, 53],⟨areaIndex (5,7,9),true,(207673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[339, 34, 37, 27, 377, 349, 0],⟨areaIndex (7,8,9),true,(121341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[39, 34, 38, 383, 67, 23, 12],⟨areaIndex (1,7,8),true,(169141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[40, 35, 39, 384, 19, 12, 57],⟨areaIndex (2,3,8),true,(1733/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[41, 36, 40, 385, 31, 361, 10],⟨areaIndex (2,7,8),true,(17787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 37, 41, 386, 29, 7, 6],⟨areaIndex (3,7,8),true,(179147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[341, 7, 16, 375, 378, 365, 59],⟨areaIndex (2,7,9),true,(151693/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(151693/1000000)⟩, ⟨areaIndex (3,7,8),true,(179147/1000000)⟩, ⟨areaIndex (2,7,8),true,(17787/125000)⟩,
   ⟨areaIndex (2,3,8),true,(1733/4000)⟩, ⟨areaIndex (1,7,8),true,(169141/1000000)⟩, ⟨areaIndex (7,8,9),true,(121341/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(207673/1000000)⟩, ⟨areaIndex (4,5,7),true,(40519/200000)⟩, ⟨areaIndex (3,5,7),true,(37707/125000)⟩,
   ⟨areaIndex (3,4,7),true,(10217/62500)⟩, ⟨areaIndex (2,3,4),false,(153373/250000)⟩, ⟨areaIndex (2,4,5),false,(31987/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[304, 8, 13, 29, 399, 24, 397],⟨areaIndex (0,1,7),true,(57613/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[305, 9, 14, 30, 305],⟨areaIndex (2,5,7),false,(495879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[306, 10, 15, 31, 306],⟨areaIndex (3,5,7),false,(470271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[307, 43, 365, 6, 52, 65],⟨areaIndex (1,5,8),true,(108341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[2, 356, 6, 366, 16, 23],⟨areaIndex (0,5,8),true,(63563/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 357, 7, 367, 21, 364, 14],⟨areaIndex (3,4,8),true,(7817/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 358, 8, 368, 67, 14],⟨areaIndex (3,5,8),true,(201239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 359, 9, 369, 22, 14],⟨areaIndex (4,5,8),true,(110483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[6, 360, 10, 370, 22, 49, 33],⟨areaIndex (4,8,9),true,(3509/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 361, 11, 371, 69, 15],⟨areaIndex (5,8,9),true,(173587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[346, 16, 10, 23, 22, 32],⟨areaIndex (0,2,7),true,(109741/500000)⟩⟩, .regular ⟨.polynomial 32,[12, 363],⟨areaIndex (1,3,5),true,(778997/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(778997/1000000)⟩, ⟨areaIndex (0,2,7),true,(109741/500000)⟩, ⟨areaIndex (5,8,9),true,(173587/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(3509/20000)⟩, ⟨areaIndex (4,5,8),true,(110483/1000000)⟩, ⟨areaIndex (3,5,8),true,(201239/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(7817/50000)⟩, ⟨areaIndex (0,5,8),true,(63563/500000)⟩, ⟨areaIndex (1,5,8),true,(108341/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(470271/1000000)⟩, ⟨areaIndex (2,5,7),false,(495879/1000000)⟩, ⟨areaIndex (0,1,7),true,(57613/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 34,[13, 364],⟨areaIndex (2,3,5),true,(778997/1000000)⟩⟩, .regular ⟨.polynomial 35,[365, 18],⟨areaIndex (2,5,9),true,(721191/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 45, 390],⟨areaIndex (0,1,3),true,(483179/1000000)⟩⟩, .regular ⟨.polynomial 37,[14, 398, 50],⟨areaIndex (0,1,9),true,(55887/125000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 47, 45],⟨areaIndex (0,2,3),true,(244337/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 400, 17],⟨areaIndex (0,2,9),true,(18567/40000)⟩⟩,
   .regular ⟨.polynomial 39,[51, 13, 11],⟨areaIndex (0,3,5),true,(545533/1000000)⟩⟩, .regular ⟨.polynomial 68,[14, 51, 371],⟨areaIndex (0,5,7),true,(369969/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 50, 10],⟨areaIndex (0,5,9),true,(524807/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 25, 373],⟨areaIndex (1,5,7),true,(185241/500000)⟩⟩,
   .regular ⟨.polynomial 42,[51, 386, 31],⟨areaIndex (2,3,4),true,(365937/1000000)⟩⟩, .regular ⟨.polynomial 79,[50, 385, 15],⟨areaIndex (2,4,5),true,(196403/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(196403/500000)⟩, ⟨areaIndex (2,3,4),true,(365937/1000000)⟩, ⟨areaIndex (1,5,7),true,(185241/500000)⟩,
   ⟨areaIndex (0,5,9),true,(524807/1000000)⟩, ⟨areaIndex (0,5,7),true,(369969/1000000)⟩, ⟨areaIndex (0,3,5),true,(545533/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(18567/40000)⟩, ⟨areaIndex (0,2,3),true,(244337/500000)⟩, ⟨areaIndex (0,1,9),true,(55887/125000)⟩,
   ⟨areaIndex (0,1,3),true,(483179/1000000)⟩, ⟨areaIndex (2,5,9),true,(721191/1000000)⟩, ⟨areaIndex (2,3,5),true,(778997/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[386, 26, 376],⟨areaIndex (2,5,7),true,(41037/125000)⟩⟩, .regular ⟨.polynomial 45,[424, 11, 37, 404, 371],⟨areaIndex (1,2,5),true,(139001/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[0, 392, 405, 13, 362],⟨areaIndex (1,2,3),true,(18859/200000)⟩⟩, .regular ⟨.polynomial 69,[10, 386, 8, 4, 331],⟨areaIndex (0,3,4),true,(135103/500000)⟩⟩,
   .regular ⟨.polynomial 80,[9, 383, 59, 73, 25],⟨areaIndex (0,3,9),true,(6047/40000)⟩⟩, .regular ⟨.polynomial 4,[16, 385, 395, 388, 39],⟨areaIndex (3,5,9),true,(132187/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[375, 41, 42, 389, 17],⟨areaIndex (0,4,5),false,(136777/200000)⟩⟩, .regular ⟨.polynomial 70,[43, 383, 11, 393, 29],⟨areaIndex (0,5,8),true,(128667/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 25, 20, 394, 336],⟨areaIndex (1,5,8),true,(22143/200000)⟩⟩, .regular ⟨.polynomial 6,[9, 3, 19, 392, 337],⟨areaIndex (4,5,9),true,(26239/200000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 386, 396, 42, 32],⟨areaIndex (3,5,8),true,(202671/1000000)⟩⟩, .regular ⟨.polynomial 82,[11, 387, 397, 42, 33],⟨areaIndex (4,5,8),true,(6979/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(6979/62500)⟩, ⟨areaIndex (3,5,8),true,(202671/1000000)⟩, ⟨areaIndex (4,5,9),true,(26239/200000)⟩,
   ⟨areaIndex (1,5,8),true,(22143/200000)⟩, ⟨areaIndex (0,5,8),true,(128667/1000000)⟩, ⟨areaIndex (0,4,5),false,(136777/200000)⟩,
   ⟨areaIndex (3,5,9),true,(132187/1000000)⟩, ⟨areaIndex (0,3,9),true,(6047/40000)⟩, ⟨areaIndex (0,3,4),true,(135103/500000)⟩,
   ⟨areaIndex (1,2,3),true,(18859/200000)⟩, ⟨areaIndex (1,2,5),true,(139001/1000000)⟩, ⟨areaIndex (2,5,7),true,(41037/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 50,[398, 42, 22, 388, 34],⟨areaIndex (5,8,9),true,(43551/250000)⟩⟩, .regular ⟨.polynomial 84,[12, 70, 389, 20, 399, 68, 382],⟨areaIndex (2,7,8),true,(74881/500000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 17, 397, 20, 14, 9, 342],⟨areaIndex (0,4,9),true,(324803/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 419, 25, 415, 405, 17, 343],⟨areaIndex (1,7,9),true,(125489/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 0, 15, 24, 20, 419, 380],⟨areaIndex (0,2,7),true,(113481/500000)⟩⟩, .regular ⟨.polynomial 72,[26, 16, 417, 53, 72, 15, 345],⟨areaIndex (0,1,7),true,(231779/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 404, 36, 54, 430, 29, 53],⟨areaIndex (0,3,8),true,(22977/100000)⟩⟩, .regular ⟨.polynomial 73,[74, 405, 44, 55, 0, 18, 347],⟨areaIndex (0,7,8),true,(161977/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[399, 56, 427, 31, 15, 19, 380],⟨areaIndex (0,3,7),true,(83651/500000)⟩⟩, .regular ⟨.polynomial 74,[433, 31, 36, 57, 6, 407, 56],⟨areaIndex (0,8,9),true,(119373/500000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 401, 32, 422, 425, 54, 386],⟨areaIndex (2,3,7),true,(347/3125)⟩⟩, .regular ⟨.polynomial 58,[20, 54, 35, 411, 21, 56, 351],⟨areaIndex (1,4,7),true,(12599/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(12599/100000)⟩, ⟨areaIndex (2,3,7),true,(347/3125)⟩, ⟨areaIndex (0,8,9),true,(119373/500000)⟩,
   ⟨areaIndex (0,3,7),true,(83651/500000)⟩, ⟨areaIndex (0,7,8),true,(161977/1000000)⟩, ⟨areaIndex (0,3,8),true,(22977/100000)⟩,
   ⟨areaIndex (0,1,7),true,(231779/1000000)⟩, ⟨areaIndex (0,2,7),true,(113481/500000)⟩, ⟨areaIndex (1,7,9),true,(125489/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(324803/1000000)⟩, ⟨areaIndex (2,7,8),true,(74881/500000)⟩, ⟨areaIndex (5,8,9),true,(43551/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 75,[31, 12, 35, 436, 60, 42, 393],⟨areaIndex (2,4,8),true,(100393/500000)⟩⟩, .regular ⟨.polynomial 60,[36, 432, 30, 49, 61, 404, 396],⟨areaIndex (5,7,9),true,(106521/500000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 0, 409, 50, 26, 405, 354],⟨areaIndex (4,7,9),true,(17723/125000)⟩⟩, .regular ⟨.polynomial 22,[9, 6, 427],⟨areaIndex (0,1,3),true,(492081/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 7, 5],⟨areaIndex (0,2,3),true,(63163/125000)⟩⟩, .regular ⟨.polynomial 24,[12, 436, 53],⟨areaIndex (0,2,9),true,(94331/200000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 22, 19],⟨areaIndex (0,3,5),true,(140277/250000)⟩⟩, .regular ⟨.polynomial 76,[443, 23, 19],⟨areaIndex (0,4,5),true,(333331/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[24, 12, 408],⟨areaIndex (0,5,7),true,(95911/250000)⟩⟩, .regular ⟨.polynomial 63,[25, 11, 20],⟨areaIndex (0,5,9),true,(541617/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[25, 62, 410],⟨areaIndex (1,5,7),true,(46607/125000)⟩⟩, .regular ⟨.polynomial 65,[12, 423, 68],⟨areaIndex (2,3,4),true,(45939/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(45939/125000)⟩, ⟨areaIndex (1,5,7),true,(46607/125000)⟩, ⟨areaIndex (0,5,9),true,(541617/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95911/250000)⟩, ⟨areaIndex (0,4,5),true,(333331/1000000)⟩, ⟨areaIndex (0,3,5),true,(140277/250000)⟩,
   ⟨areaIndex (0,2,9),true,(94331/200000)⟩, ⟨areaIndex (0,2,3),true,(63163/125000)⟩, ⟨areaIndex (0,1,3),true,(492081/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(17723/125000)⟩, ⟨areaIndex (5,7,9),true,(106521/500000)⟩, ⟨areaIndex (2,4,8),true,(100393/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 66,[11, 422, 24],⟨areaIndex (2,4,5),true,(8109/20000)⟩⟩, .regular ⟨.polynomial 28,[425, 61, 10],⟨areaIndex (2,4,9),true,(386477/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[424, 24, 414],⟨areaIndex (2,5,7),true,(167881/500000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(333331/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(79061/125000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(11891/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[412, 66, 449, 25, 38, 6, 422],⟨areaIndex (3,4,7),true,(168519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[413, 67, 450, 26, 12, 54, 37],⟨areaIndex (3,5,7),true,(62523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[414, 68, 451, 27, 12, 7, 34],⟨areaIndex (4,5,7),true,(212129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[415, 69, 452, 28, 11, 55],⟨areaIndex (5,7,9),true,(215029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[415, 35, 38, 27, 453, 425, 0],⟨areaIndex (7,8,9),true,(124909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[40, 35, 39, 459, 29, 23, 12],⟨areaIndex (1,7,8),true,(176833/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(176833/1000000)⟩, ⟨areaIndex (7,8,9),true,(124909/1000000)⟩, ⟨areaIndex (5,7,9),true,(215029/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(212129/1000000)⟩, ⟨areaIndex (3,5,7),true,(62523/200000)⟩, ⟨areaIndex (3,4,7),true,(168519/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(11891/20000)⟩, ⟨areaIndex (2,4,5),false,(79061/125000)⟩, ⟨areaIndex (0,2,5),true,(333331/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(167881/500000)⟩, ⟨areaIndex (2,4,9),true,(386477/1000000)⟩, ⟨areaIndex (2,4,5),true,(8109/20000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[41, 36, 40, 460, 19, 12, 59],⟨areaIndex (2,3,8),true,(445967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 37, 41, 461, 28, 6, 5],⟨areaIndex (3,7,8),true,(187291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[416, 6, 15, 450, 453, 440, 60],⟨areaIndex (2,7,9),true,(76001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[379, 7, 12, 28, 474, 23, 472],⟨areaIndex (0,1,7),true,(48147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[380, 8, 13, 29, 380],⟨areaIndex (2,5,7),false,(96669/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[381, 9, 14, 30, 381],⟨areaIndex (3,5,7),false,(230099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[382, 43, 440, 5, 52, 66],⟨areaIndex (1,5,8),true,(22187/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[383, 44, 441, 6, 383],⟨areaIndex (3,5,8),false,(368033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 432, 42, 442, 16, 23],⟨areaIndex (0,5,8),true,(4311/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 433, 43, 443, 21, 440, 14],⟨areaIndex (3,4,8),true,(160349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 434, 44, 444, 69, 14],⟨areaIndex (3,5,8),true,(52509/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 435, 45, 445, 22, 14],⟨areaIndex (4,5,8),true,(118827/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(118827/1000000)⟩, ⟨areaIndex (3,5,8),true,(52509/250000)⟩, ⟨areaIndex (3,4,8),true,(160349/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4311/31250)⟩, ⟨areaIndex (3,5,8),false,(368033/1000000)⟩, ⟨areaIndex (1,5,8),true,(22187/200000)⟩,
   ⟨areaIndex (3,5,7),false,(230099/500000)⟩, ⟨areaIndex (2,5,7),false,(96669/200000)⟩, ⟨areaIndex (0,1,7),true,(48147/200000)⟩,
   ⟨areaIndex (2,7,9),true,(76001/500000)⟩, ⟨areaIndex (3,7,8),true,(187291/1000000)⟩, ⟨areaIndex (2,3,8),true,(445967/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[7, 436, 46, 446, 22, 50, 33],⟨areaIndex (4,8,9),true,(182351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 437, 47, 447, 71, 15],⟨areaIndex (5,8,9),true,(180137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,2, false⟩,[422, 16, 11, 23, 22, 32],⟨areaIndex (0,2,7),true,(115437/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 439],⟨areaIndex (1,3,5),true,(787141/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 440],⟨areaIndex (2,3,5),true,(787141/1000000)⟩⟩, .regular ⟨.polynomial 35,[441, 18],⟨areaIndex (2,5,9),true,(724759/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 45, 466],⟨areaIndex (0,1,3),true,(501037/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 474, 51],⟨areaIndex (0,1,9),true,(57403/125000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 47, 45],⟨areaIndex (0,2,3),true,(15913/31250)⟩⟩, .regular ⟨.polynomial 38,[6, 476, 18],⟨areaIndex (0,2,9),true,(118969/250000)⟩⟩,
   .regular ⟨.polynomial 39,[51, 13, 11],⟨areaIndex (0,3,5),true,(288879/500000)⟩⟩, .regular ⟨.polynomial 68,[14, 51, 447],⟨areaIndex (0,5,7),true,(392929/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(392929/1000000)⟩, ⟨areaIndex (0,3,5),true,(288879/500000)⟩, ⟨areaIndex (0,2,9),true,(118969/250000)⟩,
   ⟨areaIndex (0,2,3),true,(15913/31250)⟩, ⟨areaIndex (0,1,9),true,(57403/125000)⟩, ⟨areaIndex (0,1,3),true,(501037/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(724759/1000000)⟩, ⟨areaIndex (2,3,5),true,(787141/1000000)⟩, ⟨areaIndex (1,3,5),true,(787141/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(115437/500000)⟩, ⟨areaIndex (5,8,9),true,(180137/1000000)⟩, ⟨areaIndex (4,8,9),true,(182351/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 40,[15, 50, 10],⟨areaIndex (0,5,9),true,(111367/200000)⟩⟩, .regular ⟨.polynomial 41,[18, 25, 449],⟨areaIndex (1,5,7),true,(11899/31250)⟩⟩,
   .regular ⟨.polynomial 42,[51, 462, 31],⟨areaIndex (2,3,4),true,(372559/1000000)⟩⟩, .regular ⟨.polynomial 86,[403, 461, 16],⟨areaIndex (2,3,8),false,(150991/250000)⟩⟩,
   .regular ⟨.polynomial 87,[53, 62, 26],⟨areaIndex (2,3,8),true,(448093/1000000)⟩⟩, .regular ⟨.polynomial 79,[52, 463, 17],⟨areaIndex (2,4,5),true,(412613/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[501, 12, 38, 481, 448],⟨areaIndex (1,2,5),true,(14179/100000)⟩⟩, .regular ⟨.polynomial 83,[0, 469, 482, 14, 439],⟨areaIndex (1,2,3),true,(47709/500000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 463, 9, 5, 408],⟨areaIndex (0,3,4),true,(72383/250000)⟩⟩, .regular ⟨.polynomial 80,[10, 460, 60, 75, 27],⟨areaIndex (0,3,9),true,(164813/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 462, 472, 465, 40],⟨areaIndex (3,5,9),true,(17209/125000)⟩⟩, .regular ⟨.polynomial 81,[452, 42, 43, 466, 18],⟨areaIndex (0,4,5),false,(666677/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(666677/1000000)⟩, ⟨areaIndex (3,5,9),true,(17209/125000)⟩, ⟨areaIndex (0,3,9),true,(164813/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(72383/250000)⟩, ⟨areaIndex (1,2,3),true,(47709/500000)⟩, ⟨areaIndex (1,2,5),true,(14179/100000)⟩,
   ⟨areaIndex (2,4,5),true,(412613/1000000)⟩, ⟨areaIndex (2,3,8),true,(448093/1000000)⟩, ⟨areaIndex (2,3,8),false,(150991/250000)⟩,
   ⟨areaIndex (2,3,4),true,(372559/1000000)⟩, ⟨areaIndex (1,5,7),true,(11899/31250)⟩, ⟨areaIndex (0,5,9),true,(111367/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 70,[44, 460, 12, 470, 31],⟨areaIndex (0,5,8),true,(139739/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 26, 21, 471, 413],⟨areaIndex (1,5,8),true,(14193/125000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 3, 20, 469, 414],⟨areaIndex (4,5,9),true,(136943/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 463, 473, 43, 34],⟨areaIndex (3,5,8),true,(211603/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 464, 474, 43, 35],⟨areaIndex (4,5,8),true,(60103/500000)⟩⟩, .regular ⟨.polynomial 50,[475, 43, 23, 465, 36],⟨areaIndex (5,8,9),true,(180823/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[13, 466, 476, 40, 34],⟨areaIndex (2,7,8),true,(80279/500000)⟩⟩, .regular ⟨.polynomial 71,[16, 18, 474, 21, 13, 9, 419],⟨areaIndex (0,4,9),true,(22031/62500)⟩⟩,
   .regular ⟨.polynomial 17,[9, 496, 26, 492, 482, 18, 420],⟨areaIndex (1,7,9),true,(7967/62500)⟩⟩, .regular ⟨.polynomial 18,[53, 0, 54, 25, 21, 496, 457],⟨areaIndex (0,2,7),true,(119837/500000)⟩⟩,
   .regular ⟨.polynomial 72,[27, 55, 494, 54, 73, 15, 422],⟨areaIndex (0,1,7),true,(245811/1000000)⟩⟩, .regular ⟨.polynomial 53,[14, 481, 37, 55, 507, 30, 54],⟨areaIndex (0,3,8),true,(121409/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(121409/500000)⟩, ⟨areaIndex (0,1,7),true,(245811/1000000)⟩, ⟨areaIndex (0,2,7),true,(119837/500000)⟩,
   ⟨areaIndex (1,7,9),true,(7967/62500)⟩, ⟨areaIndex (0,4,9),true,(22031/62500)⟩, ⟨areaIndex (2,7,8),true,(80279/500000)⟩,
   ⟨areaIndex (5,8,9),true,(180823/1000000)⟩, ⟨areaIndex (4,5,8),true,(60103/500000)⟩, ⟨areaIndex (3,5,8),true,(211603/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(136943/1000000)⟩, ⟨areaIndex (1,5,8),true,(14193/125000)⟩, ⟨areaIndex (0,5,8),true,(139739/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 73,[75, 482, 46, 56, 0, 57, 424],⟨areaIndex (0,7,8),true,(87937/500000)⟩⟩, .regular ⟨.polynomial 54,[476, 57, 504, 32, 15, 58, 457],⟨areaIndex (0,3,7),true,(176213/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[510, 32, 37, 58, 6, 484, 57],⟨areaIndex (0,8,9),true,(254499/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 478, 33, 499, 502, 55, 463],⟨areaIndex (2,3,7),true,(22539/200000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 55, 36, 488, 21, 57, 428],⟨areaIndex (1,4,7),true,(12937/100000)⟩⟩, .regular ⟨.polynomial 75,[32, 12, 36, 513, 61, 43, 470],⟨areaIndex (2,4,8),true,(213797/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[27, 55, 44, 51, 0, 481, 26],⟨areaIndex (4,7,9),true,(150327/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 5, 503],⟨areaIndex (0,1,3),true,(32189/62500)⟩⟩,
   .regular ⟨.polynomial 62,[10, 6, 4],⟨areaIndex (0,2,3),true,(264291/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 512, 54],⟨areaIndex (0,2,9),true,(121169/250000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 21, 18],⟨areaIndex (0,3,5),true,(7427/12500)⟩⟩, .regular ⟨.polynomial 76,[519, 22, 18],⟨areaIndex (0,4,5),true,(70589/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(70589/200000)⟩, ⟨areaIndex (0,3,5),true,(7427/12500)⟩, ⟨areaIndex (0,2,9),true,(121169/250000)⟩,
   ⟨areaIndex (0,2,3),true,(264291/500000)⟩, ⟨areaIndex (0,1,3),true,(32189/62500)⟩, ⟨areaIndex (4,7,9),true,(150327/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(213797/1000000)⟩, ⟨areaIndex (1,4,7),true,(12937/100000)⟩, ⟨areaIndex (2,3,7),true,(22539/200000)⟩,
   ⟨areaIndex (0,8,9),true,(254499/1000000)⟩, ⟨areaIndex (0,3,7),true,(176213/1000000)⟩, ⟨areaIndex (0,7,8),true,(87937/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 77,[23, 11, 484],⟨areaIndex (0,5,7),true,(408613/1000000)⟩⟩, .regular ⟨.polynomial 63,[24, 10, 19],⟨areaIndex (0,5,9),true,(575061/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[510, 9, 67],⟨areaIndex (1,3,4),true,(390889/1000000)⟩⟩, .regular ⟨.polynomial 64,[25, 63, 487],⟨areaIndex (1,5,7),true,(383377/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[12, 500, 69],⟨areaIndex (2,3,4),true,(187107/500000)⟩⟩, .regular ⟨.polynomial 90,[13, 22, 63],⟨areaIndex (2,3,8),true,(7196/15625)⟩⟩,
   .regular ⟨.polynomial 66,[12, 500, 25],⟨areaIndex (2,4,5),true,(427003/1000000)⟩⟩, .regular ⟨.polynomial 28,[503, 64, 12],⟨areaIndex (2,4,9),true,(395329/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[502, 25, 492],⟨areaIndex (2,5,7),true,(173279/500000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (0,2,5),true,(70589/200000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (2,4,5),false,(312893/500000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(572997/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(572997/1000000)⟩, ⟨areaIndex (2,4,5),false,(312893/500000)⟩, ⟨areaIndex (0,2,5),true,(70589/200000)⟩,
   ⟨areaIndex (2,5,7),true,(173279/500000)⟩, ⟨areaIndex (2,4,9),true,(395329/1000000)⟩, ⟨areaIndex (2,4,5),true,(427003/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7196/15625)⟩, ⟨areaIndex (2,3,4),true,(187107/500000)⟩, ⟨areaIndex (1,5,7),true,(383377/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(390889/1000000)⟩, ⟨areaIndex (0,5,9),true,(575061/1000000)⟩, ⟨areaIndex (0,5,7),true,(408613/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[490, 69, 527, 26, 39, 7, 500],⟨areaIndex (3,4,7),true,(173729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[491, 70, 528, 27, 14, 56, 38],⟨areaIndex (3,5,7),true,(64937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[492, 71, 529, 28, 14, 7, 35],⟨areaIndex (4,5,7),true,(111561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[493, 72, 530, 29, 13, 57],⟨areaIndex (5,7,9),true,(223073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[493, 36, 39, 28, 531, 503, 0],⟨areaIndex (7,8,9),true,(8059/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[41, 36, 40, 537, 21, 14, 61],⟨areaIndex (1,3,8),true,(468547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[42, 37, 41, 538, 31, 25, 14],⟨areaIndex (1,7,8),true,(92899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[43, 38, 42, 539, 21, 11, 61],⟨areaIndex (2,8,9),true,(457393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[44, 39, 43, 540, 30, 7, 6],⟨areaIndex (3,7,8),true,(97617/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[495, 7, 17, 529, 532, 519, 63],⟨areaIndex (2,7,9),true,(152337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[458, 8, 13, 30, 553, 26, 551],⟨areaIndex (0,1,7),true,(63563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[459, 9, 14, 31, 26, 13],⟨areaIndex (0,2,7),true,(12291/50000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(12291/50000)⟩, ⟨areaIndex (0,1,7),true,(63563/250000)⟩, ⟨areaIndex (2,7,9),true,(152337/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(97617/500000)⟩, ⟨areaIndex (2,8,9),true,(457393/1000000)⟩, ⟨areaIndex (1,7,8),true,(92899/500000)⟩,
   ⟨areaIndex (1,3,8),true,(468547/1000000)⟩, ⟨areaIndex (7,8,9),true,(8059/62500)⟩, ⟨areaIndex (5,7,9),true,(223073/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(111561/500000)⟩, ⟨areaIndex (3,5,7),true,(64937/200000)⟩, ⟨areaIndex (3,4,7),true,(173729/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[460, 10, 15, 32, 460],⟨areaIndex (2,5,7),false,(23481/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[461, 11, 16, 33, 461],⟨areaIndex (3,5,7),false,(447747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[462, 46, 520, 20, 55, 70],⟨areaIndex (1,5,8),true,(113789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[463, 47, 521, 21, 463],⟨areaIndex (3,5,8),false,(22091/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[3, 512, 45, 522, 18, 27],⟨areaIndex (0,5,8),true,(150813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[4, 513, 46, 523, 4],⟨areaIndex (2,7,8),false,(14181/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 514, 47, 524, 25, 521, 17],⟨areaIndex (3,4,8),true,(41169/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 515, 48, 525, 74, 17],⟨areaIndex (3,5,8),true,(220177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[7, 516, 49, 526, 40, 6],⟨areaIndex (3,7,8),false,(248093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[8, 517, 50, 527, 26, 18],⟨areaIndex (4,5,8),true,(25749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[9, 518, 51, 528, 26, 55, 39],⟨areaIndex (4,8,9),true,(95381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[10, 519, 52, 529, 77, 19],⟨areaIndex (5,8,9),true,(187701/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(187701/1000000)⟩, ⟨areaIndex (4,8,9),true,(95381/500000)⟩, ⟨areaIndex (4,5,8),true,(25749/200000)⟩,
   ⟨areaIndex (3,7,8),false,(248093/1000000)⟩, ⟨areaIndex (3,5,8),true,(220177/1000000)⟩, ⟨areaIndex (3,4,8),true,(41169/250000)⟩,
   ⟨areaIndex (2,7,8),false,(14181/50000)⟩, ⟨areaIndex (0,5,8),true,(150813/1000000)⟩, ⟨areaIndex (3,5,8),false,(22091/62500)⟩,
   ⟨areaIndex (1,5,8),true,(113789/1000000)⟩, ⟨areaIndex (3,5,7),false,(447747/1000000)⟩, ⟨areaIndex (2,5,7),false,(23481/50000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 34,[15, 520],⟨areaIndex (2,3,5),true,(198771/250000)⟩⟩, .regular ⟨.polynomial 36,[14, 47, 545],⟨areaIndex (0,1,3),true,(104693/200000)⟩⟩,
   .regular ⟨.polynomial 67,[14, 48, 46],⟨areaIndex (0,2,3),true,(66841/125000)⟩⟩, .regular ⟨.polynomial 38,[15, 554, 17],⟨areaIndex (0,2,9),true,(491157/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[52, 11, 8],⟨areaIndex (0,3,5),true,(38363/62500)⟩⟩, .regular ⟨.polynomial 68,[12, 52, 525],⟨areaIndex (0,5,7),true,(419687/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 51, 6],⟨areaIndex (0,5,9),true,(593013/1000000)⟩⟩, .regular ⟨.polynomial 91,[25, 16, 11],⟨areaIndex (1,3,5),true,(802513/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[552, 25, 23],⟨areaIndex (1,3,8),true,(29627/62500)⟩⟩, .regular ⟨.polynomial 41,[18, 26, 529],⟨areaIndex (1,5,7),true,(392587/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[54, 542, 33],⟨areaIndex (2,3,4),true,(11857/31250)⟩⟩, .regular ⟨.polynomial 86,[483, 541, 15],⟨areaIndex (2,3,8),false,(593823/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(593823/1000000)⟩, ⟨areaIndex (2,3,4),true,(11857/31250)⟩, ⟨areaIndex (1,5,7),true,(392587/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(29627/62500)⟩, ⟨areaIndex (1,3,5),true,(802513/1000000)⟩, ⟨areaIndex (0,5,9),true,(593013/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(419687/1000000)⟩, ⟨areaIndex (0,3,5),true,(38363/62500)⟩, ⟨areaIndex (0,2,9),true,(491157/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(66841/125000)⟩, ⟨areaIndex (0,1,3),true,(104693/200000)⟩, ⟨areaIndex (2,3,5),true,(198771/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 87,[56, 65, 27],⟨areaIndex (2,3,8),true,(468487/1000000)⟩⟩, .regular ⟨.polynomial 79,[55, 543, 15],⟨areaIndex (2,4,5),true,(217771/500000)⟩⟩,
   .regular ⟨.polynomial 93,[544, 30, 14],⟨areaIndex (2,5,9),true,(369047/500000)⟩⟩, .regular ⟨.polynomial 45,[582, 0, 41, 562, 529],⟨areaIndex (1,2,5),true,(29241/200000)⟩⟩,
   .regular ⟨.polynomial 83,[0, 550, 563, 15, 520],⟨areaIndex (1,2,3),true,(96687/1000000)⟩⟩, .regular ⟨.polynomial 94,[1, 549, 565, 3, 28],⟨areaIndex (1,2,4),true,(28801/250000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 545, 13, 7, 490],⟨areaIndex (0,3,4),true,(155801/500000)⟩⟩, .regular ⟨.polynomial 80,[14, 542, 65, 80, 29],⟨areaIndex (0,3,9),true,(181673/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[19, 544, 554, 547, 44],⟨areaIndex (3,5,9),true,(7207/50000)⟩⟩, .regular ⟨.polynomial 81,[534, 46, 47, 548, 20],⟨areaIndex (0,4,5),false,(130063/200000)⟩⟩,
   .regular ⟨.polynomial 70,[48, 542, 16, 552, 33],⟨areaIndex (0,5,8),true,(76503/500000)⟩⟩, .regular ⟨.polynomial 49,[7, 27, 15, 553, 495],⟨areaIndex (1,5,8),true,(58889/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(58889/500000)⟩, ⟨areaIndex (0,5,8),true,(76503/500000)⟩, ⟨areaIndex (0,4,5),false,(130063/200000)⟩,
   ⟨areaIndex (3,5,9),true,(7207/50000)⟩, ⟨areaIndex (0,3,9),true,(181673/1000000)⟩, ⟨areaIndex (0,3,4),true,(155801/500000)⟩,
   ⟨areaIndex (1,2,4),true,(28801/250000)⟩, ⟨areaIndex (1,2,3),true,(96687/1000000)⟩, ⟨areaIndex (1,2,5),true,(29241/200000)⟩,
   ⟨areaIndex (2,5,9),true,(369047/500000)⟩, ⟨areaIndex (2,4,5),true,(217771/500000)⟩, ⟨areaIndex (2,3,8),true,(468487/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 6,[10, 3, 9, 551, 496],⟨areaIndex (4,5,9),true,(144897/1000000)⟩⟩, .regular ⟨.polynomial 7,[24, 545, 555, 47, 36],⟨areaIndex (3,5,8),true,(887/4000)⟩⟩,
   .regular ⟨.polynomial 82,[12, 546, 556, 47, 37],⟨areaIndex (4,5,8),true,(32609/250000)⟩⟩, .regular ⟨.polynomial 95,[571, 547, 17, 42, 37],⟨areaIndex (1,7,8),true,(95249/500000)⟩⟩,
   .regular ⟨.polynomial 88,[15, 548, 558, 43, 36],⟨areaIndex (2,7,8),true,(34927/200000)⟩⟩, .regular ⟨.polynomial 96,[559, 48, 45, 549, 35],⟨areaIndex (5,8,9),true,(192261/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 23, 557, 26, 16, 10, 502],⟨areaIndex (0,4,9),true,(192837/500000)⟩⟩, .regular ⟨.polynomial 97,[57, 575, 58, 29, 25, 14, 541],⟨areaIndex (0,2,7),true,(128673/500000)⟩⟩,
   .regular ⟨.polynomial 72,[30, 59, 576, 58, 78, 16, 504],⟨areaIndex (0,1,7),true,(132303/500000)⟩⟩, .regular ⟨.polynomial 53,[14, 563, 38, 59, 589, 32, 58],⟨areaIndex (0,3,8),true,(51469/200000)⟩⟩,
   .regular ⟨.polynomial 54,[557, 60, 585, 33, 14, 61, 538],⟨areaIndex (0,3,7),true,(187463/1000000)⟩⟩, .regular ⟨.polynomial 74,[591, 20, 36, 61, 4, 565, 60],⟨areaIndex (0,8,9),true,(68649/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(68649/250000)⟩, ⟨areaIndex (0,3,7),true,(187463/1000000)⟩, ⟨areaIndex (0,3,8),true,(51469/200000)⟩,
   ⟨areaIndex (0,1,7),true,(132303/500000)⟩, ⟨areaIndex (0,2,7),true,(128673/500000)⟩, ⟨areaIndex (0,4,9),true,(192837/500000)⟩,
   ⟨areaIndex (5,8,9),true,(192261/1000000)⟩, ⟨areaIndex (2,7,8),true,(34927/200000)⟩, ⟨areaIndex (1,7,8),true,(95249/500000)⟩,
   ⟨areaIndex (4,5,8),true,(32609/250000)⟩, ⟨areaIndex (3,5,8),true,(887/4000)⟩, ⟨areaIndex (4,5,9),true,(144897/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 57,[20, 559, 21, 580, 583, 58, 544],⟨areaIndex (2,3,7),true,(23109/200000)⟩⟩, .regular ⟨.polynomial 98,[19, 52, 569, 28, 585, 42, 25],⟨areaIndex (1,4,7),true,(27581/200000)⟩⟩,
   .regular ⟨.polynomial 75,[35, 11, 37, 594, 64, 43, 551],⟨areaIndex (2,4,8),true,(229671/1000000)⟩⟩, .regular ⟨.polynomial 60,[38, 590, 34, 53, 65, 562, 554],⟨areaIndex (5,7,9),true,(115567/500000)⟩⟩,
   .regular ⟨.polynomial 89,[29, 59, 45, 54, 1, 563, 28],⟨areaIndex (4,7,9),true,(160603/1000000)⟩⟩, .regular ⟨.polynomial 99,[39, 36, 551],⟨areaIndex (0,1,5),true,(29423/200000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 7, 586],⟨areaIndex (0,1,3),true,(545069/1000000)⟩⟩, .regular ⟨.polynomial 62,[11, 8, 6],⟨areaIndex (0,2,3),true,(280177/500000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 595, 58],⟨areaIndex (0,2,9),true,(502683/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 22, 19],⟨areaIndex (0,3,5),true,(632101/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[11, 12, 49],⟨areaIndex (0,7,8),true,(39343/200000)⟩⟩, .regular ⟨.polynomial 76,[603, 24, 20],⟨areaIndex (0,4,5),true,(188221/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(188221/500000)⟩, ⟨areaIndex (0,7,8),true,(39343/200000)⟩, ⟨areaIndex (0,3,5),true,(632101/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(502683/1000000)⟩, ⟨areaIndex (0,2,3),true,(280177/500000)⟩, ⟨areaIndex (0,1,3),true,(545069/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(29423/200000)⟩, ⟨areaIndex (4,7,9),true,(160603/1000000)⟩, ⟨areaIndex (5,7,9),true,(115567/500000)⟩,
   ⟨areaIndex (2,4,8),true,(229671/1000000)⟩, ⟨areaIndex (1,4,7),true,(27581/200000)⟩, ⟨areaIndex (2,3,7),true,(23109/200000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 77,[25, 1, 568],⟨areaIndex (0,5,7),true,(442721/1000000)⟩⟩, .regular ⟨.polynomial 63,[26, 13, 19],⟨areaIndex (0,5,9),true,(619863/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[594, 12, 73],⟨areaIndex (1,3,4),true,(202317/500000)⟩⟩, .regular ⟨.polynomial 101,[42, 27, 25],⟨areaIndex (1,3,5),true,(20339/25000)⟩⟩,
   .regular ⟨.polynomial 64,[28, 24, 572],⟨areaIndex (1,5,7),true,(100319/250000)⟩⟩, .regular ⟨.polynomial 65,[16, 585, 76],⟨areaIndex (2,3,4),true,(191137/500000)⟩⟩,
   .regular ⟨.polynomial 90,[17, 25, 69],⟨areaIndex (2,3,8),true,(242707/500000)⟩⟩, .regular ⟨.polynomial 66,[16, 585, 28],⟨areaIndex (2,4,5),true,(453107/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[588, 70, 15],⟨areaIndex (2,4,9),true,(20297/50000)⟩⟩, .regular ⟨.polynomial 85,[587, 28, 577],⟨areaIndex (2,5,7),true,(72127/200000)⟩⟩,
   .regular ⟨.polynomial 102,[0, 72, 18],⟨areaIndex (2,5,9),true,(372053/500000)⟩⟩, .regular ⟨.polynomial 29,[11],⟨areaIndex (0,2,5),true,(188221/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(188221/500000)⟩, ⟨areaIndex (2,5,9),true,(372053/500000)⟩, ⟨areaIndex (2,5,7),true,(72127/200000)⟩,
   ⟨areaIndex (2,4,9),true,(20297/50000)⟩, ⟨areaIndex (2,4,5),true,(453107/1000000)⟩, ⟨areaIndex (2,3,8),true,(242707/500000)⟩,
   ⟨areaIndex (2,3,4),true,(191137/500000)⟩, ⟨areaIndex (1,5,7),true,(100319/250000)⟩, ⟨areaIndex (1,3,5),true,(20339/25000)⟩,
   ⟨areaIndex (1,3,4),true,(202317/500000)⟩, ⟨areaIndex (0,5,9),true,(619863/1000000)⟩, ⟨areaIndex (0,5,7),true,(442721/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(308863/500000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,3,4),false,(546893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[576, 76, 613, 30, 43, 8, 586],⟨areaIndex (3,4,7),true,(44937/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[577, 77, 614, 31, 17, 62, 42],⟨areaIndex (3,5,7),true,(4231/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[578, 78, 615, 32, 16, 8, 39],⟨areaIndex (4,5,7),true,(7407/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[579, 79, 616, 33, 15, 6],⟨areaIndex (5,7,9),true,(235777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[579, 40, 43, 32, 617, 589, 0],⟨areaIndex (7,8,9),true,(26963/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[45, 40, 44, 623, 24, 16, 15],⟨areaIndex (1,3,8),true,(491281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[46, 41, 45, 624, 35, 30, 15],⟨areaIndex (1,7,8),true,(200981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[47, 42, 46, 625, 24, 12, 10],⟨areaIndex (2,8,9),true,(59213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[48, 43, 47, 626, 35, 7, 6],⟨areaIndex (3,7,8),true,(40799/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[581, 7, 18, 615, 618, 605, 12],⟨areaIndex (2,7,9),true,(77077/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(77077/500000)⟩, ⟨areaIndex (3,7,8),true,(40799/200000)⟩, ⟨areaIndex (2,8,9),true,(59213/125000)⟩,
   ⟨areaIndex (1,7,8),true,(200981/1000000)⟩, ⟨areaIndex (1,3,8),true,(491281/1000000)⟩, ⟨areaIndex (7,8,9),true,(26963/200000)⟩,
   ⟨areaIndex (5,7,9),true,(235777/1000000)⟩, ⟨areaIndex (4,5,7),true,(7407/31250)⟩, ⟨areaIndex (3,5,7),true,(4231/12500)⟩,
   ⟨areaIndex (3,4,7),true,(44937/250000)⟩, ⟨areaIndex (2,3,4),false,(546893/1000000)⟩, ⟨areaIndex (2,4,5),false,(308863/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[544, 8, 14, 35, 639, 29, 30],⟨areaIndex (0,1,7),true,(139821/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[545, 9, 15, 36, 29, 13],⟨areaIndex (0,2,7),true,(270759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[546, 10, 16, 37, 546],⟨areaIndex (2,3,7),false,(41577/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[547, 11, 17, 38, 547],⟨areaIndex (2,5,7),false,(18119/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[548, 12, 18, 39, 548],⟨areaIndex (3,5,7),false,(21541/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[549, 13, 19, 40, 581, 56],⟨areaIndex (5,7,9),false,(186371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[550, 52, 608, 23, 62, 26],⟨areaIndex (1,5,8),true,(29791/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[551, 53, 609, 24, 551],⟨areaIndex (3,5,8),false,(164293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,3, true⟩,[4, 600, 51, 610, 36, 593, 45],⟨areaIndex (0,3,8),false,(364357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,0,5, true⟩,[5, 601, 52, 611, 21, 32],⟨areaIndex (0,5,8),true,(168181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,3, true⟩,[6, 602, 53, 612, 554, 7],⟨areaIndex (2,3,8),false,(2309/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 603, 54, 613, 29, 610, 20],⟨areaIndex (3,4,8),true,(851/5000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(851/5000)⟩, ⟨areaIndex (2,3,8),false,(2309/4000)⟩, ⟨areaIndex (0,5,8),true,(168181/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(364357/1000000)⟩, ⟨areaIndex (3,5,8),false,(164293/500000)⟩, ⟨areaIndex (1,5,8),true,(29791/250000)⟩,
   ⟨areaIndex (5,7,9),false,(186371/500000)⟩, ⟨areaIndex (3,5,7),false,(21541/50000)⟩, ⟨areaIndex (2,5,7),false,(18119/40000)⟩,
   ⟨areaIndex (2,3,7),false,(41577/200000)⟩, ⟨areaIndex (0,2,7),true,(270759/1000000)⟩, ⟨areaIndex (0,1,7),true,(139821/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 604, 55, 614, 83, 20],⟨areaIndex (3,5,8),true,(232731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[9, 605, 56, 615, 48, 8],⟨areaIndex (3,7,8),false,(46039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[10, 606, 57, 616, 30, 21],⟨areaIndex (4,5,8),true,(14169/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 607, 58, 617, 28, 21],⟨areaIndex (5,8,9),true,(201179/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 53, 632],⟨areaIndex (0,1,3),true,(112021/200000)⟩⟩, .regular ⟨.polynomial 67,[15, 54, 52],⟨areaIndex (0,2,3),true,(573767/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[604, 641, 18],⟨areaIndex (0,2,7),false,(223423/500000)⟩⟩, .regular ⟨.polynomial 39,[57, 9, 6],⟨areaIndex (0,3,5),true,(658257/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 45, 612],⟨areaIndex (0,5,7),true,(57237/125000)⟩⟩, .regular ⟨.polynomial 40,[11, 57, 5],⟨areaIndex (0,5,9),true,(160989/250000)⟩⟩,
   .regular ⟨.polynomial 91,[26, 15, 9],⟨areaIndex (1,3,5),true,(105397/125000)⟩⟩, .regular ⟨.polynomial 92,[639, 26, 24],⟨areaIndex (1,3,8),true,(62247/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(62247/125000)⟩, ⟨areaIndex (1,3,5),true,(105397/125000)⟩, ⟨areaIndex (0,5,9),true,(160989/250000)⟩,
   ⟨areaIndex (0,5,7),true,(57237/125000)⟩, ⟨areaIndex (0,3,5),true,(658257/1000000)⟩, ⟨areaIndex (0,2,7),false,(223423/500000)⟩,
   ⟨areaIndex (0,2,3),true,(573767/1000000)⟩, ⟨areaIndex (0,1,3),true,(112021/200000)⟩, ⟨areaIndex (5,8,9),true,(201179/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(14169/100000)⟩, ⟨areaIndex (3,7,8),false,(46039/200000)⟩, ⟨areaIndex (3,5,8),true,(232731/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 41,[17, 27, 616],⟨areaIndex (1,5,7),true,(82629/200000)⟩⟩, .regular ⟨.polynomial 42,[60, 629, 34],⟨areaIndex (2,3,4),true,(388293/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[61, 40, 34],⟨areaIndex (2,3,5),true,(40733/50000)⟩⟩, .regular ⟨.polynomial 87,[62, 70, 28],⟨areaIndex (2,3,8),true,(19767/40000)⟩⟩,
   .regular ⟨.polynomial 87,[17, 63, 29],⟨areaIndex (2,7,8),false,(25771/100000)⟩⟩, .regular ⟨.polynomial 79,[62, 631, 14],⟨areaIndex (2,4,5),true,(464361/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[632, 32, 14],⟨areaIndex (2,5,9),true,(767883/1000000)⟩⟩, .regular ⟨.polynomial 104,[670, 45, 43, 651, 12],⟨areaIndex (1,2,5),true,(38351/250000)⟩⟩,
   .regular ⟨.polynomial 105,[14, 634, 44, 4, 576],⟨areaIndex (0,2,8),true,(131967/500000)⟩⟩, .regular ⟨.polynomial 94,[1, 637, 653, 3, 29],⟨areaIndex (1,2,4),true,(7927/62500)⟩⟩,
   .regular ⟨.polynomial 106,[16, 22, 72, 8, 23],⟨areaIndex (0,3,4),true,(171139/500000)⟩⟩, .regular ⟨.polynomial 80,[15, 630, 72, 86, 30],⟨areaIndex (0,3,9),true,(40963/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(40963/200000)⟩, ⟨areaIndex (0,3,4),true,(171139/500000)⟩, ⟨areaIndex (1,2,4),true,(7927/62500)⟩,
   ⟨areaIndex (0,2,8),true,(131967/500000)⟩, ⟨areaIndex (1,2,5),true,(38351/250000)⟩, ⟨areaIndex (2,5,9),true,(767883/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(464361/1000000)⟩, ⟨areaIndex (2,7,8),false,(25771/100000)⟩, ⟨areaIndex (2,3,8),true,(19767/40000)⟩,
   ⟨areaIndex (2,3,5),true,(40733/50000)⟩, ⟨areaIndex (2,3,4),true,(388293/1000000)⟩, ⟨areaIndex (1,5,7),true,(82629/200000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 4,[9, 632, 642, 635, 46],⟨areaIndex (3,5,9),true,(38587/250000)⟩⟩, .regular ⟨.polynomial 81,[622, 48, 49, 636, 10],⟨areaIndex (0,4,5),false,(38957/62500)⟩⟩,
   .regular ⟨.polynomial 70,[50, 630, 17, 640, 34],⟨areaIndex (0,5,8),true,(171297/1000000)⟩⟩, .regular ⟨.polynomial 107,[18, 634, 662, 47, 33],⟨areaIndex (0,3,7),true,(198697/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[656, 632, 15, 41, 35],⟨areaIndex (1,7,8),true,(215701/1000000)⟩⟩, .regular ⟨.polynomial 108,[657, 46, 0, 636, 27],⟨areaIndex (1,7,9),true,(14161/100000)⟩⟩,
   .regular ⟨.polynomial 109,[51, 634, 43, 49, 37],⟨areaIndex (4,7,8),true,(151033/1000000)⟩⟩, .regular ⟨.polynomial 110,[10, 31, 671, 15, 34],⟨areaIndex (2,4,8),true,(9977/40000)⟩⟩,
   .regular ⟨.polynomial 88,[16, 636, 646, 45, 36],⟨areaIndex (2,7,8),true,(197603/1000000)⟩⟩, .regular ⟨.polynomial 88,[17, 637, 647, 46, 16],⟨areaIndex (3,5,8),true,(251949/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[2, 638, 648, 3, 17],⟨areaIndex (4,5,8),true,(144513/1000000)⟩⟩, .regular ⟨.polynomial 15,[24, 670, 22, 11, 663, 25, 42],⟨areaIndex (0,1,9),true,(103487/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(103487/200000)⟩, ⟨areaIndex (4,5,8),true,(144513/1000000)⟩, ⟨areaIndex (3,5,8),true,(251949/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(197603/1000000)⟩, ⟨areaIndex (2,4,8),true,(9977/40000)⟩, ⟨areaIndex (4,7,8),true,(151033/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(14161/100000)⟩, ⟨areaIndex (1,7,8),true,(215701/1000000)⟩, ⟨areaIndex (0,3,7),true,(198697/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(171297/1000000)⟩, ⟨areaIndex (0,4,5),false,(38957/62500)⟩, ⟨areaIndex (3,5,9),true,(38587/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 18,[60, 6, 62, 0, 27, 667, 628],⟨areaIndex (0,2,7),true,(290311/1000000)⟩⟩, .regular ⟨.polynomial 72,[32, 63, 665, 61, 9, 17, 593],⟨areaIndex (0,1,7),true,(29491/100000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 652, 38, 62, 678, 23, 61],⟨areaIndex (0,3,8),true,(277899/1000000)⟩⟩, .regular ⟨.polynomial 54,[646, 63, 674, 24, 15, 65, 627],⟨areaIndex (0,3,7),true,(20393/100000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 647, 21, 668, 671, 60, 632],⟨areaIndex (2,3,7),true,(120399/1000000)⟩⟩, .regular ⟨.polynomial 98,[19, 54, 657, 29, 673, 41, 42],⟨areaIndex (1,4,7),true,(15247/100000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 15, 8],⟨areaIndex (0,3,5),true,(140229/200000)⟩⟩, .regular ⟨.polynomial 26,[671, 1, 64],⟨areaIndex (1,3,4),true,(212609/500000)⟩⟩,
   .regular ⟨.polynomial 112,[28, 658, 10],⟨areaIndex (2,3,5),true,(209781/250000)⟩⟩, .regular ⟨.polynomial 112,[601, 659, 11],⟨areaIndex (2,3,8),false,(562051/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[660, 13, 650],⟨areaIndex (2,5,7),true,(383603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[647, 17, 682, 9, 24, 3, 655],⟨areaIndex (3,4,7),true,(9507/50000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(9507/50000)⟩, ⟨areaIndex (2,5,7),true,(383603/1000000)⟩, ⟨areaIndex (2,3,8),false,(562051/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(209781/250000)⟩, ⟨areaIndex (1,3,4),true,(212609/500000)⟩, ⟨areaIndex (0,3,5),true,(140229/200000)⟩,
   ⟨areaIndex (1,4,7),true,(15247/100000)⟩, ⟨areaIndex (2,3,7),true,(120399/1000000)⟩, ⟨areaIndex (0,3,7),true,(20393/100000)⟩,
   ⟨areaIndex (0,3,8),true,(277899/1000000)⟩, ⟨areaIndex (0,1,7),true,(29491/100000)⟩, ⟨areaIndex (0,2,7),true,(290311/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[646, 60, 683, 11, 5, 3, 23],⟨areaIndex (3,5,7),true,(22973/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[23, 14, 22, 689, 9, 1, 0],⟨areaIndex (3,7,8),true,(219809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,8, true⟩,[606, 1, 3, 9, 4, 16],⟨areaIndex (3,7,8),false,(108143/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(108143/500000)⟩, ⟨areaIndex (3,7,8),true,(219809/1000000)⟩, ⟨areaIndex (3,5,7),true,(22973/62500)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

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
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (3,7,8)) (low := (219809/1000000))
    (high := (108143/500000)) hb54
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpppmpStage0
