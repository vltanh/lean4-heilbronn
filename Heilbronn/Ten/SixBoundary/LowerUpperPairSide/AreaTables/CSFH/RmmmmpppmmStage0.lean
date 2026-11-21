module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((7791/31250),(7689/10000)), ((61943/500000),(201211/500000)), ((431493/1000000),(440711/500000)), ((317079/500000),(907/1000)), ((47333/125000),(413441/500000)), ((317079/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((247377/500000),(170497/200000)), ((79059/500000),(562921/1000000)), ((181601/1000000),(75347/125000)), ((339777/1000000),(189787/250000)), ((71/100),(1)), ((61383/500000),(286389/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(202801/250000)⟩, ⟨areaIndex (2,8,9),false,(143678398003/250000000000)⟩, ⟨areaIndex (2,5,8),false,(124712511991/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(299383144481/500000000000)⟩, ⟨areaIndex (2,3,5),false,(959871151/1000000000)⟩, ⟨areaIndex (2,3,4),false,(616422903/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(329007375591/500000000000)⟩, ⟨areaIndex (1,4,5),false,(413441/500000)⟩, ⟨areaIndex (1,3,9),false,(171769596669/250000000000)⟩,
   ⟨areaIndex (1,3,5),false,(494239301/500000000)⟩, ⟨areaIndex (1,2,5),false,(23673/31250)⟩, ⟨areaIndex (1,2,3),false,(21471411/31250000)⟩,
   ⟨areaIndex (0,3,9),false,(392117/500000)⟩, ⟨areaIndex (0,2,9),false,(342137364927/500000000000)⟩, ⟨areaIndex (0,2,3),false,(4453121891/5000000000)⟩,
   ⟨areaIndex (0,1,9),false,(186150807477/250000000000)⟩, ⟨areaIndex (0,1,4),false,(364394647/500000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(47333/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(30545809563/250000000000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(317079/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(584537979/5000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(3908727819/10000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (202801/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (143678398003/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (124712511991/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (299383144481/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959871151/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (616422903/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (329007375591/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (413441/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (171769596669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494239301/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (23673/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (21471411/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (392117/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (342137364927/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4453121891/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (186150807477/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (364394647/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (47333/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (30545809563/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (317079/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (584537979/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3908727819/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 1 4 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 2 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 9 2 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 7 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 1 2 3

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 8 9 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,7,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,3,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-1),[(0,1,9),(1,8,9)]), ((-1023/1000),[(0,1,9)]), ((1023/1000),[(0,1,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((-1),[(0,2,9),(2,8,9)]), ((-1023/1000),[(0,2,9)]), ((1023/1000),[(0,2,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,5,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,0,1,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 3 1 2 4 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 8 2 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 3 0 5 7 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 3 4 5 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 3 5 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 3 5 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,1,3,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,1,4,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,4,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,3,8,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,4,7,8)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (2,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def terms66 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (0,3,7) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 3 2 5 7 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 1 8 2 3 4 5

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 5 9 2 3 4 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,2,3) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,4,7) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 3 0 4 7 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (2,5,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,4,5) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 2 4 0 5 8 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def terms82 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation83 : Relation := .fan (1,2,3) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,2,3,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 7 8 1 2 4 5

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (2,3,7,8)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .fan (2,3,8) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   clause82_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[44, 43, 20],⟨areaIndex (1,5,9),true,(308183/1000000)⟩⟩, .regular ⟨.polynomial 1,[72, 50, 70, 53, 18],⟨areaIndex (1,2,5),true,(103003/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[73, 43, 68, 54, 16],⟨areaIndex (1,2,4),true,(151579/1000000)⟩⟩, .regular ⟨.polynomial 3,[70, 38, 69, 42, 8],⟨areaIndex (0,2,7),true,(6547/40000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 39, 43, 40, 9],⟨areaIndex (2,5,7),true,(161833/1000000)⟩⟩, .regular ⟨.polynomial 5,[68, 43, 66, 45, 19],⟨areaIndex (3,5,8),true,(101601/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 25, 5, 0, 6],⟨areaIndex (1,5,8),true,(111301/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 26, 37, 1, 9],⟨areaIndex (3,8,9),true,(108837/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 68, 50, 72, 53, 69, 25],⟨areaIndex (4,8,9),true,(102503/1000000)⟩⟩, .regular ⟨.polynomial 9,[28, 76, 39, 72, 42, 70, 21],⟨areaIndex (2,5,8),true,(14847/100000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 63, 45, 70, 49, 66, 23],⟨areaIndex (3,4,7),true,(28439/250000)⟩⟩, .regular ⟨.polynomial 11,[54, 77, 64, 8, 79, 46, 14],⟨areaIndex (0,1,7),true,(127587/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127587/1000000)⟩, ⟨areaIndex (3,4,7),true,(28439/250000)⟩, ⟨areaIndex (2,5,8),true,(14847/100000)⟩,
   ⟨areaIndex (4,8,9),true,(102503/1000000)⟩, ⟨areaIndex (3,8,9),true,(108837/1000000)⟩, ⟨areaIndex (1,5,8),true,(111301/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(101601/1000000)⟩, ⟨areaIndex (2,5,7),true,(161833/1000000)⟩, ⟨areaIndex (0,2,7),true,(6547/40000)⟩,
   ⟨areaIndex (1,2,4),true,(151579/1000000)⟩, ⟨areaIndex (1,2,5),true,(103003/1000000)⟩, ⟨areaIndex (1,5,9),true,(308183/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[64, 36, 61, 47, 10, 1, 16],⟨areaIndex (1,4,7),true,(19343/125000)⟩⟩, .regular ⟨.polynomial 13,[84, 41, 65, 70, 80, 59, 30],⟨areaIndex (2,4,8),true,(120243/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 35, 63, 46, 12, 40, 18],⟨areaIndex (1,7,8),true,(98453/1000000)⟩⟩, .regular ⟨.polynomial 15,[82, 34, 78, 45, 80, 7, 19],⟨areaIndex (0,8,9),true,(104817/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 69, 59],⟨areaIndex (0,1,9),true,(313587/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 70, 48],⟨areaIndex (0,2,9),true,(13987/40000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 2, 9],⟨areaIndex (0,4,9),true,(1877/6250)⟩⟩, .regular ⟨.polynomial 19,[65, 12, 42],⟨areaIndex (1,4,5),true,(297301/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 63, 42],⟨areaIndex (1,4,9),true,(42593/125000)⟩⟩, .regular ⟨.polynomial 21,[6, 64, 39],⟨areaIndex (1,8,9),true,(284453/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 57, 11],⟨areaIndex (2,3,4),true,(74939/250000)⟩⟩, .regular ⟨.polynomial 23,[18, 54, 43],⟨areaIndex (2,5,9),true,(347833/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(347833/1000000)⟩, ⟨areaIndex (2,3,4),true,(74939/250000)⟩, ⟨areaIndex (1,8,9),true,(284453/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(42593/125000)⟩, ⟨areaIndex (1,4,5),true,(297301/1000000)⟩, ⟨areaIndex (0,4,9),true,(1877/6250)⟩,
   ⟨areaIndex (0,2,9),true,(13987/40000)⟩, ⟨areaIndex (0,1,9),true,(313587/1000000)⟩, ⟨areaIndex (0,8,9),true,(104817/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(98453/1000000)⟩, ⟨areaIndex (2,4,8),true,(120243/1000000)⟩, ⟨areaIndex (1,4,7),true,(19343/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 16, 43],⟨areaIndex (3,5,9),true,(151719/500000)⟩⟩, .regular ⟨.polynomial 25,[48, 16, 44],⟨areaIndex (4,5,9),true,(288503/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (2,5,9),false,(711497/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(652167/1000000)⟩⟩,
   .support 27 ⟨areaIndex (0,1,9), areaIndex (1,8,9), areaIndex (0,1,8), (1023/1000)⟩ [11, 34] ⟨areaIndex (0,1,8),true,(111881/1000000)⟩, .support 28 ⟨areaIndex (0,2,9), areaIndex (2,8,9), areaIndex (0,2,8), (1023/1000)⟩ [11, 30] ⟨areaIndex (0,2,8),true,(15323/100000)⟩,
   .regular ⟨.polynomial 29,[82],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 30,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(175061/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[49, 79, 90, 4, 100, 85, 10],⟨areaIndex (2,3,8),true,(41893/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[50, 80, 91, 5, 30, 85, 69],⟨areaIndex (2,7,8),true,(51009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[51, 81, 92, 6, 97, 83, 24],⟨areaIndex (3,7,8),true,(119921/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(119921/1000000)⟩, ⟨areaIndex (2,7,8),true,(51009/500000)⟩, ⟨areaIndex (2,3,8),true,(41893/125000)⟩,
   ⟨areaIndex (2,4,5),false,(175061/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(15323/100000)⟩, ⟨areaIndex (0,1,8),true,(111881/1000000)⟩, ⟨areaIndex (4,5,9),false,(652167/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(711497/1000000)⟩, ⟨areaIndex (4,5,9),true,(288503/1000000)⟩, ⟨areaIndex (3,5,9),true,(151719/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,1,5, false⟩,[50, 2, 97, 6, 105, 46, 45],⟨areaIndex (1,5,8),false,(557401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[51, 3, 98, 7, 100, 77],⟨areaIndex (3,5,8),true,(13433/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[52, 4, 99, 8, 97, 74, 67],⟨areaIndex (4,5,8),true,(122829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[52, 70, 92, 35, 103, 16, 66],⟨areaIndex (3,4,7),true,(124349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[53, 71, 93, 36, 94, 30, 59],⟨areaIndex (5,7,8),true,(50269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[52, 80, 89, 92, 87, 27, 69],⟨areaIndex (4,7,8),true,(96687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[49, 3, 35, 88, 89, 69, 17],⟨areaIndex (3,8,9),true,(144297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[48, 3, 78, 82, 57, 107],⟨areaIndex (0,3,7),false,(604249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[49, 4, 79, 83, 13, 93, 24],⟨areaIndex (1,5,7),true,(335343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[50, 5, 80, 84, 13, 74],⟨areaIndex (3,5,7),false,(619291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[14, 8, 36, 12, 98, 15],⟨areaIndex (1,2,8),true,(148763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[14, 8, 37, 33, 50, 20],⟨areaIndex (2,8,9),false,(562793/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(562793/1000000)⟩, ⟨areaIndex (1,2,8),true,(148763/1000000)⟩, ⟨areaIndex (3,5,7),false,(619291/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(335343/1000000)⟩, ⟨areaIndex (0,3,7),false,(604249/1000000)⟩, ⟨areaIndex (3,8,9),true,(144297/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(96687/1000000)⟩, ⟨areaIndex (5,7,8),true,(50269/500000)⟩, ⟨areaIndex (3,4,7),true,(124349/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(122829/1000000)⟩, ⟨areaIndex (3,5,8),true,(13433/125000)⟩, ⟨areaIndex (1,5,8),false,(557401/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[51, 70, 79, 83, 119, 118, 31],⟨areaIndex (0,1,7),true,(3123/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[52, 71, 80, 84, 2, 95, 27],⟨areaIndex (1,7,8),true,(131397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 68, 81, 15, 27, 78, 77],⟨areaIndex (3,4,7),true,(25433/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 10, 15, 13, 118, 116, 47],⟨areaIndex (0,2,8),true,(12677/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 11, 16, 14, 104, 21, 103],⟨areaIndex (1,2,8),true,(159213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 72, 44, 14, 123, 122, 36],⟨areaIndex (0,1,8),true,(161069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 73, 45, 15, 112, 109, 107],⟨areaIndex (0,7,8),true,(119523/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 20],⟨areaIndex (0,2,3),true,(728391/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 15],⟨areaIndex (2,3,5),true,(354703/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 110, 100],⟨areaIndex (0,1,9),true,(6843/20000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 115, 44],⟨areaIndex (0,2,4),true,(16643/40000)⟩⟩, .regular ⟨.polynomial 36,[120, 43, 16],⟨areaIndex (0,3,9),true,(171057/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(171057/500000)⟩, ⟨areaIndex (0,2,4),true,(16643/40000)⟩, ⟨areaIndex (0,1,9),true,(6843/20000)⟩,
   ⟨areaIndex (2,3,5),true,(354703/500000)⟩, ⟨areaIndex (0,2,3),true,(728391/1000000)⟩, ⟨areaIndex (0,7,8),true,(119523/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(161069/1000000)⟩, ⟨areaIndex (1,2,8),true,(159213/1000000)⟩, ⟨areaIndex (0,2,8),true,(12677/62500)⟩,
   ⟨areaIndex (3,4,7),true,(25433/200000)⟩, ⟨areaIndex (1,7,8),true,(131397/1000000)⟩, ⟨areaIndex (0,1,7),true,(3123/20000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[15, 103, 80],⟨areaIndex (1,5,9),true,(521343/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 104, 79],⟨areaIndex (1,8,9),true,(317397/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[101, 97, 11],⟨areaIndex (2,3,4),true,(62633/200000)⟩⟩, .regular ⟨.polynomial 39,[49, 53, 24],⟨areaIndex (2,4,5),true,(195771/500000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 95, 82],⟨areaIndex (2,8,9),true,(144009/500000)⟩⟩, .regular ⟨.polynomial 41,[27, 29, 24],⟨areaIndex (3,5,7),true,(327923/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[28, 23, 85],⟨areaIndex (3,5,9),true,(344761/1000000)⟩⟩, .regular ⟨.polynomial 43,[28, 25, 26],⟨areaIndex (4,5,7),true,(160027/500000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 59, 87],⟨areaIndex (4,5,9),true,(79583/250000)⟩⟩, .regular ⟨.polynomial 3,[13, 104, 10, 108, 74],⟨areaIndex (0,2,7),true,(86333/500000)⟩⟩,
   .regular ⟨.polynomial 45,[122, 6, 39, 7, 38],⟨areaIndex (1,2,4),true,(216773/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 106, 110, 7, 76],⟨areaIndex (2,5,7),true,(1661/10000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1661/10000)⟩, ⟨areaIndex (1,2,4),true,(216773/1000000)⟩, ⟨areaIndex (0,2,7),true,(86333/500000)⟩,
   ⟨areaIndex (4,5,9),true,(79583/250000)⟩, ⟨areaIndex (4,5,7),true,(160027/500000)⟩, ⟨areaIndex (3,5,9),true,(344761/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(327923/1000000)⟩, ⟨areaIndex (2,8,9),true,(144009/500000)⟩, ⟨areaIndex (2,4,5),true,(195771/500000)⟩,
   ⟨areaIndex (2,3,4),true,(62633/200000)⟩, ⟨areaIndex (1,8,9),true,(317397/1000000)⟩, ⟨areaIndex (1,5,9),true,(521343/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[135, 38, 133, 15, 86],⟨areaIndex (3,5,8),true,(109073/1000000)⟩⟩, .regular ⟨.polynomial 46,[125, 102, 122, 10, 41],⟨areaIndex (1,3,4),true,(123783/500000)⟩⟩,
   .regular ⟨.polynomial 47,[143, 93, 128, 13, 37],⟨areaIndex (0,5,9),true,(41/400)⟩⟩, .regular ⟨.polynomial 48,[140, 104, 134, 18, 42],⟨areaIndex (0,3,5),true,(13321/125000)⟩⟩,
   .regular ⟨.polynomial 49,[125, 35, 31, 3, 30],⟨areaIndex (1,5,8),true,(81007/500000)⟩⟩, .regular ⟨.polynomial 50,[6, 138, 123, 21, 24, 141, 94],⟨areaIndex (2,4,8),true,(129189/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[124, 18, 16, 142, 57, 139, 95],⟨areaIndex (4,8,9),true,(122031/1000000)⟩⟩, .regular ⟨.polynomial 9,[98, 23, 14, 3, 55, 140, 91],⟨areaIndex (2,5,8),true,(41691/250000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 134, 109, 28, 16, 141, 48],⟨areaIndex (0,4,8),true,(18611/200000)⟩⟩, .regular ⟨.polynomial 10,[18, 134, 116, 21, 120, 62, 94],⟨areaIndex (3,4,7),true,(1039/8000)⟩⟩,
   .regular ⟨.polynomial 52,[137, 119, 135, 25, 7, 121, 96],⟨areaIndex (5,7,9),true,(94491/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 120, 0, 20, 14, 122, 51],⟨areaIndex (4,7,9),true,(49041/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(49041/500000)⟩, ⟨areaIndex (5,7,9),true,(94491/1000000)⟩, ⟨areaIndex (3,4,7),true,(1039/8000)⟩,
   ⟨areaIndex (0,4,8),true,(18611/200000)⟩, ⟨areaIndex (2,5,8),true,(41691/250000)⟩, ⟨areaIndex (4,8,9),true,(122031/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(129189/1000000)⟩, ⟨areaIndex (1,5,8),true,(81007/500000)⟩, ⟨areaIndex (0,3,5),true,(13321/125000)⟩,
   ⟨areaIndex (0,5,9),true,(41/400)⟩, ⟨areaIndex (1,3,4),true,(123783/500000)⟩, ⟨areaIndex (3,5,8),true,(109073/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[18, 6, 43, 21, 11, 119, 51],⟨areaIndex (3,7,8),true,(119947/1000000)⟩⟩, .regular ⟨.polynomial 55,[12, 119, 104, 22, 18, 7, 52],⟨areaIndex (3,8,9),true,(29731/200000)⟩⟩,
   .regular ⟨.polynomial 56,[12, 6, 114, 55, 132, 29, 53],⟨areaIndex (1,3,8),true,(190229/1000000)⟩⟩, .regular ⟨.polynomial 12,[139, 19, 136, 122, 56, 5, 55],⟨areaIndex (1,4,7),true,(8137/40000)⟩⟩,
   .regular ⟨.polynomial 14,[140, 47, 137, 53, 57, 3, 56],⟨areaIndex (1,7,8),true,(139151/1000000)⟩⟩, .regular ⟨.polynomial 57,[32, 142, 13, 120, 154, 114, 103],⟨areaIndex (5,7,9),true,(23729/250000)⟩⟩,
   .regular ⟨.polynomial 15,[34, 109, 14, 25, 155, 4, 58],⟨areaIndex (0,8,9),true,(123769/1000000)⟩⟩, .regular ⟨.polynomial 58,[37, 152, 4],⟨areaIndex (0,1,3),true,(222149/500000)⟩⟩,
   .regular ⟨.polynomial 59,[38, 11, 138],⟨areaIndex (0,1,4),true,(86781/250000)⟩⟩, .regular ⟨.polynomial 60,[41, 12, 15],⟨areaIndex (0,2,4),true,(106269/250000)⟩⟩,
   .regular ⟨.polynomial 61,[155, 39, 9],⟨areaIndex (0,3,7),true,(33247/100000)⟩⟩, .regular ⟨.polynomial 62,[156, 4, 9],⟨areaIndex (0,3,9),true,(22839/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(22839/62500)⟩, ⟨areaIndex (0,3,7),true,(33247/100000)⟩, ⟨areaIndex (0,2,4),true,(106269/250000)⟩,
   ⟨areaIndex (0,1,4),true,(86781/250000)⟩, ⟨areaIndex (0,1,3),true,(222149/500000)⟩, ⟨areaIndex (0,8,9),true,(123769/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(23729/250000)⟩, ⟨areaIndex (1,7,8),true,(139151/1000000)⟩, ⟨areaIndex (1,4,7),true,(8137/40000)⟩,
   ⟨areaIndex (1,3,8),true,(190229/1000000)⟩, ⟨areaIndex (3,8,9),true,(29731/200000)⟩, ⟨areaIndex (3,7,8),true,(119947/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[15, 41, 54],⟨areaIndex (0,4,7),true,(61853/200000)⟩⟩, .regular ⟨.polynomial 19,[143, 20, 58],⟨areaIndex (1,4,5),true,(377843/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 141, 14],⟨areaIndex (1,4,9),true,(394507/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 142, 117],⟨areaIndex (1,8,9),true,(325151/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[139, 135, 18],⟨areaIndex (2,3,4),true,(2527/8000)⟩⟩, .regular ⟨.polynomial 64,[23, 21, 62],⟨areaIndex (2,4,5),true,(209391/500000)⟩⟩,
   .regular ⟨.polynomial 65,[137, 133, 18],⟨areaIndex (2,4,9),true,(142041/500000)⟩⟩, .regular ⟨.polynomial 23,[31, 134, 13],⟨areaIndex (2,5,9),true,(11063/31250)⟩⟩,
   .regular ⟨.polynomial 25,[65, 25, 123],⟨areaIndex (4,5,9),true,(16893/50000)⟩⟩, .regular ⟨.polynomial 66,[3],⟨areaIndex (2,4,9),false,(290609/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(33107/50000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(20187/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(20187/31250)⟩, ⟨areaIndex (2,5,9),false,(33107/50000)⟩, ⟨areaIndex (2,4,9),false,(290609/500000)⟩,
   ⟨areaIndex (4,5,9),true,(16893/50000)⟩, ⟨areaIndex (2,5,9),true,(11063/31250)⟩, ⟨areaIndex (2,4,9),true,(142041/500000)⟩,
   ⟨areaIndex (2,4,5),true,(209391/500000)⟩, ⟨areaIndex (2,3,4),true,(2527/8000)⟩, ⟨areaIndex (1,8,9),true,(325151/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(394507/1000000)⟩, ⟨areaIndex (1,4,5),true,(377843/1000000)⟩, ⟨areaIndex (0,4,7),true,(61853/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[7],⟨areaIndex (2,4,5),false,(5473/8000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(290609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[126, 156, 29, 56, 54, 162, 9],⟨areaIndex (2,3,8),true,(68899/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[127, 157, 30, 57, 41, 162, 146],⟨areaIndex (2,7,8),true,(51583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[128, 158, 31, 58, 17, 160, 30],⟨areaIndex (3,7,8),true,(32927/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[129, 159, 32, 59, 17, 160, 140],⟨areaIndex (3,8,9),true,(151513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[129, 157, 167, 65, 179, 83, 7],⟨areaIndex (2,5,7),false,(450277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[129, 154, 20, 45, 179, 14],⟨areaIndex (3,4,7),true,(130123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,5, false⟩,[130, 5, 177, 64, 185, 126, 125],⟨areaIndex (1,5,8),false,(273023/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[131, 6, 178, 65, 41, 60],⟨areaIndex (3,5,8),true,(115297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[131, 149, 171, 48, 172, 38, 137],⟨areaIndex (5,7,8),true,(4121/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[75, 6, 64, 180, 178, 148, 51],⟨areaIndex (4,5,8),true,(25589/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(25589/200000)⟩, ⟨areaIndex (5,7,8),true,(4121/40000)⟩, ⟨areaIndex (3,5,8),true,(115297/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(273023/500000)⟩, ⟨areaIndex (3,4,7),true,(130123/1000000)⟩, ⟨areaIndex (2,5,7),false,(450277/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(151513/1000000)⟩, ⟨areaIndex (3,7,8),true,(32927/250000)⟩, ⟨areaIndex (2,7,8),true,(51583/500000)⟩,
   ⟨areaIndex (2,3,8),true,(68899/200000)⟩, ⟨areaIndex (2,3,4),false,(290609/500000)⟩, ⟨areaIndex (2,4,5),false,(5473/8000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[131, 159, 168, 171, 166, 42, 148],⟨areaIndex (4,7,8),true,(48949/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[129, 146, 164, 169, 190, 45, 46],⟨areaIndex (0,5,7),true,(48061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 6, 157, 161, 193, 30, 29],⟨areaIndex (0,1,7),true,(11867/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[13, 7, 158, 162, 67, 29],⟨areaIndex (0,2,7),true,(46141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[14, 8, 159, 163, 138, 188],⟨areaIndex (0,3,7),false,(586903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 9, 160, 164, 94, 174, 27],⟨areaIndex (1,5,7),true,(87911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[16, 10, 161, 165, 94, 155],⟨areaIndex (3,5,7),false,(75233/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[18, 7, 47, 49, 21, 20],⟨areaIndex (2,8,9),false,(518581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[22, 44, 159, 163, 75, 174, 28],⟨areaIndex (1,7,8),true,(141319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 147, 160, 17, 28, 157, 156],⟨areaIndex (3,4,7),true,(132969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 11, 17, 12, 74, 195, 6],⟨areaIndex (0,2,8),true,(27413/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 12, 18, 13, 183, 100, 182],⟨areaIndex (1,2,8),true,(165541/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(165541/1000000)⟩, ⟨areaIndex (0,2,8),true,(27413/125000)⟩, ⟨areaIndex (3,4,7),true,(132969/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(141319/1000000)⟩, ⟨areaIndex (2,8,9),false,(518581/1000000)⟩, ⟨areaIndex (3,5,7),false,(75233/125000)⟩,
   ⟨areaIndex (1,5,7),true,(87911/250000)⟩, ⟨areaIndex (0,3,7),false,(586903/1000000)⟩, ⟨areaIndex (0,2,7),true,(46141/250000)⟩,
   ⟨areaIndex (0,1,7),true,(11867/62500)⟩, ⟨areaIndex (0,5,7),true,(48061/500000)⟩, ⟨areaIndex (4,7,8),true,(48949/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 151, 53, 12, 39, 201, 74],⟨areaIndex (0,1,8),true,(44733/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 152, 54, 13, 36, 11, 186],⟨areaIndex (0,7,8),true,(31181/250000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 22],⟨areaIndex (0,2,3),true,(36737/50000)⟩⟩, .regular ⟨.polynomial 33,[23, 16],⟨areaIndex (2,3,5),true,(713041/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 189, 179],⟨areaIndex (0,1,9),true,(5873/15625)⟩⟩, .regular ⟨.polynomial 35,[6, 56, 59],⟨areaIndex (0,2,4),true,(110387/250000)⟩⟩,
   .regular ⟨.polynomial 67,[199, 4, 25],⟨areaIndex (0,3,7),true,(43679/125000)⟩⟩, .regular ⟨.polynomial 36,[200, 48, 25],⟨areaIndex (0,3,9),true,(184141/500000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 183, 50],⟨areaIndex (1,5,9),true,(13489/25000)⟩⟩, .regular ⟨.polynomial 37,[12, 184, 159],⟨areaIndex (1,8,9),true,(327319/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[181, 177, 12],⟨areaIndex (2,3,4),true,(318969/1000000)⟩⟩, .regular ⟨.polynomial 39,[65, 63, 23],⟨areaIndex (2,4,5),true,(211949/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(211949/500000)⟩, ⟨areaIndex (2,3,4),true,(318969/1000000)⟩, ⟨areaIndex (1,8,9),true,(327319/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(13489/25000)⟩, ⟨areaIndex (0,3,9),true,(184141/500000)⟩, ⟨areaIndex (0,3,7),true,(43679/125000)⟩,
   ⟨areaIndex (0,2,4),true,(110387/250000)⟩, ⟨areaIndex (0,1,9),true,(5873/15625)⟩, ⟨areaIndex (2,3,5),true,(713041/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(36737/50000)⟩, ⟨areaIndex (0,7,8),true,(31181/250000)⟩, ⟨areaIndex (0,1,8),true,(44733/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[32, 175, 162],⟨areaIndex (2,8,9),true,(144583/500000)⟩⟩, .regular ⟨.polynomial 41,[27, 32, 26],⟨areaIndex (3,5,7),true,(35003/100000)⟩⟩,
   .regular ⟨.polynomial 42,[28, 32, 165],⟨areaIndex (3,5,9),true,(35981/100000)⟩⟩, .regular ⟨.polynomial 43,[27, 26, 28],⟨areaIndex (4,5,7),true,(82217/250000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 69, 167],⟨areaIndex (4,5,9),true,(5359/15625)⟩⟩, .regular ⟨.polynomial 3,[14, 184, 11, 188, 39],⟨areaIndex (0,2,7),true,(23527/125000)⟩⟩,
   .regular ⟨.polynomial 45,[202, 6, 119, 7, 118],⟨areaIndex (1,2,4),true,(228511/1000000)⟩⟩, .regular ⟨.polynomial 4,[15, 186, 190, 7, 41],⟨areaIndex (2,5,7),true,(1137/6250)⟩⟩,
   .regular ⟨.polynomial 5,[76, 41, 213, 16, 166],⟨areaIndex (3,5,8),true,(115677/1000000)⟩⟩, .regular ⟨.polynomial 68,[222, 17, 77, 122, 162],⟨areaIndex (0,2,5),true,(24291/250000)⟩⟩,
   .regular ⟨.polynomial 47,[223, 173, 208, 13, 37],⟨areaIndex (0,5,9),true,(53867/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 184, 214, 19, 46],⟨areaIndex (0,3,5),true,(110139/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(110139/1000000)⟩, ⟨areaIndex (0,5,9),true,(53867/500000)⟩, ⟨areaIndex (0,2,5),true,(24291/250000)⟩,
   ⟨areaIndex (3,5,8),true,(115677/1000000)⟩, ⟨areaIndex (2,5,7),true,(1137/6250)⟩, ⟨areaIndex (1,2,4),true,(228511/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(23527/125000)⟩, ⟨areaIndex (4,5,9),true,(5359/15625)⟩, ⟨areaIndex (4,5,7),true,(82217/250000)⟩,
   ⟨areaIndex (3,5,9),true,(35981/100000)⟩, ⟨areaIndex (3,5,7),true,(35003/100000)⟩, ⟨areaIndex (2,8,9),true,(144583/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[205, 37, 30, 3, 29],⟨areaIndex (1,5,8),true,(88069/500000)⟩⟩, .regular ⟨.polynomial 69,[196, 9, 192, 11, 42],⟨areaIndex (3,4,7),true,(140219/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 219, 204, 23, 26, 222, 175],⟨areaIndex (2,4,8),true,(132127/1000000)⟩⟩, .regular ⟨.polynomial 8,[205, 19, 17, 223, 60, 220, 176],⟨areaIndex (4,8,9),true,(66227/500000)⟩⟩,
   .regular ⟨.polynomial 70,[8, 221, 41, 25, 48, 4, 35],⟨areaIndex (2,5,8),true,(177163/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 215, 190, 30, 17, 222, 129],⟨areaIndex (0,4,8),true,(98657/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 5, 191, 30, 26, 208, 53],⟨areaIndex (1,3,8),true,(201557/1000000)⟩⟩, .regular ⟨.polynomial 52,[41, 200, 216, 27, 8, 202, 177],⟨areaIndex (5,7,9),true,(95743/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 201, 0, 21, 15, 203, 132],⟨areaIndex (4,7,9),true,(51279/500000)⟩⟩, .regular ⟨.polynomial 55,[12, 62, 184, 22, 18, 6, 56],⟨areaIndex (3,8,9),true,(80443/500000)⟩⟩,
   .regular ⟨.polynomial 12,[218, 18, 215, 201, 135, 8, 134],⟨areaIndex (1,4,7),true,(104659/500000)⟩⟩, .regular ⟨.polynomial 72,[24, 3, 202, 20, 206, 18, 60],⟨areaIndex (3,4,7),true,(14483/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(14483/100000)⟩, ⟨areaIndex (1,4,7),true,(104659/500000)⟩, ⟨areaIndex (3,8,9),true,(80443/500000)⟩,
   ⟨areaIndex (4,7,9),true,(51279/500000)⟩, ⟨areaIndex (5,7,9),true,(95743/1000000)⟩, ⟨areaIndex (1,3,8),true,(201557/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(98657/1000000)⟩, ⟨areaIndex (2,5,8),true,(177163/1000000)⟩, ⟨areaIndex (4,8,9),true,(66227/500000)⟩,
   ⟨areaIndex (2,4,8),true,(132127/1000000)⟩, ⟨areaIndex (3,4,7),true,(140219/1000000)⟩, ⟨areaIndex (1,5,8),true,(88069/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[220, 49, 217, 56, 137, 55, 136],⟨areaIndex (1,7,8),true,(144337/1000000)⟩⟩, .regular ⟨.polynomial 57,[33, 222, 13, 200, 15, 194, 183],⟨areaIndex (5,7,9),true,(96103/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 189, 14, 25, 16, 4, 138],⟨areaIndex (0,8,9),true,(63843/500000)⟩⟩, .regular ⟨.polynomial 58,[38, 232, 8],⟨areaIndex (0,1,3),true,(473489/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[39, 10, 218],⟨areaIndex (0,1,4),true,(370589/1000000)⟩⟩, .regular ⟨.polynomial 60,[42, 11, 14],⟨areaIndex (0,2,4),true,(56261/125000)⟩⟩,
   .regular ⟨.polynomial 62,[235, 3, 8],⟨areaIndex (0,3,9),true,(95393/250000)⟩⟩, .regular ⟨.polynomial 63,[13, 41, 54],⟨areaIndex (0,4,7),true,(321279/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 5, 16],⟨areaIndex (0,4,9),true,(358797/1000000)⟩⟩, .regular ⟨.polynomial 19,[223, 20, 57],⟨areaIndex (1,4,5),true,(397083/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 221, 13],⟨areaIndex (1,4,9),true,(101219/250000)⟩⟩, .regular ⟨.polynomial 21,[10, 222, 197],⟨areaIndex (1,8,9),true,(330337/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(330337/1000000)⟩, ⟨areaIndex (1,4,9),true,(101219/250000)⟩, ⟨areaIndex (1,4,5),true,(397083/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(358797/1000000)⟩, ⟨areaIndex (0,4,7),true,(321279/1000000)⟩, ⟨areaIndex (0,3,9),true,(95393/250000)⟩,
   ⟨areaIndex (0,2,4),true,(56261/125000)⟩, ⟨areaIndex (0,1,4),true,(370589/1000000)⟩, ⟨areaIndex (0,1,3),true,(473489/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(63843/500000)⟩, ⟨areaIndex (5,7,9),true,(96103/1000000)⟩, ⟨areaIndex (1,7,8),true,(144337/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[219, 215, 12],⟨areaIndex (2,3,4),true,(33083/100000)⟩⟩, .regular ⟨.polynomial 64,[22, 20, 61],⟨areaIndex (2,4,5),true,(87447/200000)⟩⟩,
   .regular ⟨.polynomial 65,[217, 213, 17],⟨areaIndex (2,4,9),true,(144279/500000)⟩⟩, .regular ⟨.polynomial 23,[31, 214, 13],⟨areaIndex (2,5,9),true,(371023/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[64, 24, 203],⟨areaIndex (4,5,9),true,(353399/1000000)⟩⟩, .regular ⟨.polynomial 66,[3],⟨areaIndex (2,4,9),false,(112553/200000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(646601/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(628977/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,4,5),false,(66917/100000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(112553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[206, 236, 28, 57, 55, 242, 9],⟨areaIndex (2,3,8),true,(349881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[207, 237, 29, 58, 41, 242, 226],⟨areaIndex (2,7,8),true,(2103/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(2103/20000)⟩, ⟨areaIndex (2,3,8),true,(349881/1000000)⟩, ⟨areaIndex (2,3,4),false,(112553/200000)⟩,
   ⟨areaIndex (2,4,5),false,(66917/100000)⟩, ⟨areaIndex (4,5,9),false,(628977/1000000)⟩, ⟨areaIndex (2,5,9),false,(646601/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(112553/200000)⟩, ⟨areaIndex (4,5,9),true,(353399/1000000)⟩, ⟨areaIndex (2,5,9),true,(371023/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(144279/500000)⟩, ⟨areaIndex (2,4,5),true,(87447/200000)⟩, ⟨areaIndex (2,3,4),true,(33083/100000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[208, 238, 30, 59, 53, 240, 24],⟨areaIndex (3,7,8),true,(8653/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[208, 236, 246, 70, 39, 162, 6],⟨areaIndex (2,5,7),false,(4381/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,5, false⟩,[208, 3, 255, 63, 263, 204, 203],⟨areaIndex (1,5,8),false,(269753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[209, 4, 256, 64, 39, 59],⟨areaIndex (3,5,8),true,(29431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[209, 227, 249, 46, 250, 35, 215],⟨areaIndex (5,7,8),true,(52219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[72, 4, 63, 258, 256, 226, 49],⟨areaIndex (4,5,8),true,(1043/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[206, 223, 241, 246, 267, 42, 43],⟨areaIndex (0,5,7),true,(48657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[207, 224, 242, 247, 245, 227, 39],⟨areaIndex (4,7,8),true,(4917/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 32, 235, 239, 271, 28, 27],⟨areaIndex (0,1,7),true,(807/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 33, 236, 240, 66, 27],⟨areaIndex (0,2,7),true,(195799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[12, 34, 237, 241, 216, 266],⟨areaIndex (0,3,7),false,(36059/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 35, 238, 242, 172, 252, 25],⟨areaIndex (1,5,7),true,(71441/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(71441/200000)⟩, ⟨areaIndex (0,3,7),false,(36059/62500)⟩, ⟨areaIndex (0,2,7),true,(195799/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(807/4000)⟩, ⟨areaIndex (4,7,8),true,(4917/50000)⟩, ⟨areaIndex (0,5,7),true,(48657/500000)⟩,
   ⟨areaIndex (4,5,8),true,(1043/8000)⟩, ⟨areaIndex (5,7,8),true,(52219/500000)⟩, ⟨areaIndex (3,5,8),true,(29431/250000)⟩,
   ⟨areaIndex (1,5,8),false,(269753/500000)⟩, ⟨areaIndex (2,5,7),false,(4381/10000)⟩, ⟨areaIndex (3,7,8),true,(8653/62500)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 36, 239, 243, 172, 233],⟨areaIndex (3,5,7),false,(295929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[19, 40, 236, 240, 73, 251, 25],⟨areaIndex (1,7,8),true,(145441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 9, 13, 10, 71, 52, 4],⟨areaIndex (0,2,8),true,(28661/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 10, 14, 11, 259, 176, 258],⟨areaIndex (1,2,8),true,(16933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[20, 227, 48, 10, 35, 277, 71],⟨areaIndex (0,1,8),true,(96339/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 228, 49, 11, 33, 10, 262],⟨areaIndex (0,7,8),true,(127661/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 18],⟨areaIndex (0,2,3),true,(739661/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 14],⟨areaIndex (2,3,5),true,(358219/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 265, 255],⟨areaIndex (0,1,9),true,(1551/4000)⟩⟩, .regular ⟨.polynomial 73,[227, 6, 274],⟨areaIndex (2,3,8),false,(568337/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 52, 55],⟨areaIndex (0,2,4),true,(57509/125000)⟩⟩, .regular ⟨.polynomial 74,[53, 5, 15],⟨areaIndex (0,4,7),true,(162329/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(162329/500000)⟩, ⟨areaIndex (0,2,4),true,(57509/125000)⟩, ⟨areaIndex (2,3,8),false,(568337/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(1551/4000)⟩, ⟨areaIndex (2,3,5),true,(358219/500000)⟩, ⟨areaIndex (0,2,3),true,(739661/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(127661/1000000)⟩, ⟨areaIndex (0,1,8),true,(96339/500000)⟩, ⟨areaIndex (1,2,8),true,(16933/100000)⟩,
   ⟨areaIndex (0,2,8),true,(28661/125000)⟩, ⟨areaIndex (1,7,8),true,(145441/1000000)⟩, ⟨areaIndex (3,5,7),false,(295929/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[12, 259, 46],⟨areaIndex (1,5,9),true,(136577/250000)⟩⟩, .regular ⟨.polynomial 37,[11, 260, 235],⟨areaIndex (1,8,9),true,(331441/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[59, 57, 20],⟨areaIndex (2,4,5),true,(87933/200000)⟩⟩, .regular ⟨.polynomial 40,[27, 250, 237],⟨areaIndex (2,8,9),true,(5823/20000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 27, 23],⟨areaIndex (3,5,7),true,(36061/100000)⟩⟩, .regular ⟨.polynomial 42,[25, 55, 240],⟨areaIndex (3,5,9),true,(37161/100000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 22, 25],⟨areaIndex (4,5,7),true,(333153/1000000)⟩⟩, .regular ⟨.polynomial 44,[25, 63, 242],⟨areaIndex (4,5,9),true,(355829/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[13, 259, 9, 263, 34],⟨areaIndex (0,2,7),true,(99131/500000)⟩⟩, .regular ⟨.polynomial 45,[277, 6, 194, 44, 193],⟨areaIndex (1,2,4),true,(23701/100000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 261, 265, 7, 36],⟨areaIndex (2,5,7),true,(47763/250000)⟩⟩, .regular ⟨.polynomial 5,[71, 36, 288, 15, 241],⟨areaIndex (3,5,8),true,(118079/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(118079/1000000)⟩, ⟨areaIndex (2,5,7),true,(47763/250000)⟩, ⟨areaIndex (1,2,4),true,(23701/100000)⟩,
   ⟨areaIndex (0,2,7),true,(99131/500000)⟩, ⟨areaIndex (4,5,9),true,(355829/1000000)⟩, ⟨areaIndex (4,5,7),true,(333153/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(37161/100000)⟩, ⟨areaIndex (3,5,7),true,(36061/100000)⟩, ⟨areaIndex (2,8,9),true,(5823/20000)⟩,
   ⟨areaIndex (2,4,5),true,(87933/200000)⟩, ⟨areaIndex (1,8,9),true,(331441/1000000)⟩, ⟨areaIndex (1,5,9),true,(136577/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 68,[297, 16, 72, 197, 237],⟨areaIndex (0,2,5),true,(24623/250000)⟩⟩, .regular ⟨.polynomial 47,[298, 248, 283, 12, 34],⟨areaIndex (0,5,9),true,(110203/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 259, 289, 18, 41],⟨areaIndex (0,3,5),true,(113257/1000000)⟩⟩, .regular ⟨.polynomial 49,[280, 34, 27, 3, 26],⟨areaIndex (1,5,8),true,(91583/500000)⟩⟩,
   .regular ⟨.polynomial 69,[271, 9, 267, 11, 38],⟨areaIndex (3,4,7),true,(18409/125000)⟩⟩, .regular ⟨.polynomial 50,[7, 294, 279, 22, 25, 297, 250],⟨areaIndex (2,4,8),true,(67089/500000)⟩⟩,
   .regular ⟨.polynomial 8,[280, 59, 16, 298, 55, 295, 251],⟨areaIndex (4,8,9),true,(135707/1000000)⟩⟩, .regular ⟨.polynomial 70,[8, 296, 38, 24, 43, 4, 32],⟨areaIndex (2,5,8),true,(18533/100000)⟩⟩,
   .regular ⟨.polynomial 51,[55, 290, 265, 29, 17, 297, 204],⟨areaIndex (0,4,8),true,(102513/1000000)⟩⟩, .regular ⟨.polynomial 71,[56, 5, 266, 29, 25, 283, 48],⟨areaIndex (1,3,8),true,(213657/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[22, 275, 291, 57, 61, 277, 252],⟨areaIndex (4,7,9),true,(13239/125000)⟩⟩, .regular ⟨.polynomial 52,[40, 276, 292, 27, 9, 278, 253],⟨areaIndex (5,7,9),true,(603/6250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(603/6250)⟩, ⟨areaIndex (4,7,9),true,(13239/125000)⟩, ⟨areaIndex (1,3,8),true,(213657/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(102513/1000000)⟩, ⟨areaIndex (2,5,8),true,(18533/100000)⟩, ⟨areaIndex (4,8,9),true,(135707/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(67089/500000)⟩, ⟨areaIndex (3,4,7),true,(18409/125000)⟩, ⟨areaIndex (1,5,8),true,(91583/500000)⟩,
   ⟨areaIndex (0,3,5),true,(113257/1000000)⟩, ⟨areaIndex (0,5,9),true,(110203/1000000)⟩, ⟨areaIndex (0,2,5),true,(24623/250000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 54,[19, 6, 43, 59, 12, 275, 51],⟨areaIndex (3,7,8),true,(2807/20000)⟩⟩, .regular ⟨.polynomial 55,[13, 58, 260, 60, 19, 7, 52],⟨areaIndex (3,8,9),true,(10713/62500)⟩⟩,
   .regular ⟨.polynomial 12,[294, 19, 291, 277, 211, 9, 210],⟨areaIndex (1,4,7),true,(106403/500000)⟩⟩, .regular ⟨.polynomial 72,[62, 3, 278, 21, 282, 19, 56],⟨areaIndex (3,4,7),true,(15399/100000)⟩⟩,
   .regular ⟨.polynomial 14,[296, 47, 293, 52, 213, 3, 212],⟨areaIndex (1,7,8),true,(148817/1000000)⟩⟩, .regular ⟨.polynomial 57,[33, 298, 14, 276, 16, 270, 259],⟨areaIndex (5,7,9),true,(48461/500000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 265, 15, 26, 17, 4, 214],⟨areaIndex (0,8,9),true,(13081/100000)⟩⟩, .regular ⟨.polynomial 58,[38, 308, 9],⟨areaIndex (0,1,3),true,(99867/200000)⟩⟩,
   .regular ⟨.polynomial 59,[39, 11, 294],⟨areaIndex (0,1,4),true,(388191/1000000)⟩⟩, .regular ⟨.polynomial 60,[42, 12, 15],⟨areaIndex (0,2,4),true,(465979/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[311, 40, 9],⟨areaIndex (0,3,7),true,(361011/1000000)⟩⟩, .regular ⟨.polynomial 62,[312, 4, 9],⟨areaIndex (0,3,9),true,(197609/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(197609/500000)⟩, ⟨areaIndex (0,3,7),true,(361011/1000000)⟩, ⟨areaIndex (0,2,4),true,(465979/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(388191/1000000)⟩, ⟨areaIndex (0,1,3),true,(99867/200000)⟩, ⟨areaIndex (0,8,9),true,(13081/100000)⟩,
   ⟨areaIndex (5,7,9),true,(48461/500000)⟩, ⟨areaIndex (1,7,8),true,(148817/1000000)⟩, ⟨areaIndex (3,4,7),true,(15399/100000)⟩,
   ⟨areaIndex (1,4,7),true,(106403/500000)⟩, ⟨areaIndex (3,8,9),true,(10713/62500)⟩, ⟨areaIndex (3,7,8),true,(2807/20000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 63,[15, 42, 52],⟨areaIndex (0,4,7),true,(164257/500000)⟩⟩, .regular ⟨.polynomial 18,[16, 6, 18],⟨areaIndex (0,4,9),true,(36903/100000)⟩⟩,
   .regular ⟨.polynomial 19,[300, 22, 56],⟨areaIndex (1,4,5),true,(406541/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 298, 16],⟨areaIndex (1,4,9),true,(205859/500000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 299, 274],⟨areaIndex (1,8,9),true,(334817/1000000)⟩⟩, .regular ⟨.polynomial 22,[296, 292, 13],⟨areaIndex (2,3,4),true,(33999/100000)⟩⟩,
   .regular ⟨.polynomial 64,[24, 22, 60],⟨areaIndex (2,4,5),true,(449883/1000000)⟩⟩, .regular ⟨.polynomial 65,[294, 290, 20],⟨areaIndex (2,4,9),true,(36489/125000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 291, 14],⟨areaIndex (2,5,9),true,(190487/500000)⟩⟩, .regular ⟨.polynomial 25,[63, 26, 280],⟨areaIndex (4,5,9),true,(179541/500000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (2,5,9),false,(320459/500000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(309513/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(309513/500000)⟩, ⟨areaIndex (2,5,9),false,(320459/500000)⟩, ⟨areaIndex (4,5,9),true,(179541/500000)⟩,
   ⟨areaIndex (2,5,9),true,(190487/500000)⟩, ⟨areaIndex (2,4,9),true,(36489/125000)⟩, ⟨areaIndex (2,4,5),true,(449883/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(33999/100000)⟩, ⟨areaIndex (1,8,9),true,(334817/1000000)⟩, ⟨areaIndex (1,4,9),true,(205859/500000)⟩,
   ⟨areaIndex (1,4,5),true,(406541/1000000)⟩, ⟨areaIndex (0,4,9),true,(36903/100000)⟩, ⟨areaIndex (0,4,7),true,(164257/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(66001/100000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,3,4),false,(550117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[282, 312, 29, 57, 55, 318, 8],⟨areaIndex (2,3,8),true,(353909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[283, 313, 30, 58, 42, 318, 302],⟨areaIndex (2,7,8),true,(1663/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[284, 314, 31, 59, 17, 316, 24],⟨areaIndex (3,7,8),true,(5733/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[283, 2, 330, 62, 38, 57],⟨areaIndex (3,5,8),true,(14977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[283, 301, 323, 45, 324, 34, 289],⟨areaIndex (5,7,8),true,(26387/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[68, 2, 61, 332, 330, 300, 48],⟨areaIndex (4,5,8),true,(131711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[280, 297, 315, 320, 318, 300, 37],⟨areaIndex (4,7,8),true,(4939/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[7, 29, 308, 312, 344, 25, 24],⟨areaIndex (0,1,7),true,(52899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 30, 309, 313, 63, 24],⟨areaIndex (0,2,7),true,(203819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[9, 31, 310, 314, 289, 339],⟨areaIndex (0,3,7),false,(142433/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(142433/250000)⟩, ⟨areaIndex (0,2,7),true,(203819/1000000)⟩, ⟨areaIndex (0,1,7),true,(52899/250000)⟩,
   ⟨areaIndex (4,7,8),true,(4939/50000)⟩, ⟨areaIndex (4,5,8),true,(131711/1000000)⟩, ⟨areaIndex (5,7,8),true,(26387/250000)⟩,
   ⟨areaIndex (3,5,8),true,(14977/125000)⟩, ⟨areaIndex (3,7,8),true,(5733/40000)⟩, ⟨areaIndex (2,7,8),true,(1663/15625)⟩,
   ⟨areaIndex (2,3,8),true,(353909/1000000)⟩, ⟨areaIndex (2,3,4),false,(550117/1000000)⟩, ⟨areaIndex (2,4,5),false,(66001/100000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 32, 311, 315, 245, 325, 21],⟨areaIndex (1,5,7),true,(180301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 33, 312, 316, 65, 18],⟨areaIndex (2,5,7),true,(49293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 34, 313, 317, 246, 307],⟨areaIndex (3,5,7),false,(584613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[65, 10, 11, 318, 50, 48, 333],⟨areaIndex (0,5,7),true,(49089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 8, 44, 46, 15],⟨areaIndex (2,5,8),false,(394121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 10, 12, 11, 70, 52, 6],⟨areaIndex (0,2,8),true,(235837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 11, 13, 12, 334, 251, 333],⟨areaIndex (1,2,8),true,(172181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[19, 302, 48, 11, 34, 352, 70],⟨areaIndex (0,1,8),true,(100031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 303, 49, 12, 31, 4, 337],⟨areaIndex (0,7,8),true,(129517/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 17],⟨areaIndex (0,2,3),true,(742799/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 15],⟨areaIndex (2,3,5),true,(71883/100000)⟩⟩, .regular ⟨.polynomial 34,[13, 340, 330],⟨areaIndex (0,1,9),true,(99399/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(99399/250000)⟩, ⟨areaIndex (2,3,5),true,(71883/100000)⟩, ⟨areaIndex (0,2,3),true,(742799/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(129517/1000000)⟩, ⟨areaIndex (0,1,8),true,(100031/500000)⟩, ⟨areaIndex (1,2,8),true,(172181/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(235837/1000000)⟩, ⟨areaIndex (2,5,8),false,(394121/1000000)⟩, ⟨areaIndex (0,5,7),true,(49089/500000)⟩,
   ⟨areaIndex (3,5,7),false,(584613/1000000)⟩, ⟨areaIndex (2,5,7),true,(49293/250000)⟩, ⟨areaIndex (1,5,7),true,(180301/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[6, 51, 54],⟨areaIndex (0,2,4),true,(29533/62500)⟩⟩, .regular ⟨.polynomial 74,[52, 4, 16],⟨areaIndex (0,4,7),true,(33081/100000)⟩⟩,
   .regular ⟨.polynomial 39,[56, 54, 18],⟨areaIndex (2,4,5),true,(451219/1000000)⟩⟩, .regular ⟨.polynomial 76,[13, 322, 45],⟨areaIndex (2,5,9),true,(193547/500000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 323, 310],⟨areaIndex (2,8,9),true,(18277/62500)⟩⟩, .regular ⟨.polynomial 41,[23, 24, 22],⟨areaIndex (3,5,7),true,(368689/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 52, 313],⟨areaIndex (3,5,9),true,(12007/31250)⟩⟩, .regular ⟨.polynomial 43,[23, 22, 24],⟨areaIndex (4,5,7),true,(336039/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 61, 315],⟨areaIndex (4,5,9),true,(180209/500000)⟩⟩, .regular ⟨.polynomial 3,[11, 332, 8, 336, 31],⟨areaIndex (0,2,7),true,(205457/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[350, 7, 267, 40, 266],⟨areaIndex (1,2,4),true,(243381/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 334, 338, 8, 33],⟨areaIndex (2,5,7),true,(98901/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(98901/500000)⟩, ⟨areaIndex (1,2,4),true,(243381/1000000)⟩, ⟨areaIndex (0,2,7),true,(205457/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(180209/500000)⟩, ⟨areaIndex (4,5,7),true,(336039/1000000)⟩, ⟨areaIndex (3,5,9),true,(12007/31250)⟩,
   ⟨areaIndex (3,5,7),true,(368689/1000000)⟩, ⟨areaIndex (2,8,9),true,(18277/62500)⟩, ⟨areaIndex (2,5,9),true,(193547/500000)⟩,
   ⟨areaIndex (2,4,5),true,(451219/1000000)⟩, ⟨areaIndex (0,4,7),true,(33081/100000)⟩, ⟨areaIndex (0,2,4),true,(29533/62500)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 77,[14, 329, 69, 42, 268],⟨areaIndex (0,3,4),true,(59309/500000)⟩⟩, .regular ⟨.polynomial 5,[70, 34, 362, 14, 315],⟨areaIndex (3,5,8),true,(60033/500000)⟩⟩,
   .regular ⟨.polynomial 68,[371, 15, 71, 271, 311],⟨areaIndex (0,2,5),true,(99597/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 332, 362, 16, 38],⟨areaIndex (0,3,5),true,(57661/500000)⟩⟩,
   .regular ⟨.polynomial 78,[1, 323, 358, 12, 23],⟨areaIndex (0,5,9),true,(114843/1000000)⟩⟩, .regular ⟨.polynomial 49,[354, 34, 28, 3, 26],⟨areaIndex (1,5,8),true,(23569/125000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 367, 352, 20, 23, 5, 323],⟨areaIndex (2,4,8),true,(34003/250000)⟩⟩, .regular ⟨.polynomial 8,[353, 55, 50, 6, 51, 368, 324],⟨areaIndex (4,8,9),true,(17399/125000)⟩⟩,
   .regular ⟨.polynomial 70,[8, 369, 37, 22, 40, 4, 32],⟨areaIndex (2,5,8),true,(191441/1000000)⟩⟩, .regular ⟨.polynomial 51,[51, 363, 338, 27, 18, 370, 277],⟨areaIndex (0,4,8),true,(105309/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[52, 4, 339, 27, 23, 356, 45],⟨areaIndex (1,3,8),true,(111339/500000)⟩⟩, .regular ⟨.polynomial 75,[21, 348, 364, 53, 57, 350, 325],⟨areaIndex (4,7,9),true,(5429/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(5429/50000)⟩, ⟨areaIndex (1,3,8),true,(111339/500000)⟩, ⟨areaIndex (0,4,8),true,(105309/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(191441/1000000)⟩, ⟨areaIndex (4,8,9),true,(17399/125000)⟩, ⟨areaIndex (2,4,8),true,(34003/250000)⟩,
   ⟨areaIndex (1,5,8),true,(23569/125000)⟩, ⟨areaIndex (0,5,9),true,(114843/1000000)⟩, ⟨areaIndex (0,3,5),true,(57661/500000)⟩,
   ⟨areaIndex (0,2,5),true,(99597/1000000)⟩, ⟨areaIndex (3,5,8),true,(60033/500000)⟩, ⟨areaIndex (0,3,4),true,(59309/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 52,[32, 349, 365, 25, 7, 351, 326],⟨areaIndex (5,7,9),true,(12163/125000)⟩⟩, .regular ⟨.polynomial 54,[19, 6, 42, 55, 11, 348, 48],⟨areaIndex (3,7,8),true,(73633/500000)⟩⟩,
   .regular ⟨.polynomial 55,[12, 54, 333, 56, 19, 7, 49],⟨areaIndex (3,8,9),true,(180189/1000000)⟩⟩, .regular ⟨.polynomial 12,[367, 19, 364, 350, 284, 71, 283],⟨areaIndex (1,4,7),true,(2697/12500)⟩⟩,
   .regular ⟨.polynomial 72,[58, 3, 351, 21, 355, 19, 53],⟨areaIndex (3,4,7),true,(159667/1000000)⟩⟩, .regular ⟨.polynomial 14,[369, 46, 366, 49, 286, 3, 285],⟨areaIndex (1,7,8),true,(76091/500000)⟩⟩,
   .regular ⟨.polynomial 57,[31, 371, 14, 349, 15, 343, 332],⟨areaIndex (5,7,9),true,(97503/1000000)⟩⟩, .regular ⟨.polynomial 15,[33, 338, 15, 26, 16, 4, 287],⟨areaIndex (0,8,9),true,(133131/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[36, 381, 9],⟨areaIndex (0,1,3),true,(25787/50000)⟩⟩, .regular ⟨.polynomial 59,[37, 11, 367],⟨areaIndex (0,1,4),true,(398371/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[40, 12, 15],⟨areaIndex (0,2,4),true,(238579/500000)⟩⟩, .regular ⟨.polynomial 62,[384, 3, 8],⟨areaIndex (0,3,9),true,(5079/12500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(5079/12500)⟩, ⟨areaIndex (0,2,4),true,(238579/500000)⟩, ⟨areaIndex (0,1,4),true,(398371/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(25787/50000)⟩, ⟨areaIndex (0,8,9),true,(133131/1000000)⟩, ⟨areaIndex (5,7,9),true,(97503/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(76091/500000)⟩, ⟨areaIndex (3,4,7),true,(159667/1000000)⟩, ⟨areaIndex (1,4,7),true,(2697/12500)⟩,
   ⟨areaIndex (3,8,9),true,(180189/1000000)⟩, ⟨areaIndex (3,7,8),true,(73633/500000)⟩, ⟨areaIndex (5,7,9),true,(12163/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[14, 39, 51],⟨areaIndex (0,4,7),true,(166803/500000)⟩⟩, .regular ⟨.polynomial 18,[15, 5, 17],⟨areaIndex (0,4,9),true,(11801/31250)⟩⟩,
   .regular ⟨.polynomial 19,[372, 20, 54],⟨areaIndex (1,4,5),true,(413263/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 370, 15],⟨areaIndex (1,4,9),true,(20867/50000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 371, 346],⟨areaIndex (1,8,9),true,(169091/500000)⟩⟩, .regular ⟨.polynomial 22,[368, 364, 12],⟨areaIndex (2,3,4),true,(345667/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 21, 58],⟨areaIndex (2,4,5),true,(114791/250000)⟩⟩, .regular ⟨.polynomial 65,[366, 362, 19],⟨areaIndex (2,4,9),true,(14729/50000)⟩⟩,
   .regular ⟨.polynomial 23,[32, 363, 13],⟨areaIndex (2,5,9),true,(77661/200000)⟩⟩, .regular ⟨.polynomial 25,[61, 25, 352],⟨areaIndex (4,5,9),true,(363903/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[3],⟨areaIndex (2,4,9),false,(135209/250000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(636097/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(636097/1000000)⟩, ⟨areaIndex (2,4,9),false,(135209/250000)⟩, ⟨areaIndex (4,5,9),true,(363903/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(77661/200000)⟩, ⟨areaIndex (2,4,9),true,(14729/50000)⟩, ⟨areaIndex (2,4,5),true,(114791/250000)⟩,
   ⟨areaIndex (2,3,4),true,(345667/1000000)⟩, ⟨areaIndex (1,8,9),true,(169091/500000)⟩, ⟨areaIndex (1,4,9),true,(20867/50000)⟩,
   ⟨areaIndex (1,4,5),true,(413263/1000000)⟩, ⟨areaIndex (0,4,9),true,(11801/31250)⟩, ⟨areaIndex (0,4,7),true,(166803/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(122339/200000)⟩⟩, .regular ⟨.polynomial 30,[50],⟨areaIndex (3,4,5),false,(28117/100000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(654333/1000000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(135209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[356, 386, 30, 56, 54, 392, 10],⟨areaIndex (2,3,8),true,(71297/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[357, 387, 31, 57, 43, 392, 376],⟨areaIndex (2,7,8),true,(2147/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[356, 1, 403, 60, 38, 55],⟨areaIndex (3,5,8),true,(6061/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[356, 374, 396, 45, 397, 34, 362],⟨areaIndex (5,7,8),true,(106379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[68, 30, 59, 405, 403, 373, 48],⟨areaIndex (4,5,8),true,(2073/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[353, 370, 388, 393, 391, 373, 37],⟨areaIndex (4,7,8),true,(24813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 29, 381, 385, 417, 25, 24],⟨areaIndex (0,1,7),true,(218203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 30, 382, 386, 61, 24],⟨areaIndex (0,2,7),true,(104889/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(104889/500000)⟩, ⟨areaIndex (0,1,7),true,(218203/1000000)⟩, ⟨areaIndex (4,7,8),true,(24813/250000)⟩,
   ⟨areaIndex (4,5,8),true,(2073/15625)⟩, ⟨areaIndex (5,7,8),true,(106379/1000000)⟩, ⟨areaIndex (3,5,8),true,(6061/50000)⟩,
   ⟨areaIndex (2,7,8),true,(2147/20000)⟩, ⟨areaIndex (2,3,8),true,(71297/200000)⟩, ⟨areaIndex (2,3,4),false,(135209/250000)⟩,
   ⟨areaIndex (2,4,5),false,(654333/1000000)⟩, ⟨areaIndex (3,4,5),false,(28117/100000)⟩, ⟨areaIndex (4,5,9),false,(122339/200000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 31, 383, 387, 362, 47],⟨areaIndex (0,3,7),false,(563931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 32, 384, 388, 318, 398, 22],⟨areaIndex (1,5,7),true,(181579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 33, 385, 389, 63, 19],⟨areaIndex (2,5,7),true,(202563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 34, 386, 390, 319, 380],⟨areaIndex (3,5,7),false,(14477/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 35, 387, 391, 13, 14],⟨areaIndex (4,5,7),false,(477649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 8, 44, 46, 14],⟨areaIndex (2,5,8),false,(385649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[15, 9, 45, 47, 19, 18],⟨areaIndex (2,8,9),false,(119813/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 373, 386, 13, 52, 409, 50],⟨areaIndex (0,5,7),true,(24793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 12, 42, 13, 70, 53, 8],⟨areaIndex (0,2,8),true,(240819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 13, 43, 14, 409, 326, 408],⟨areaIndex (1,2,8),true,(17447/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[5, 14, 12, 13, 31, 8],⟨areaIndex (1,5,8),true,(19291/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[22, 378, 51, 14, 37, 428, 71],⟨areaIndex (0,1,8),true,(51373/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(51373/250000)⟩, ⟨areaIndex (1,5,8),true,(19291/100000)⟩, ⟨areaIndex (1,2,8),true,(17447/100000)⟩,
   ⟨areaIndex (0,2,8),true,(240819/1000000)⟩, ⟨areaIndex (0,5,7),true,(24793/250000)⟩, ⟨areaIndex (2,8,9),false,(119813/250000)⟩,
   ⟨areaIndex (2,5,8),false,(385649/1000000)⟩, ⟨areaIndex (4,5,7),false,(477649/1000000)⟩, ⟨areaIndex (3,5,7),false,(14477/25000)⟩,
   ⟨areaIndex (2,5,7),true,(202563/1000000)⟩, ⟨areaIndex (1,5,7),true,(181579/500000)⟩, ⟨areaIndex (0,3,7),false,(563931/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 379, 52, 15, 35, 4, 413],⟨areaIndex (0,7,8),true,(26197/200000)⟩⟩, .regular ⟨.polynomial 32,[0, 19],⟨areaIndex (0,2,3),true,(149037/200000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 18],⟨areaIndex (2,3,5),true,(720579/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 416, 406],⟨areaIndex (0,1,9),true,(404203/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 54, 57],⟨areaIndex (0,2,4),true,(24107/50000)⟩⟩, .regular ⟨.polynomial 74,[55, 4, 19],⟨areaIndex (0,4,7),true,(167773/500000)⟩⟩,
   .regular ⟨.polynomial 79,[412, 7, 21],⟨areaIndex (1,4,5),true,(209291/500000)⟩⟩, .regular ⟨.polynomial 39,[60, 58, 22],⟨areaIndex (2,4,5),true,(3681/8000)⟩⟩,
   .regular ⟨.polynomial 76,[17, 399, 49],⟨areaIndex (2,5,9),true,(196533/500000)⟩⟩, .regular ⟨.polynomial 41,[26, 55, 25],⟨areaIndex (3,5,7),true,(74973/200000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 55, 389],⟨areaIndex (3,5,9),true,(394409/1000000)⟩⟩, .regular ⟨.polynomial 43,[26, 25, 27],⟨areaIndex (4,5,7),true,(338303/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(338303/1000000)⟩, ⟨areaIndex (3,5,9),true,(394409/1000000)⟩, ⟨areaIndex (3,5,7),true,(74973/200000)⟩,
   ⟨areaIndex (2,5,9),true,(196533/500000)⟩, ⟨areaIndex (2,4,5),true,(3681/8000)⟩, ⟨areaIndex (1,4,5),true,(209291/500000)⟩,
   ⟨areaIndex (0,4,7),true,(167773/500000)⟩, ⟨areaIndex (0,2,4),true,(24107/50000)⟩, ⟨areaIndex (0,1,9),true,(404203/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(720579/1000000)⟩, ⟨areaIndex (0,2,3),true,(149037/200000)⟩, ⟨areaIndex (0,7,8),true,(26197/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[27, 64, 391],⟨areaIndex (4,5,9),true,(5701/15625)⟩⟩, .regular ⟨.polynomial 3,[11, 408, 8, 412, 33],⟨areaIndex (0,2,7),true,(42209/200000)⟩⟩,
   .regular ⟨.polynomial 45,[426, 6, 343, 44, 342],⟨areaIndex (1,2,4),true,(247867/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 410, 414, 7, 35],⟨areaIndex (2,5,7),true,(203029/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[14, 405, 72, 46, 344],⟨areaIndex (0,3,4),true,(60179/500000)⟩⟩, .regular ⟨.polynomial 5,[73, 36, 438, 14, 391],⟨areaIndex (3,5,8),true,(60701/500000)⟩⟩,
   .regular ⟨.polynomial 68,[447, 15, 74, 347, 387],⟨areaIndex (0,2,5),true,(12543/125000)⟩⟩, .regular ⟨.polynomial 48,[0, 408, 438, 16, 40],⟨areaIndex (0,3,5),true,(116677/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[1, 399, 434, 11, 26],⟨areaIndex (0,5,9),true,(59493/500000)⟩⟩, .regular ⟨.polynomial 80,[14, 37, 31, 36, 28],⟨areaIndex (1,5,8),true,(97047/500000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 443, 428, 20, 24, 5, 399],⟨areaIndex (2,4,8),true,(34371/250000)⟩⟩, .regular ⟨.polynomial 8,[429, 59, 54, 6, 55, 444, 400],⟨areaIndex (4,8,9),true,(35569/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(35569/250000)⟩, ⟨areaIndex (2,4,8),true,(34371/250000)⟩, ⟨areaIndex (1,5,8),true,(97047/500000)⟩,
   ⟨areaIndex (0,5,9),true,(59493/500000)⟩, ⟨areaIndex (0,3,5),true,(116677/1000000)⟩, ⟨areaIndex (0,2,5),true,(12543/125000)⟩,
   ⟨areaIndex (3,5,8),true,(60701/500000)⟩, ⟨areaIndex (0,3,4),true,(60179/500000)⟩, ⟨areaIndex (2,5,7),true,(203029/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(247867/1000000)⟩, ⟨areaIndex (0,2,7),true,(42209/200000)⟩, ⟨areaIndex (4,5,9),true,(5701/15625)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 70,[8, 445, 40, 22, 42, 4, 35],⟨areaIndex (2,5,8),true,(196263/1000000)⟩⟩, .regular ⟨.polynomial 51,[55, 439, 414, 28, 17, 446, 353],⟨areaIndex (0,4,8),true,(21463/200000)⟩⟩,
   .regular ⟨.polynomial 71,[56, 4, 415, 28, 23, 432, 47],⟨areaIndex (1,3,8),true,(229747/1000000)⟩⟩, .regular ⟨.polynomial 75,[21, 424, 440, 57, 61, 426, 401],⟨areaIndex (4,7,9),true,(22113/200000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 425, 441, 25, 7, 427, 402],⟨areaIndex (5,7,9),true,(98023/1000000)⟩⟩, .regular ⟨.polynomial 81,[443, 57, 408, 24, 8, 6, 50],⟨areaIndex (0,8,9),true,(27079/200000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 7, 46, 60, 12, 425, 51],⟨areaIndex (3,7,8),true,(19027/125000)⟩⟩, .regular ⟨.polynomial 55,[13, 59, 410, 61, 20, 8, 52],⟨areaIndex (3,8,9),true,(37331/200000)⟩⟩,
   .regular ⟨.polynomial 12,[444, 20, 441, 427, 361, 75, 360],⟨areaIndex (1,4,7),true,(218203/1000000)⟩⟩, .regular ⟨.polynomial 72,[63, 4, 428, 22, 432, 20, 57],⟨areaIndex (3,4,7),true,(41069/250000)⟩⟩,
   .regular ⟨.polynomial 14,[446, 50, 443, 52, 363, 3, 362],⟨areaIndex (1,7,8),true,(77301/500000)⟩⟩, .regular ⟨.polynomial 58,[35, 456, 8],⟨areaIndex (0,1,3),true,(528239/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(528239/1000000)⟩, ⟨areaIndex (1,7,8),true,(77301/500000)⟩, ⟨areaIndex (3,4,7),true,(41069/250000)⟩,
   ⟨areaIndex (1,4,7),true,(218203/1000000)⟩, ⟨areaIndex (3,8,9),true,(37331/200000)⟩, ⟨areaIndex (3,7,8),true,(19027/125000)⟩,
   ⟨areaIndex (0,8,9),true,(27079/200000)⟩, ⟨areaIndex (5,7,9),true,(98023/1000000)⟩, ⟨areaIndex (4,7,9),true,(22113/200000)⟩,
   ⟨areaIndex (1,3,8),true,(229747/1000000)⟩, ⟨areaIndex (0,4,8),true,(21463/200000)⟩, ⟨areaIndex (2,5,8),true,(196263/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 59,[36, 10, 442],⟨areaIndex (0,1,4),true,(405807/1000000)⟩⟩, .regular ⟨.polynomial 60,[40, 11, 14],⟨areaIndex (0,2,4),true,(242809/500000)⟩⟩,
   .regular ⟨.polynomial 62,[459, 8, 6],⟨areaIndex (0,3,9),true,(8301/20000)⟩⟩, .regular ⟨.polynomial 63,[13, 38, 53],⟨areaIndex (0,4,7),true,(21097/62500)⟩⟩,
   .regular ⟨.polynomial 18,[14, 10, 16],⟨areaIndex (0,4,9),true,(192493/500000)⟩⟩, .regular ⟨.polynomial 19,[447, 19, 56],⟨areaIndex (1,4,5),true,(209883/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 445, 14],⟨areaIndex (1,4,9),true,(52721/125000)⟩⟩, .regular ⟨.polynomial 21,[8, 446, 421],⟨areaIndex (1,8,9),true,(170301/500000)⟩⟩,
   .regular ⟨.polynomial 22,[443, 439, 10],⟨areaIndex (2,3,4),true,(87569/250000)⟩⟩, .regular ⟨.polynomial 64,[22, 20, 60],⟨areaIndex (2,4,5),true,(466419/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[441, 437, 18],⟨areaIndex (2,4,9),true,(59313/200000)⟩⟩, .regular ⟨.polynomial 23,[31, 438, 18],⟨areaIndex (2,5,9),true,(98513/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(98513/250000)⟩, ⟨areaIndex (2,4,9),true,(59313/200000)⟩, ⟨areaIndex (2,4,5),true,(466419/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(87569/250000)⟩, ⟨areaIndex (1,8,9),true,(170301/500000)⟩, ⟨areaIndex (1,4,9),true,(52721/125000)⟩,
   ⟨areaIndex (1,4,5),true,(209883/500000)⟩, ⟨areaIndex (0,4,9),true,(192493/500000)⟩, ⟨areaIndex (0,4,7),true,(21097/62500)⟩,
   ⟨areaIndex (0,3,9),true,(8301/20000)⟩, ⟨areaIndex (0,2,4),true,(242809/500000)⟩, ⟨areaIndex (0,1,4),true,(405807/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 25,[63, 24, 427],⟨areaIndex (4,5,9),true,(91987/250000)⟩⟩, .regular ⟨.polynomial 66,[3],⟨areaIndex (2,4,9),false,(533581/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(158013/250000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(151487/250000)⟩⟩,
   .regular ⟨.polynomial 30,[49],⟨areaIndex (3,4,5),false,(279421/1000000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(162431/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(533581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[431, 461, 29, 55, 53, 467, 10],⟨areaIndex (2,3,8),true,(179293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[432, 462, 30, 56, 42, 467, 451],⟨areaIndex (2,7,8),true,(108063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[431, 1, 478, 60, 37, 54],⟨areaIndex (3,5,8),true,(6111/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[431, 449, 471, 44, 472, 33, 437],⟨areaIndex (5,7,8),true,(53517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[70, 28, 58, 480, 478, 448, 47],⟨areaIndex (4,5,8),true,(133453/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(133453/1000000)⟩, ⟨areaIndex (5,7,8),true,(53517/500000)⟩, ⟨areaIndex (3,5,8),true,(6111/50000)⟩,
   ⟨areaIndex (2,7,8),true,(108063/1000000)⟩, ⟨areaIndex (2,3,8),true,(179293/500000)⟩, ⟨areaIndex (2,3,4),false,(533581/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(162431/250000)⟩, ⟨areaIndex (3,4,5),false,(279421/1000000)⟩, ⟨areaIndex (4,5,9),false,(151487/250000)⟩,
   ⟨areaIndex (2,5,9),false,(158013/250000)⟩, ⟨areaIndex (2,4,9),false,(533581/1000000)⟩, ⟨areaIndex (4,5,9),true,(91987/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[428, 445, 463, 468, 466, 448, 36],⟨areaIndex (4,7,8),true,(99669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 27, 456, 460, 492, 25, 24],⟨areaIndex (0,1,7),true,(223379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 28, 457, 461, 60, 24],⟨areaIndex (0,2,7),true,(214521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 29, 458, 462, 437, 46],⟨areaIndex (0,3,7),false,(279593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 30, 459, 463, 393, 473, 22],⟨areaIndex (1,5,7),true,(91359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 31, 460, 464, 62, 19],⟨areaIndex (2,5,7),true,(103443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 32, 461, 465, 394, 455],⟨areaIndex (3,5,7),false,(287311/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 33, 462, 466, 13, 14],⟨areaIndex (4,5,7),false,(23597/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 8, 43, 45, 14],⟨areaIndex (2,5,8),false,(378787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[15, 9, 44, 46, 19, 18],⟨areaIndex (2,8,9),false,(118121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[0, 448, 461, 13, 51, 484, 49],⟨areaIndex (0,5,7),true,(25097/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[4, 12, 40, 13, 69, 52, 8],⟨areaIndex (0,2,8),true,(122371/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(122371/500000)⟩, ⟨areaIndex (0,5,7),true,(25097/250000)⟩, ⟨areaIndex (2,8,9),false,(118121/250000)⟩,
   ⟨areaIndex (2,5,8),false,(378787/1000000)⟩, ⟨areaIndex (4,5,7),false,(23597/50000)⟩, ⟨areaIndex (3,5,7),false,(287311/500000)⟩,
   ⟨areaIndex (2,5,7),true,(103443/500000)⟩, ⟨areaIndex (1,5,7),true,(91359/250000)⟩, ⟨areaIndex (0,3,7),false,(279593/500000)⟩,
   ⟨areaIndex (0,2,7),true,(214521/1000000)⟩, ⟨areaIndex (0,1,7),true,(223379/1000000)⟩, ⟨areaIndex (4,7,8),true,(99669/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 13, 41, 14, 484, 401, 483],⟨areaIndex (1,2,8),true,(44229/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[5, 14, 12, 13, 31, 8],⟨areaIndex (1,5,8),true,(198537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[22, 453, 50, 14, 37, 503, 70],⟨areaIndex (0,1,8),true,(209547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 454, 51, 15, 35, 4, 488],⟨areaIndex (0,7,8),true,(33067/250000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 19],⟨areaIndex (0,2,3),true,(747181/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 18],⟨areaIndex (2,3,5),true,(721947/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 491, 481],⟨areaIndex (0,1,9),true,(409379/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 53, 56],⟨areaIndex (0,2,4),true,(489541/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[54, 4, 19],⟨areaIndex (0,4,7),true,(84813/250000)⟩⟩, .regular ⟨.polynomial 79,[487, 7, 21],⟨areaIndex (1,4,5),true,(42499/100000)⟩⟩,
   .regular ⟨.polynomial 39,[59, 57, 22],⟨areaIndex (2,4,5),true,(292/625)⟩⟩, .regular ⟨.polynomial 76,[17, 474, 54],⟨areaIndex (2,5,9),true,(397909/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(397909/1000000)⟩, ⟨areaIndex (2,4,5),true,(292/625)⟩, ⟨areaIndex (1,4,5),true,(42499/100000)⟩,
   ⟨areaIndex (0,4,7),true,(84813/250000)⟩, ⟨areaIndex (0,2,4),true,(489541/1000000)⟩, ⟨areaIndex (0,1,9),true,(409379/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(721947/1000000)⟩, ⟨areaIndex (0,2,3),true,(747181/1000000)⟩, ⟨areaIndex (0,7,8),true,(33067/250000)⟩,
   ⟨areaIndex (0,1,8),true,(209547/1000000)⟩, ⟨areaIndex (1,5,8),true,(198537/1000000)⟩, ⟨areaIndex (1,2,8),true,(44229/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 41,[26, 53, 25],⟨areaIndex (3,5,7),true,(38147/100000)⟩⟩, .regular ⟨.polynomial 42,[27, 53, 464],⟨areaIndex (3,5,9),true,(643/1600)⟩⟩,
   .regular ⟨.polynomial 43,[26, 25, 27],⟨areaIndex (4,5,7),true,(85039/250000)⟩⟩, .regular ⟨.polynomial 44,[27, 63, 466],⟨areaIndex (4,5,9),true,(368729/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 483, 8, 487, 33],⟨areaIndex (0,2,7),true,(215553/1000000)⟩⟩, .regular ⟨.polynomial 45,[501, 6, 418, 44, 417],⟨areaIndex (1,2,4),true,(251461/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 485, 489, 7, 35],⟨areaIndex (2,5,7),true,(207261/1000000)⟩⟩, .regular ⟨.polynomial 77,[14, 480, 71, 46, 419],⟨areaIndex (0,3,4),true,(15209/125000)⟩⟩,
   .regular ⟨.polynomial 5,[72, 36, 513, 14, 466],⟨areaIndex (3,5,8),true,(122363/1000000)⟩⟩, .regular ⟨.polynomial 46,[505, 482, 502, 48, 421],⟨areaIndex (1,3,4),true,(136757/500000)⟩⟩,
   .regular ⟨.polynomial 68,[523, 16, 74, 423, 463],⟨areaIndex (0,2,5),true,(20171/200000)⟩⟩, .regular ⟨.polynomial 48,[0, 484, 514, 17, 41],⟨areaIndex (0,3,5),true,(117773/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(117773/1000000)⟩, ⟨areaIndex (0,2,5),true,(20171/200000)⟩, ⟨areaIndex (1,3,4),true,(136757/500000)⟩,
   ⟨areaIndex (3,5,8),true,(122363/1000000)⟩, ⟨areaIndex (0,3,4),true,(15209/125000)⟩, ⟨areaIndex (2,5,7),true,(207261/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(251461/1000000)⟩, ⟨areaIndex (0,2,7),true,(215553/1000000)⟩, ⟨areaIndex (4,5,9),true,(368729/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(85039/250000)⟩, ⟨areaIndex (3,5,9),true,(643/1600)⟩, ⟨areaIndex (3,5,7),true,(38147/100000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 78,[1, 475, 510, 12, 27],⟨areaIndex (0,5,9),true,(15307/125000)⟩⟩, .regular ⟨.polynomial 80,[15, 38, 32, 37, 29],⟨areaIndex (1,5,8),true,(99861/500000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 519, 504, 21, 25, 6, 475],⟨areaIndex (2,4,8),true,(69377/500000)⟩⟩, .regular ⟨.polynomial 8,[505, 60, 55, 7, 56, 520, 476],⟨areaIndex (4,8,9),true,(9041/62500)⟩⟩,
   .regular ⟨.polynomial 70,[9, 521, 41, 23, 43, 4, 36],⟨areaIndex (2,5,8),true,(25031/125000)⟩⟩, .regular ⟨.polynomial 51,[56, 515, 490, 29, 18, 522, 429],⟨areaIndex (0,4,8),true,(21783/200000)⟩⟩,
   .regular ⟨.polynomial 71,[57, 4, 491, 29, 24, 508, 48],⟨areaIndex (1,3,8),true,(118167/500000)⟩⟩, .regular ⟨.polynomial 75,[22, 500, 516, 58, 62, 502, 477],⟨areaIndex (4,7,9),true,(112201/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[33, 501, 517, 26, 7, 503, 478],⟨areaIndex (5,7,9),true,(3083/31250)⟩⟩, .regular ⟨.polynomial 81,[519, 58, 484, 25, 8, 6, 51],⟨areaIndex (0,8,9),true,(8667/62500)⟩⟩,
   .regular ⟨.polynomial 54,[21, 7, 47, 61, 13, 501, 52],⟨areaIndex (3,7,8),true,(39171/250000)⟩⟩, .regular ⟨.polynomial 55,[14, 60, 486, 62, 21, 8, 53],⟨areaIndex (3,8,9),true,(191813/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(191813/1000000)⟩, ⟨areaIndex (3,7,8),true,(39171/250000)⟩, ⟨areaIndex (0,8,9),true,(8667/62500)⟩,
   ⟨areaIndex (5,7,9),true,(3083/31250)⟩, ⟨areaIndex (4,7,9),true,(112201/1000000)⟩, ⟨areaIndex (1,3,8),true,(118167/500000)⟩,
   ⟨areaIndex (0,4,8),true,(21783/200000)⟩, ⟨areaIndex (2,5,8),true,(25031/125000)⟩, ⟨areaIndex (4,8,9),true,(9041/62500)⟩,
   ⟨areaIndex (2,4,8),true,(69377/500000)⟩, ⟨areaIndex (1,5,8),true,(99861/500000)⟩, ⟨areaIndex (0,5,9),true,(15307/125000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 12,[520, 21, 517, 503, 437, 74, 436],⟨areaIndex (1,4,7),true,(22019/100000)⟩⟩, .regular ⟨.polynomial 72,[64, 4, 504, 23, 508, 21, 58],⟨areaIndex (3,4,7),true,(8403/50000)⟩⟩,
   .regular ⟨.polynomial 14,[522, 51, 519, 53, 439, 3, 438],⟨areaIndex (1,7,8),true,(156677/1000000)⟩⟩, .regular ⟨.polynomial 58,[36, 532, 8],⟨areaIndex (0,1,3),true,(538881/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[37, 10, 518],⟨areaIndex (0,1,4),true,(205731/500000)⟩⟩, .regular ⟨.polynomial 60,[41, 11, 14],⟨areaIndex (0,2,4),true,(492411/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[535, 8, 6],⟨areaIndex (0,3,9),true,(84697/200000)⟩⟩, .regular ⟨.polynomial 63,[13, 39, 54],⟨areaIndex (0,4,7),true,(85213/250000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 10, 16],⟨areaIndex (0,4,9),true,(392243/1000000)⟩⟩, .regular ⟨.polynomial 19,[523, 19, 57],⟨areaIndex (1,4,5),true,(17047/40000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 521, 14],⟨areaIndex (1,4,9),true,(425391/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 522, 497],⟨areaIndex (1,8,9),true,(342677/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(342677/1000000)⟩, ⟨areaIndex (1,4,9),true,(425391/1000000)⟩, ⟨areaIndex (1,4,5),true,(17047/40000)⟩,
   ⟨areaIndex (0,4,9),true,(392243/1000000)⟩, ⟨areaIndex (0,4,7),true,(85213/250000)⟩, ⟨areaIndex (0,3,9),true,(84697/200000)⟩,
   ⟨areaIndex (0,2,4),true,(492411/1000000)⟩, ⟨areaIndex (0,1,4),true,(205731/500000)⟩, ⟨areaIndex (0,1,3),true,(538881/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(156677/1000000)⟩, ⟨areaIndex (3,4,7),true,(8403/50000)⟩, ⟨areaIndex (1,4,7),true,(22019/100000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 22,[519, 515, 10],⟨areaIndex (2,3,4),true,(17703/50000)⟩⟩, .regular ⟨.polynomial 64,[22, 20, 61],⟨areaIndex (2,4,5),true,(94491/200000)⟩⟩,
   .regular ⟨.polynomial 65,[517, 513, 18],⟨areaIndex (2,4,9),true,(298201/1000000)⟩⟩, .regular ⟨.polynomial 23,[32, 514, 18],⟨areaIndex (2,5,9),true,(398917/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[64, 24, 503],⟨areaIndex (4,5,9),true,(371109/1000000)⟩⟩, .regular ⟨.polynomial 82,[31],⟨areaIndex (0,1,4),false,(363243/500000)⟩⟩,
   .regular ⟨.polynomial 66,[4],⟨areaIndex (2,4,9),false,(105509/200000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,5,9),false,(628891/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(601083/1000000)⟩⟩, .regular ⟨.polynomial 30,[51],⟨areaIndex (3,4,5),false,(278053/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(32297/50000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(105509/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(105509/200000)⟩, ⟨areaIndex (2,4,5),false,(32297/50000)⟩, ⟨areaIndex (3,4,5),false,(278053/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(601083/1000000)⟩, ⟨areaIndex (2,5,9),false,(628891/1000000)⟩, ⟨areaIndex (2,4,9),false,(105509/200000)⟩,
   ⟨areaIndex (0,1,4),false,(363243/500000)⟩, ⟨areaIndex (4,5,9),true,(371109/1000000)⟩, ⟨areaIndex (2,5,9),true,(398917/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(298201/1000000)⟩, ⟨areaIndex (2,4,5),true,(94491/200000)⟩, ⟨areaIndex (2,3,4),true,(17703/50000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[6, 538, 30, 57, 55, 544, 11],⟨areaIndex (2,3,8),true,(360583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[7, 539, 31, 58, 44, 544, 528],⟨areaIndex (2,7,8),true,(6793/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[508, 1, 555, 62, 38, 56],⟨areaIndex (3,5,8),true,(30767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[508, 526, 548, 46, 549, 34, 514],⟨areaIndex (5,7,8),true,(13447/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[72, 29, 60, 557, 555, 525, 49],⟨areaIndex (4,5,8),true,(26821/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[505, 522, 540, 545, 543, 525, 37],⟨areaIndex (4,7,8),true,(99991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 28, 533, 537, 569, 26, 25],⟨areaIndex (0,1,7),true,(7117/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 29, 534, 538, 62, 25],⟨areaIndex (0,2,7),true,(8741/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 30, 535, 539, 514, 48],⟨areaIndex (0,3,7),false,(277581/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 31, 536, 540, 553, 51],⟨areaIndex (1,2,7),true,(46757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 32, 537, 541, 471, 551, 24],⟨areaIndex (1,5,7),true,(73511/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 33, 538, 542, 65, 21],⟨areaIndex (2,5,7),true,(210559/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(210559/1000000)⟩, ⟨areaIndex (1,5,7),true,(73511/200000)⟩, ⟨areaIndex (1,2,7),true,(46757/500000)⟩,
   ⟨areaIndex (0,3,7),false,(277581/500000)⟩, ⟨areaIndex (0,2,7),true,(8741/40000)⟩, ⟨areaIndex (0,1,7),true,(7117/31250)⟩,
   ⟨areaIndex (4,7,8),true,(99991/1000000)⟩, ⟨areaIndex (4,5,8),true,(26821/200000)⟩, ⟨areaIndex (5,7,8),true,(13447/125000)⟩,
   ⟨areaIndex (3,5,8),true,(30767/250000)⟩, ⟨areaIndex (2,7,8),true,(6793/62500)⟩, ⟨areaIndex (2,3,8),true,(360583/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 34, 539, 543, 472, 533],⟨areaIndex (3,5,7),false,(570819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 35, 540, 544, 14, 15],⟨areaIndex (4,5,7),false,(93443/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 9, 45, 47, 15],⟨areaIndex (2,5,8),false,(373081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 10, 46, 48, 20, 19],⟨areaIndex (2,8,9),false,(116727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 11, 47, 49, 27, 537],⟨areaIndex (3,4,8),true,(23371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 527, 540, 15, 54, 563, 52],⟨areaIndex (0,5,7),true,(101421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 14, 43, 15, 73, 55, 10],⟨areaIndex (0,2,8),true,(24803/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 15, 44, 16, 563, 480, 9],⟨areaIndex (1,2,8),true,(22423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[6, 16, 14, 15, 34, 9],⟨areaIndex (1,5,8),true,(101813/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 532, 53, 16, 40, 582, 74],⟨areaIndex (0,1,8),true,(106429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 533, 54, 17, 38, 4, 567],⟨areaIndex (0,7,8),true,(66687/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 21],⟨areaIndex (0,2,3),true,(46807/62500)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(46807/62500)⟩, ⟨areaIndex (0,7,8),true,(66687/500000)⟩, ⟨areaIndex (0,1,8),true,(106429/500000)⟩,
   ⟨areaIndex (1,5,8),true,(101813/500000)⟩, ⟨areaIndex (1,2,8),true,(22423/125000)⟩, ⟨areaIndex (0,2,8),true,(24803/100000)⟩,
   ⟨areaIndex (0,5,7),true,(101421/1000000)⟩, ⟨areaIndex (3,4,8),true,(23371/250000)⟩, ⟨areaIndex (2,8,9),false,(116727/250000)⟩,
   ⟨areaIndex (2,5,8),false,(373081/1000000)⟩, ⟨areaIndex (4,5,7),false,(93443/200000)⟩, ⟨areaIndex (3,5,7),false,(570819/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 33,[22, 20],⟨areaIndex (2,3,5),true,(361557/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 570, 560],⟨areaIndex (0,1,9),true,(25859/62500)⟩⟩,
   .regular ⟨.polynomial 35,[7, 56, 59],⟨areaIndex (0,2,4),true,(495699/1000000)⟩⟩, .regular ⟨.polynomial 74,[57, 4, 21],⟨areaIndex (0,4,7),true,(8557/25000)⟩⟩,
   .regular ⟨.polynomial 83,[18, 568, 559],⟨areaIndex (1,2,3),true,(139757/500000)⟩⟩, .regular ⟨.polynomial 79,[567, 8, 24],⟨areaIndex (1,4,5),true,(430731/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[63, 61, 25],⟨areaIndex (2,4,5),true,(473107/1000000)⟩⟩, .regular ⟨.polynomial 76,[19, 554, 58],⟨areaIndex (2,5,9),true,(80443/200000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 57, 28],⟨areaIndex (3,5,7),true,(6052/15625)⟩⟩, .regular ⟨.polynomial 42,[30, 57, 544],⟨areaIndex (3,5,9),true,(407881/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 28, 30],⟨areaIndex (4,5,7),true,(42709/125000)⟩⟩, .regular ⟨.polynomial 44,[30, 67, 546],⟨areaIndex (4,5,9),true,(371761/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(371761/1000000)⟩, ⟨areaIndex (4,5,7),true,(42709/125000)⟩, ⟨areaIndex (3,5,9),true,(407881/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(6052/15625)⟩, ⟨areaIndex (2,5,9),true,(80443/200000)⟩, ⟨areaIndex (2,4,5),true,(473107/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(430731/1000000)⟩, ⟨areaIndex (1,2,3),true,(139757/500000)⟩, ⟨areaIndex (0,4,7),true,(8557/25000)⟩,
   ⟨areaIndex (0,2,4),true,(495699/1000000)⟩, ⟨areaIndex (0,1,9),true,(25859/62500)⟩, ⟨areaIndex (2,3,5),true,(361557/500000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 3,[12, 563, 9, 567, 36],⟨areaIndex (0,2,7),true,(21941/100000)⟩⟩, .regular ⟨.polynomial 45,[8, 6, 498, 48, 497],⟨areaIndex (1,2,4),true,(25471/100000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 565, 569, 7, 38],⟨areaIndex (2,5,7),true,(210879/1000000)⟩⟩, .regular ⟨.polynomial 77,[15, 560, 75, 50, 499],⟨areaIndex (0,3,4),true,(30691/250000)⟩⟩,
   .regular ⟨.polynomial 5,[76, 39, 593, 15, 546],⟨areaIndex (3,5,8),true,(12319/100000)⟩⟩, .regular ⟨.polynomial 46,[12, 562, 582, 52, 501],⟨areaIndex (1,3,4),true,(69053/250000)⟩⟩,
   .regular ⟨.polynomial 68,[603, 17, 78, 503, 543],⟨areaIndex (0,2,5),true,(4051/40000)⟩⟩, .regular ⟨.polynomial 48,[0, 564, 594, 18, 44],⟨areaIndex (0,3,5),true,(29673/250000)⟩⟩,
   .regular ⟨.polynomial 78,[1, 555, 590, 12, 29],⟨areaIndex (0,5,9),true,(125507/1000000)⟩⟩, .regular ⟨.polynomial 80,[15, 41, 34, 40, 31],⟨areaIndex (1,5,8),true,(8187/40000)⟩⟩,
   .regular ⟨.polynomial 84,[586, 7, 35, 577, 33],⟨areaIndex (1,2,7),true,(589/6250)⟩⟩, .regular ⟨.polynomial 50,[9, 600, 585, 23, 27, 7, 556],⟨areaIndex (2,4,8),true,(139917/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(139917/1000000)⟩, ⟨areaIndex (1,2,7),true,(589/6250)⟩, ⟨areaIndex (1,5,8),true,(8187/40000)⟩,
   ⟨areaIndex (0,5,9),true,(125507/1000000)⟩, ⟨areaIndex (0,3,5),true,(29673/250000)⟩, ⟨areaIndex (0,2,5),true,(4051/40000)⟩,
   ⟨areaIndex (1,3,4),true,(69053/250000)⟩, ⟨areaIndex (3,5,8),true,(12319/100000)⟩, ⟨areaIndex (0,3,4),true,(30691/250000)⟩,
   ⟨areaIndex (2,5,7),true,(210879/1000000)⟩, ⟨areaIndex (1,2,4),true,(25471/100000)⟩, ⟨areaIndex (0,2,7),true,(21941/100000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 8,[586, 65, 60, 8, 61, 601, 557],⟨areaIndex (4,8,9),true,(18347/125000)⟩⟩, .regular ⟨.polynomial 70,[10, 602, 45, 25, 47, 5, 40],⟨areaIndex (2,5,8),true,(203683/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[61, 596, 571, 31, 19, 603, 510],⟨areaIndex (0,4,8),true,(55123/500000)⟩⟩, .regular ⟨.polynomial 71,[62, 5, 572, 31, 26, 589, 52],⟨areaIndex (1,3,8),true,(242127/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[24, 581, 597, 63, 67, 583, 558],⟨areaIndex (4,7,9),true,(113671/1000000)⟩⟩, .regular ⟨.polynomial 52,[35, 582, 598, 28, 8, 584, 559],⟨areaIndex (5,7,9),true,(24801/250000)⟩⟩,
   .regular ⟨.polynomial 81,[600, 63, 565, 27, 9, 6, 55],⟨areaIndex (0,8,9),true,(8843/62500)⟩⟩, .regular ⟨.polynomial 54,[22, 7, 51, 66, 14, 582, 56],⟨areaIndex (3,7,8),true,(160601/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 65, 567, 67, 22, 8, 57],⟨areaIndex (3,8,9),true,(98099/500000)⟩⟩, .regular ⟨.polynomial 12,[28, 22, 598, 584, 518, 79, 517],⟨areaIndex (1,4,7),true,(111007/500000)⟩⟩,
   .regular ⟨.polynomial 72,[69, 4, 585, 24, 589, 22, 62],⟨areaIndex (3,4,7),true,(171143/1000000)⟩⟩, .regular ⟨.polynomial 14,[30, 55, 600, 57, 520, 3, 519],⟨areaIndex (1,7,8),true,(79273/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(79273/500000)⟩, ⟨areaIndex (3,4,7),true,(171143/1000000)⟩, ⟨areaIndex (1,4,7),true,(111007/500000)⟩,
   ⟨areaIndex (3,8,9),true,(98099/500000)⟩, ⟨areaIndex (3,7,8),true,(160601/1000000)⟩, ⟨areaIndex (0,8,9),true,(8843/62500)⟩,
   ⟨areaIndex (5,7,9),true,(24801/250000)⟩, ⟨areaIndex (4,7,9),true,(113671/1000000)⟩, ⟨areaIndex (1,3,8),true,(242127/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(55123/500000)⟩, ⟨areaIndex (2,5,8),true,(203683/1000000)⟩, ⟨areaIndex (4,8,9),true,(18347/125000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 58,[38, 613, 8],⟨areaIndex (0,1,3),true,(109597/200000)⟩⟩, .regular ⟨.polynomial 59,[39, 10, 599],⟨areaIndex (0,1,4),true,(52013/125000)⟩⟩,
   .regular ⟨.polynomial 60,[43, 11, 14],⟨areaIndex (0,2,4),true,(498193/1000000)⟩⟩, .regular ⟨.polynomial 62,[616, 8, 6],⟨areaIndex (0,3,9),true,(215343/500000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 41, 58],⟨areaIndex (0,4,7),true,(343611/1000000)⟩⟩, .regular ⟨.polynomial 18,[14, 10, 16],⟨areaIndex (0,4,9),true,(39851/100000)⟩⟩,
   .regular ⟨.polynomial 85,[19, 606, 597],⟨areaIndex (1,2,3),true,(3503/12500)⟩⟩, .regular ⟨.polynomial 19,[605, 21, 62],⟨areaIndex (1,4,5),true,(21589/50000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 603, 15],⟨areaIndex (1,4,9),true,(85737/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 604, 579],⟨areaIndex (1,8,9),true,(172273/500000)⟩⟩,
   .regular ⟨.polynomial 22,[601, 597, 11],⟨areaIndex (2,3,4),true,(357143/1000000)⟩⟩, .regular ⟨.polynomial 64,[23, 21, 66],⟨areaIndex (2,4,5),true,(95541/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(95541/200000)⟩, ⟨areaIndex (2,3,4),true,(357143/1000000)⟩, ⟨areaIndex (1,8,9),true,(172273/500000)⟩,
   ⟨areaIndex (1,4,9),true,(85737/200000)⟩, ⟨areaIndex (1,4,5),true,(21589/50000)⟩, ⟨areaIndex (1,2,3),true,(3503/12500)⟩,
   ⟨areaIndex (0,4,9),true,(39851/100000)⟩, ⟨areaIndex (0,4,7),true,(343611/1000000)⟩, ⟨areaIndex (0,3,9),true,(215343/500000)⟩,
   ⟨areaIndex (0,2,4),true,(498193/1000000)⟩, ⟨areaIndex (0,1,4),true,(52013/125000)⟩, ⟨areaIndex (0,1,3),true,(109597/200000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 65,[599, 595, 19],⟨areaIndex (2,4,9),true,(299671/1000000)⟩⟩, .regular ⟨.polynomial 23,[34, 596, 19],⟨areaIndex (2,5,9),true,(403083/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[69, 25, 585],⟨areaIndex (4,5,9),true,(373881/1000000)⟩⟩, .regular ⟨.polynomial 82,[33],⟨areaIndex (0,1,4),false,(180947/250000)⟩⟩,
   .regular ⟨.polynomial 66,[4],⟨areaIndex (2,4,9),false,(104459/200000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,5,9),false,(626119/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(596917/1000000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (1,2,5),true,(3503/12500)⟩⟩,
   .regular ⟨.polynomial 30,[55],⟨areaIndex (3,4,5),false,(138443/500000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(642857/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(104459/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[7, 621, 32, 61, 59, 16, 12],⟨areaIndex (2,3,8),true,(90769/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(90769/250000)⟩, ⟨areaIndex (2,3,4),false,(104459/200000)⟩, ⟨areaIndex (2,4,5),false,(642857/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(138443/500000)⟩, ⟨areaIndex (1,2,5),true,(3503/12500)⟩, ⟨areaIndex (4,5,9),false,(596917/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(626119/1000000)⟩, ⟨areaIndex (2,4,9),false,(104459/200000)⟩, ⟨areaIndex (0,1,4),false,(180947/250000)⟩,
   ⟨areaIndex (4,5,9),true,(373881/1000000)⟩, ⟨areaIndex (2,5,9),true,(403083/1000000)⟩, ⟨areaIndex (2,4,9),true,(299671/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 622, 33, 62, 47, 37, 611],⟨areaIndex (2,7,8),true,(109431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[591, 1, 638, 66, 41, 60],⟨areaIndex (3,5,8),true,(61947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[591, 609, 631, 49, 632, 36, 597],⟨areaIndex (5,7,8),true,(54021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[78, 31, 64, 640, 638, 608, 52],⟨areaIndex (4,5,8),true,(134657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[588, 605, 623, 628, 626, 71, 39],⟨areaIndex (4,7,8),true,(12543/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 30, 616, 620, 652, 28, 27],⟨areaIndex (0,1,7),true,(115773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 31, 617, 621, 66, 27],⟨areaIndex (0,2,7),true,(222059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[8, 32, 618, 622, 597, 51],⟨areaIndex (0,3,7),false,(137899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[9, 33, 619, 623, 25, 54],⟨areaIndex (1,2,7),true,(95253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 34, 620, 624, 13, 634, 25],⟨areaIndex (1,5,7),true,(370241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[11, 35, 621, 625, 69, 22],⟨areaIndex (2,5,7),true,(106909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 36, 622, 626, 555, 616],⟨areaIndex (3,5,7),false,(7093/12500)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(7093/12500)⟩, ⟨areaIndex (2,5,7),true,(106909/500000)⟩, ⟨areaIndex (1,5,7),true,(370241/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(95253/1000000)⟩, ⟨areaIndex (0,3,7),false,(137899/250000)⟩, ⟨areaIndex (0,2,7),true,(222059/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(115773/500000)⟩, ⟨areaIndex (4,7,8),true,(12543/125000)⟩, ⟨areaIndex (4,5,8),true,(134657/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(54021/500000)⟩, ⟨areaIndex (3,5,8),true,(61947/500000)⟩, ⟨areaIndex (2,7,8),true,(109431/1000000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 37, 623, 627, 14, 15],⟨areaIndex (4,5,7),false,(18529/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 9, 47, 49, 15],⟨areaIndex (2,5,8),false,(368283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 10, 48, 50, 21, 20],⟨areaIndex (2,8,9),false,(462073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[17, 11, 49, 51, 28, 620],⟨areaIndex (3,4,8),true,(1901/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 610, 623, 15, 57, 646, 55],⟨areaIndex (0,5,7),true,(102363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 14, 45, 15, 77, 58, 10],⟨areaIndex (0,2,8),true,(125479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 15, 46, 16, 35, 22, 9],⟨areaIndex (1,2,8),true,(182831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[6, 16, 14, 15, 35, 9],⟨areaIndex (1,5,8),true,(104167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 615, 55, 16, 42, 665, 78],⟨areaIndex (0,1,8),true,(43139/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 616, 56, 17, 40, 4, 650],⟨areaIndex (0,7,8),true,(134347/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 21],⟨areaIndex (0,2,3),true,(187657/250000)⟩⟩, .regular ⟨.polynomial 33,[22, 20],⟨areaIndex (2,3,5),true,(724323/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(724323/1000000)⟩, ⟨areaIndex (0,2,3),true,(187657/250000)⟩, ⟨areaIndex (0,7,8),true,(134347/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(43139/200000)⟩, ⟨areaIndex (1,5,8),true,(104167/500000)⟩, ⟨areaIndex (1,2,8),true,(182831/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(125479/500000)⟩, ⟨areaIndex (0,5,7),true,(102363/1000000)⟩, ⟨areaIndex (3,4,8),true,(1901/20000)⟩,
   ⟨areaIndex (2,8,9),false,(462073/1000000)⟩, ⟨areaIndex (2,5,8),false,(368283/1000000)⟩, ⟨areaIndex (4,5,7),false,(18529/40000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 34,[18, 653, 643],⟨areaIndex (0,1,9),true,(208773/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 58, 61],⟨areaIndex (0,2,4),true,(501121/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[59, 4, 21],⟨areaIndex (0,4,7),true,(344937/1000000)⟩⟩, .regular ⟨.polynomial 83,[18, 651, 642],⟨areaIndex (1,2,3),true,(281253/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[650, 8, 24],⟨areaIndex (1,4,5),true,(435991/1000000)⟩⟩, .regular ⟨.polynomial 39,[65, 63, 25],⟨areaIndex (2,4,5),true,(478257/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[19, 637, 60],⟨areaIndex (2,5,9),true,(203011/500000)⟩⟩, .regular ⟨.polynomial 41,[29, 59, 28],⟨areaIndex (3,5,7),true,(392537/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 59, 627],⟨areaIndex (3,5,9),true,(103273/250000)⟩⟩, .regular ⟨.polynomial 43,[29, 28, 30],⟨areaIndex (4,5,7),true,(343043/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 69, 629],⟨areaIndex (4,5,9),true,(374433/1000000)⟩⟩, .regular ⟨.polynomial 3,[12, 646, 9, 650, 36],⟨areaIndex (0,2,7),true,(111443/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(111443/500000)⟩, ⟨areaIndex (4,5,9),true,(374433/1000000)⟩, ⟨areaIndex (4,5,7),true,(343043/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(103273/250000)⟩, ⟨areaIndex (3,5,7),true,(392537/1000000)⟩, ⟨areaIndex (2,5,9),true,(203011/500000)⟩,
   ⟨areaIndex (2,4,5),true,(478257/1000000)⟩, ⟨areaIndex (1,4,5),true,(435991/1000000)⟩, ⟨areaIndex (1,2,3),true,(281253/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(344937/1000000)⟩, ⟨areaIndex (0,2,4),true,(501121/1000000)⟩, ⟨areaIndex (0,1,9),true,(208773/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 45,[8, 6, 40, 49, 580],⟨areaIndex (1,2,4),true,(258651/1000000)⟩⟩, .regular ⟨.polynomial 86,[9, 648, 0, 652, 38],⟨areaIndex (1,2,7),true,(19227/200000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 649, 653, 8, 39],⟨areaIndex (2,5,7),true,(214131/1000000)⟩⟩, .regular ⟨.polynomial 5,[79, 39, 676, 15, 629],⟨areaIndex (3,5,8),true,(124021/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[14, 645, 675, 53, 42],⟨areaIndex (0,3,4),true,(62081/500000)⟩⟩, .regular ⟨.polynomial 88,[4, 646, 12, 54, 43],⟨areaIndex (1,3,4),true,(55927/200000)⟩⟩,
   .regular ⟨.polynomial 68,[687, 18, 82, 46, 627],⟨areaIndex (0,2,5),true,(101797/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 648, 678, 19, 45],⟨areaIndex (0,3,5),true,(14939/125000)⟩⟩,
   .regular ⟨.polynomial 78,[1, 639, 674, 13, 30],⟨areaIndex (0,5,9),true,(32059/250000)⟩⟩, .regular ⟨.polynomial 80,[16, 42, 35, 41, 32],⟨areaIndex (1,5,8),true,(209317/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 683, 668, 23, 27, 5, 639],⟨areaIndex (2,4,8),true,(141379/1000000)⟩⟩, .regular ⟨.polynomial 8,[669, 67, 61, 6, 62, 684, 640],⟨areaIndex (4,8,9),true,(148823/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(148823/1000000)⟩, ⟨areaIndex (2,4,8),true,(141379/1000000)⟩, ⟨areaIndex (1,5,8),true,(209317/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(32059/250000)⟩, ⟨areaIndex (0,3,5),true,(14939/125000)⟩, ⟨areaIndex (0,2,5),true,(101797/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(55927/200000)⟩, ⟨areaIndex (0,3,4),true,(62081/500000)⟩, ⟨areaIndex (3,5,8),true,(124021/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(214131/1000000)⟩, ⟨areaIndex (1,2,7),true,(19227/200000)⟩, ⟨areaIndex (1,2,4),true,(258651/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 70,[9, 685, 45, 25, 47, 4, 40],⟨areaIndex (2,5,8),true,(206839/1000000)⟩⟩, .regular ⟨.polynomial 51,[62, 679, 654, 31, 19, 686, 593],⟨areaIndex (0,4,8),true,(11139/100000)⟩⟩,
   .regular ⟨.polynomial 71,[63, 4, 655, 31, 26, 672, 52],⟨areaIndex (1,3,8),true,(123761/500000)⟩⟩, .regular ⟨.polynomial 75,[24, 664, 680, 64, 69, 666, 641],⟨areaIndex (4,7,9),true,(28731/250000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 665, 681, 28, 7, 667, 642],⟨areaIndex (5,7,9),true,(49857/500000)⟩⟩, .regular ⟨.polynomial 81,[683, 64, 648, 27, 8, 6, 55],⟨areaIndex (0,8,9),true,(144049/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[22, 7, 51, 67, 14, 665, 56],⟨areaIndex (3,7,8),true,(41073/250000)⟩⟩, .regular ⟨.polynomial 55,[15, 66, 650, 68, 22, 8, 57],⟨areaIndex (3,8,9),true,(25041/125000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 22, 681, 667, 60, 81, 600],⟨areaIndex (1,4,7),true,(224277/1000000)⟩⟩, .regular ⟨.polynomial 72,[70, 4, 668, 24, 672, 22, 63],⟨areaIndex (3,4,7),true,(173851/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[21, 55, 29, 57, 62, 53, 60],⟨areaIndex (1,7,8),true,(16143/100000)⟩⟩, .regular ⟨.polynomial 58,[38, 696, 8],⟨areaIndex (0,1,3),true,(556217/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(556217/1000000)⟩, ⟨areaIndex (1,7,8),true,(16143/100000)⟩, ⟨areaIndex (3,4,7),true,(173851/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(224277/1000000)⟩, ⟨areaIndex (3,8,9),true,(25041/125000)⟩, ⟨areaIndex (3,7,8),true,(41073/250000)⟩,
   ⟨areaIndex (0,8,9),true,(144049/1000000)⟩, ⟨areaIndex (5,7,9),true,(49857/500000)⟩, ⟨areaIndex (4,7,9),true,(28731/250000)⟩,
   ⟨areaIndex (1,3,8),true,(123761/500000)⟩, ⟨areaIndex (0,4,8),true,(11139/100000)⟩, ⟨areaIndex (2,5,8),true,(206839/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 59,[39, 10, 682],⟨areaIndex (0,1,4),true,(84017/200000)⟩⟩, .regular ⟨.polynomial 60,[43, 11, 14],⟨areaIndex (0,2,4),true,(503727/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[699, 8, 6],⟨areaIndex (0,3,9),true,(437377/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 41, 58],⟨areaIndex (0,4,7),true,(346081/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 10, 16],⟨areaIndex (0,4,9),true,(202131/500000)⟩⟩, .regular ⟨.polynomial 85,[27, 689, 680],⟨areaIndex (1,2,3),true,(56427/200000)⟩⟩,
   .regular ⟨.polynomial 19,[688, 20, 62],⟨areaIndex (1,4,5),true,(218487/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 686, 15],⟨areaIndex (1,4,9),true,(432201/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 687, 662],⟨areaIndex (1,8,9),true,(34743/100000)⟩⟩, .regular ⟨.polynomial 22,[684, 680, 11],⟨areaIndex (2,3,4),true,(359851/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[685, 69, 15],⟨areaIndex (2,3,8),true,(366723/1000000)⟩⟩, .regular ⟨.polynomial 64,[24, 22, 67],⟨areaIndex (2,4,5),true,(3863/8000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(3863/8000)⟩, ⟨areaIndex (2,3,8),true,(366723/1000000)⟩, ⟨areaIndex (2,3,4),true,(359851/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(34743/100000)⟩, ⟨areaIndex (1,4,9),true,(432201/1000000)⟩, ⟨areaIndex (1,4,5),true,(218487/500000)⟩,
   ⟨areaIndex (1,2,3),true,(56427/200000)⟩, ⟨areaIndex (0,4,9),true,(202131/500000)⟩, ⟨areaIndex (0,4,7),true,(346081/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(437377/1000000)⟩, ⟨areaIndex (0,2,4),true,(503727/1000000)⟩, ⟨areaIndex (0,1,4),true,(84017/200000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 65,[683, 679, 20],⟨areaIndex (2,4,9),true,(75231/250000)⟩⟩, .regular ⟨.polynomial 23,[34, 680, 20],⟨areaIndex (2,5,9),true,(81369/200000)⟩⟩,
   .regular ⟨.polynomial 25,[70, 26, 669],⟨areaIndex (4,5,9),true,(2353/6250)⟩⟩, .regular ⟨.polynomial 82,[33],⟨areaIndex (0,1,4),false,(144073/200000)⟩⟩,
   .regular ⟨.polynomial 66,[4],⟨areaIndex (2,4,9),false,(4137/8000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,5,9),false,(3897/6250)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(118631/200000)⟩⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(56427/200000)⟩⟩,
   .regular ⟨.polynomial 30,[56],⟨areaIndex (3,4,5),false,(275677/1000000)⟩⟩, .regular ⟨.polynomial 31,[11],⟨areaIndex (2,4,5),false,(640149/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(4137/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[7, 705, 33, 62, 47, 45, 694],⟨areaIndex (2,7,8),true,(110253/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(110253/1000000)⟩, ⟨areaIndex (2,3,4),false,(4137/8000)⟩, ⟨areaIndex (2,4,5),false,(640149/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(275677/1000000)⟩, ⟨areaIndex (1,2,5),true,(56427/200000)⟩, ⟨areaIndex (4,5,9),false,(118631/200000)⟩,
   ⟨areaIndex (2,5,9),false,(3897/6250)⟩, ⟨areaIndex (2,4,9),false,(4137/8000)⟩, ⟨areaIndex (0,1,4),false,(144073/200000)⟩,
   ⟨areaIndex (4,5,9),true,(2353/6250)⟩, ⟨areaIndex (2,5,9),true,(81369/200000)⟩, ⟨areaIndex (2,4,9),true,(75231/250000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[674, 13, 721, 66, 40, 60],⟨areaIndex (3,5,8),true,(31211/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[674, 692, 714, 49, 715, 36, 680],⟨areaIndex (5,7,8),true,(108471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[78, 31, 64, 723, 721, 691, 52],⟨areaIndex (4,5,8),true,(135157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[671, 688, 706, 711, 709, 71, 39],⟨areaIndex (4,7,8),true,(100833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 30, 699, 703, 735, 28, 27],⟨areaIndex (0,1,7),true,(29391/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[6, 31, 700, 704, 66, 27],⟨areaIndex (0,2,7),true,(225583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,3, false⟩,[7, 32, 701, 705, 680, 49],⟨areaIndex (0,3,7),false,(109591/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 33, 702, 706, 25, 54],⟨areaIndex (1,2,7),true,(19451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[9, 34, 703, 707, 12, 717, 25],⟨areaIndex (1,5,7),true,(373289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[10, 35, 704, 708, 69, 21],⟨areaIndex (2,5,7),true,(217103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 36, 705, 709, 638, 699],⟨areaIndex (3,5,7),false,(112809/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 37, 706, 710, 13, 14],⟨areaIndex (4,5,7),false,(229739/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(229739/500000)⟩, ⟨areaIndex (3,5,7),false,(112809/200000)⟩, ⟨areaIndex (2,5,7),true,(217103/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(373289/1000000)⟩, ⟨areaIndex (1,2,7),true,(19451/200000)⟩, ⟨areaIndex (0,3,7),false,(109591/200000)⟩,
   ⟨areaIndex (0,2,7),true,(225583/1000000)⟩, ⟨areaIndex (0,1,7),true,(29391/125000)⟩, ⟨areaIndex (4,7,8),true,(100833/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(135157/1000000)⟩, ⟨areaIndex (5,7,8),true,(108471/1000000)⟩, ⟨areaIndex (3,5,8),true,(31211/250000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[14, 9, 47, 49, 14],⟨areaIndex (2,5,8),false,(363613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[15, 10, 48, 50, 20, 19],⟨areaIndex (2,8,9),false,(457497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, false⟩,[16, 11, 49, 51, 28, 703],⟨areaIndex (3,4,8),true,(24129/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[1, 693, 706, 15, 56, 729, 54],⟨areaIndex (0,5,7),true,(103279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 14, 45, 15, 77, 57, 10],⟨areaIndex (0,2,8),true,(253971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 15, 46, 16, 35, 21, 9],⟨areaIndex (1,2,8),true,(186659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[6, 16, 14, 15, 35, 9],⟨areaIndex (1,5,8),true,(106481/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 698, 55, 16, 42, 748, 78],⟨areaIndex (0,1,8),true,(109117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 699, 56, 17, 40, 4, 733],⟨areaIndex (0,7,8),true,(135259/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 21],⟨areaIndex (0,2,3),true,(376181/500000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 20],⟨areaIndex (2,3,5),true,(362787/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 736, 726],⟨areaIndex (0,1,9),true,(52641/125000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(52641/125000)⟩, ⟨areaIndex (2,3,5),true,(362787/500000)⟩, ⟨areaIndex (0,2,3),true,(376181/500000)⟩,
   ⟨areaIndex (0,7,8),true,(135259/1000000)⟩, ⟨areaIndex (0,1,8),true,(109117/500000)⟩, ⟨areaIndex (1,5,8),true,(106481/500000)⟩,
   ⟨areaIndex (1,2,8),true,(186659/1000000)⟩, ⟨areaIndex (0,2,8),true,(253971/1000000)⟩, ⟨areaIndex (0,5,7),true,(103279/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(24129/250000)⟩, ⟨areaIndex (2,8,9),false,(457497/1000000)⟩, ⟨areaIndex (2,5,8),false,(363613/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 35,[7, 58, 61],⟨areaIndex (0,2,4),true,(25337/50000)⟩⟩, .regular ⟨.polynomial 74,[59, 4, 21],⟨areaIndex (0,4,7),true,(173741/500000)⟩⟩,
   .regular ⟨.polynomial 83,[18, 734, 725],⟨areaIndex (1,2,3),true,(56651/200000)⟩⟩, .regular ⟨.polynomial 79,[733, 8, 24],⟨areaIndex (1,4,5),true,(441119/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[727, 28, 57],⟨areaIndex (2,3,8),true,(73509/200000)⟩⟩, .regular ⟨.polynomial 39,[66, 64, 26],⟨areaIndex (2,4,5),true,(3867/8000)⟩⟩,
   .regular ⟨.polynomial 76,[20, 721, 61],⟨areaIndex (2,5,9),true,(409817/1000000)⟩⟩, .regular ⟨.polynomial 41,[30, 60, 29],⟨areaIndex (3,5,7),true,(397607/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 60, 711],⟨areaIndex (3,5,9),true,(104543/250000)⟩⟩, .regular ⟨.polynomial 43,[30, 29, 31],⟨areaIndex (4,5,7),true,(344461/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[31, 70, 713],⟨areaIndex (4,5,9),true,(18849/50000)⟩⟩, .regular ⟨.polynomial 3,[13, 730, 10, 734, 36],⟨areaIndex (0,2,7),true,(226437/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(226437/1000000)⟩, ⟨areaIndex (4,5,9),true,(18849/50000)⟩, ⟨areaIndex (4,5,7),true,(344461/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(104543/250000)⟩, ⟨areaIndex (3,5,7),true,(397607/1000000)⟩, ⟨areaIndex (2,5,9),true,(409817/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(3867/8000)⟩, ⟨areaIndex (2,3,8),true,(73509/200000)⟩, ⟨areaIndex (1,4,5),true,(441119/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(56651/200000)⟩, ⟨areaIndex (0,4,7),true,(173741/500000)⟩, ⟨areaIndex (0,2,4),true,(25337/50000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 45,[9, 6, 40, 50, 664],⟨areaIndex (1,2,4),true,(131447/500000)⟩⟩, .regular ⟨.polynomial 86,[10, 732, 0, 736, 38],⟨areaIndex (1,2,7),true,(98219/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[15, 733, 737, 8, 39],⟨areaIndex (2,5,7),true,(217417/1000000)⟩⟩, .regular ⟨.polynomial 5,[79, 10, 760, 16, 713],⟨areaIndex (3,5,8),true,(25017/200000)⟩⟩,
   .regular ⟨.polynomial 87,[15, 729, 759, 54, 42],⟨areaIndex (0,3,4),true,(125897/1000000)⟩⟩, .regular ⟨.polynomial 68,[770, 18, 81, 45, 710],⟨areaIndex (0,2,5),true,(12797/125000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 731, 761, 19, 44],⟨areaIndex (0,3,5),true,(120283/1000000)⟩⟩, .regular ⟨.polynomial 78,[1, 722, 757, 12, 30],⟨areaIndex (0,5,9),true,(131001/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[16, 42, 35, 41, 32],⟨areaIndex (1,5,8),true,(213941/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 766, 751, 23, 27, 4, 722],⟨areaIndex (2,4,8),true,(71511/500000)⟩⟩,
   .regular ⟨.polynomial 8,[752, 67, 61, 5, 62, 767, 723],⟨areaIndex (4,8,9),true,(7557/50000)⟩⟩, .regular ⟨.polynomial 70,[8, 768, 45, 25, 47, 4, 40],⟨areaIndex (2,5,8),true,(52509/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(52509/250000)⟩, ⟨areaIndex (4,8,9),true,(7557/50000)⟩, ⟨areaIndex (2,4,8),true,(71511/500000)⟩,
   ⟨areaIndex (1,5,8),true,(213941/1000000)⟩, ⟨areaIndex (0,5,9),true,(131001/1000000)⟩, ⟨areaIndex (0,3,5),true,(120283/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(12797/125000)⟩, ⟨areaIndex (0,3,4),true,(125897/1000000)⟩, ⟨areaIndex (3,5,8),true,(25017/200000)⟩,
   ⟨areaIndex (2,5,7),true,(217417/1000000)⟩, ⟨areaIndex (1,2,7),true,(98219/1000000)⟩, ⟨areaIndex (1,2,4),true,(131447/500000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 51,[62, 762, 737, 31, 18, 769, 676],⟨areaIndex (0,4,8),true,(56251/500000)⟩⟩, .regular ⟨.polynomial 71,[63, 4, 738, 31, 26, 755, 51],⟨areaIndex (1,3,8),true,(31599/125000)⟩⟩,
   .regular ⟨.polynomial 75,[24, 747, 763, 64, 69, 749, 724],⟨areaIndex (4,7,9),true,(58037/500000)⟩⟩, .regular ⟨.polynomial 52,[35, 748, 764, 28, 7, 750, 725],⟨areaIndex (5,7,9),true,(100229/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[766, 63, 731, 27, 8, 6, 54],⟨areaIndex (0,8,9),true,(36651/250000)⟩⟩, .regular ⟨.polynomial 54,[21, 7, 51, 67, 13, 748, 55],⟨areaIndex (3,7,8),true,(8399/50000)⟩⟩,
   .regular ⟨.polynomial 55,[14, 65, 733, 68, 21, 8, 56],⟨areaIndex (3,8,9),true,(204507/1000000)⟩⟩, .regular ⟨.polynomial 72,[69, 3, 750, 22, 754, 20, 61],⟨areaIndex (3,4,7),true,(44111/250000)⟩⟩,
   .regular ⟨.polynomial 89,[19, 54, 28, 56, 60, 52, 58],⟨areaIndex (1,7,8),true,(1031/6250)⟩⟩, .regular ⟨.polynomial 58,[37, 778, 7],⟨areaIndex (0,1,3),true,(282013/500000)⟩⟩,
   .regular ⟨.polynomial 59,[38, 9, 764],⟨areaIndex (0,1,4),true,(52967/125000)⟩⟩, .regular ⟨.polynomial 60,[42, 10, 13],⟨areaIndex (0,2,4),true,(101899/200000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(101899/200000)⟩, ⟨areaIndex (0,1,4),true,(52967/125000)⟩, ⟨areaIndex (0,1,3),true,(282013/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1031/6250)⟩, ⟨areaIndex (3,4,7),true,(44111/250000)⟩, ⟨areaIndex (3,8,9),true,(204507/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(8399/50000)⟩, ⟨areaIndex (0,8,9),true,(36651/250000)⟩, ⟨areaIndex (5,7,9),true,(100229/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(58037/500000)⟩, ⟨areaIndex (1,3,8),true,(31599/125000)⟩, ⟨areaIndex (0,4,8),true,(56251/500000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 61,[781, 39, 6],⟨areaIndex (0,3,7),true,(396239/1000000)⟩⟩, .regular ⟨.polynomial 62,[782, 8, 6],⟨areaIndex (0,3,9),true,(444111/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[24, 770, 761],⟨areaIndex (1,2,3),true,(284219/1000000)⟩⟩, .regular ⟨.polynomial 19,[769, 18, 60],⟨areaIndex (1,4,5),true,(221049/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 767, 742],⟨areaIndex (1,8,9),true,(4387/12500)⟩⟩, .regular ⟨.polynomial 22,[764, 760, 9],⟨areaIndex (2,3,4),true,(90611/250000)⟩⟩,
   .regular ⟨.polynomial 90,[765, 66, 12],⟨areaIndex (2,3,8),true,(371233/1000000)⟩⟩, .regular ⟨.polynomial 64,[21, 19, 64],⟨areaIndex (2,4,5),true,(97643/200000)⟩⟩,
   .regular ⟨.polynomial 65,[763, 759, 17],⟨areaIndex (2,4,9),true,(151037/500000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(284219/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[47],⟨areaIndex (3,4,5),false,(137213/500000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (2,4,5),false,(159389/250000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(159389/250000)⟩, ⟨areaIndex (3,4,5),false,(137213/500000)⟩, ⟨areaIndex (1,2,5),true,(284219/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(151037/500000)⟩, ⟨areaIndex (2,4,5),true,(97643/200000)⟩, ⟨areaIndex (2,3,8),true,(371233/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(90611/250000)⟩, ⟨areaIndex (1,8,9),true,(4387/12500)⟩, ⟨areaIndex (1,4,5),true,(221049/500000)⟩,
   ⟨areaIndex (1,2,3),true,(284219/1000000)⟩, ⟨areaIndex (0,3,9),true,(444111/1000000)⟩, ⟨areaIndex (0,3,7),true,(396239/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(102357/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[747, 6, 794, 56, 30, 50],⟨areaIndex (3,5,8),true,(62951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[747, 765, 787, 38, 788, 26, 753],⟨areaIndex (5,7,8),true,(54453/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[68, 21, 54, 796, 794, 764, 41],⟨areaIndex (4,5,8),true,(67839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[744, 761, 779, 784, 782, 61, 29],⟨areaIndex (4,7,8),true,(20269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[4, 21, 772, 776, 55, 17],⟨areaIndex (0,2,7),true,(2293/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 22, 773, 777, 8, 787, 14],⟨areaIndex (1,5,7),true,(188249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 23, 774, 778, 707, 768],⟨areaIndex (3,5,7),false,(280233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 24, 775, 779, 8, 9],⟨areaIndex (4,5,7),false,(91143/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 6, 27, 7, 59, 39, 3],⟨areaIndex (0,2,8),true,(64297/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[1, 7, 5, 6, 18, 3],⟨areaIndex (1,5,8),true,(13609/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[2, 8, 6, 7, 772, 3],⟨areaIndex (3,5,8),false,(139831/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(139831/500000)⟩, ⟨areaIndex (1,5,8),true,(13609/62500)⟩, ⟨areaIndex (0,2,8),true,(64297/250000)⟩,
   ⟨areaIndex (4,5,7),false,(91143/200000)⟩, ⟨areaIndex (3,5,7),false,(280233/500000)⟩, ⟨areaIndex (1,5,7),true,(188249/500000)⟩,
   ⟨areaIndex (0,2,7),true,(2293/10000)⟩, ⟨areaIndex (4,7,8),true,(20269/200000)⟩, ⟨areaIndex (4,5,8),true,(67839/500000)⟩,
   ⟨areaIndex (5,7,8),true,(54453/500000)⟩, ⟨areaIndex (3,5,8),true,(62951/500000)⟩, ⟨areaIndex (2,3,4),false,(102357/200000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(282013/500000)⟩, ⟨areaIndex (0,1,4),true,(52967/125000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,9),true,(52641/125000)⟩, ⟨areaIndex (0,2,3),true,(376181/500000)⟩, ⟨areaIndex (0,2,8),true,(64297/250000)⟩,
   ⟨areaIndex (0,3,7),true,(396239/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(444111/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(284219/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(221049/500000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(13609/62500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(4387/12500)⟩, ⟨areaIndex (2,3,4),true,(90611/250000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(371233/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(151037/500000)⟩, ⟨areaIndex (2,5,8),true,(52509/250000)⟩, ⟨areaIndex (3,5,7),false,(280233/500000)⟩,
   ⟨areaIndex (3,5,8),false,(139831/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state61.contains) = true := by decide +kernel
  intro e he
  exact hb62 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmmStage0
