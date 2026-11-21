module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((232309/500000),(410321/500000)), ((173707/1000000),(518159/1000000)), ((591137/1000000),(880057/1000000)), ((611707/1000000),(907/1000)), ((591137/1000000),(880057/1000000)), ((80497/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19491/62500),(71077/100000)), ((141489/1000000),(65941/125000)), ((288697/1000000),(720949/1000000)), ((202407/500000),(394951/500000)), ((752901/1000000),(1)), ((65831/500000),(581357/1000000))]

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
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(403444760949/500000000000)⟩, ⟨areaIndex (2,4,5),false,(880057/1000000)⟩, ⟨areaIndex (2,3,5),false,(945024259/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(318775339953/500000000000)⟩, ⟨areaIndex (1,3,5),false,(983845249/1000000000)⟩, ⟨areaIndex (1,3,4),false,(57094814699/100000000000)⟩,
   ⟨areaIndex (1,2,8),false,(5579472777/10000000000)⟩, ⟨areaIndex (1,2,4),false,(14127/20000)⟩, ⟨areaIndex (1,2,3),false,(12813189/20000000)⟩,
   ⟨areaIndex (0,3,4),false,(448432249807/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(135838356591/200000000000)⟩, ⟨areaIndex (0,2,4),false,(880057/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(448320981203/500000000000)⟩, ⟨areaIndex (0,1,4),false,(203786924629/250000000000)⟩, ⟨areaIndex (0,1,3),false,(432694587461/500000000000)⟩,
   ⟨areaIndex (0,1,2),false,(5796604767/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119943/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(5531523771/12500000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(51679018797/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(18382624587/50000000000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (403444760949/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945024259/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (318775339953/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (983845249/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (57094814699/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (5579472777/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (14127/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (12813189/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (448432249807/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (135838356591/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (448320981203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (203786924629/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (432694587461/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (5796604767/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (5531523771/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (51679018797/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (18382624587/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 3 1 2 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 3 1 4 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 0 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 0 2 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 7 0 2 3 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 1 3 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 0 3 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 1 3 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 8 1 3 4 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 8 0 2 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 4 5 0 2 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,2,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (4,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,3,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (0,4,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,8) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,5,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (4,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 3 1 2 5 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 3 2 4 7 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 1 7 2 3 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 7 0 1 3 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 4 8 2 3 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 7 8 0 2 3 4

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 9 0 1 3 5

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,1,3,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,1,7,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,4,5,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,1,4) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,2,8) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 4 2 3 7 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 2 8 0 5 7 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,1,2,8)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (1,3,4,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (3,5,7,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 30],⟨areaIndex (0,7,8),false,(13277/50000)⟩⟩, .regular ⟨.polynomial 1,[15, 50, 36],⟨areaIndex (0,1,8),false,(49339/100000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 54, 51],⟨areaIndex (2,3,8),false,(262321/500000)⟩⟩, .regular ⟨.polynomial 3,[62, 36, 61, 39, 8],⟨areaIndex (0,1,7),true,(172929/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 30, 60, 42, 14],⟨areaIndex (1,2,3),true,(107761/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 30, 59, 45, 16],⟨areaIndex (1,2,5),true,(102821/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 32, 57, 34, 18],⟨areaIndex (2,4,9),true,(109303/1000000)⟩⟩, .regular ⟨.polynomial 7,[63, 42, 56, 2, 21],⟨areaIndex (2,3,8),true,(9413/40000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 34, 56, 3, 20],⟨areaIndex (1,3,9),true,(13189/125000)⟩⟩, .regular ⟨.polynomial 9,[5, 31, 62, 39, 8],⟨areaIndex (1,2,7),true,(5821/62500)⟩⟩,
   .regular ⟨.polynomial 10,[63, 28, 56, 32, 9],⟨areaIndex (2,4,7),true,(26057/200000)⟩⟩, .regular ⟨.polynomial 11,[60, 40, 52, 46, 9],⟨areaIndex (3,8,9),true,(52589/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(52589/500000)⟩, ⟨areaIndex (2,4,7),true,(26057/200000)⟩, ⟨areaIndex (1,2,7),true,(5821/62500)⟩,
   ⟨areaIndex (1,3,9),true,(13189/125000)⟩, ⟨areaIndex (2,3,8),true,(9413/40000)⟩, ⟨areaIndex (2,4,9),true,(109303/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(102821/1000000)⟩, ⟨areaIndex (1,2,3),true,(107761/1000000)⟩, ⟨areaIndex (0,1,7),true,(172929/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(262321/500000)⟩, ⟨areaIndex (0,1,8),false,(49339/100000)⟩, ⟨areaIndex (0,7,8),false,(13277/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 61, 44, 68, 51, 62, 26],⟨areaIndex (2,4,8),true,(68943/500000)⟩⟩, .regular ⟨.polynomial 13,[45, 61, 42, 63, 44, 62, 27],⟨areaIndex (4,8,9),true,(11661/125000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 5, 31, 73, 57, 49, 18],⟨areaIndex (0,8,9),true,(25487/250000)⟩⟩, .regular ⟨.polynomial 15,[68, 47, 37, 73, 67, 48, 22],⟨areaIndex (0,7,8),true,(12173/125000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 48, 38, 50, 39, 49, 23],⟨areaIndex (5,7,8),true,(53621/500000)⟩⟩, .regular ⟨.polynomial 17,[73, 47, 66, 7, 69, 53, 14],⟨areaIndex (0,1,7),true,(188987/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 11, 60, 43, 61, 7, 29],⟨areaIndex (5,7,9),true,(3083/31250)⟩⟩, .regular ⟨.polynomial 19,[78, 42, 54, 73, 68, 13, 21],⟨areaIndex (0,1,8),true,(48493/200000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 43, 40, 74, 69, 45, 22],⟨areaIndex (0,4,8),true,(107963/1000000)⟩⟩, .regular ⟨.polynomial 21,[80, 43, 56, 74, 70, 11, 19],⟨areaIndex (2,3,7),true,(200957/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 44, 55, 14, 58, 9, 28],⟨areaIndex (3,4,7),true,(13589/125000)⟩⟩, .regular ⟨.polynomial 23,[48, 72, 70, 15, 77, 43, 34],⟨areaIndex (3,5,8),true,(54017/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(54017/500000)⟩, ⟨areaIndex (3,4,7),true,(13589/125000)⟩, ⟨areaIndex (2,3,7),true,(200957/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(107963/1000000)⟩, ⟨areaIndex (0,1,8),true,(48493/200000)⟩, ⟨areaIndex (5,7,9),true,(3083/31250)⟩,
   ⟨areaIndex (0,1,7),true,(188987/1000000)⟩, ⟨areaIndex (5,7,8),true,(53621/500000)⟩, ⟨areaIndex (0,7,8),true,(12173/125000)⟩,
   ⟨areaIndex (0,8,9),true,(25487/250000)⟩, ⟨areaIndex (4,8,9),true,(11661/125000)⟩, ⟨areaIndex (2,4,8),true,(68943/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[16, 71, 73, 49, 76, 45, 36],⟨areaIndex (4,5,8),true,(125327/1000000)⟩⟩, .regular ⟨.polynomial 25,[53, 8, 46, 47, 52, 43, 26],⟨areaIndex (3,7,8),true,(48891/500000)⟩⟩,
   .regular ⟨.polynomial 26,[79, 10, 48],⟨areaIndex (0,2,8),true,(35423/125000)⟩⟩, .regular ⟨.polynomial 27,[76, 11, 1],⟨areaIndex (0,3,7),true,(144083/500000)⟩⟩,
   .regular ⟨.polynomial 28,[77, 13, 16],⟨areaIndex (0,3,9),true,(150063/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 13, 47],⟨areaIndex (0,4,7),true,(298347/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 63, 19],⟨areaIndex (1,2,4),true,(316421/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 61, 53],⟨areaIndex (1,2,8),true,(8723/31250)⟩⟩,
   .regular ⟨.polynomial 32,[68, 65, 9],⟨areaIndex (1,3,4),true,(36839/125000)⟩⟩, .regular ⟨.polynomial 33,[69, 63, 7],⟨areaIndex (1,3,8),true,(141891/500000)⟩⟩,
   .regular ⟨.polynomial 34,[58, 56, 17],⟨areaIndex (2,5,8),true,(146621/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 23, 52],⟨areaIndex (3,5,9),true,(76553/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(76553/250000)⟩, ⟨areaIndex (2,5,8),true,(146621/500000)⟩, ⟨areaIndex (1,3,8),true,(141891/500000)⟩,
   ⟨areaIndex (1,3,4),true,(36839/125000)⟩, ⟨areaIndex (1,2,8),true,(8723/31250)⟩, ⟨areaIndex (1,2,4),true,(316421/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(298347/1000000)⟩, ⟨areaIndex (0,3,9),true,(150063/500000)⟩, ⟨areaIndex (0,3,7),true,(144083/500000)⟩,
   ⟨areaIndex (0,2,8),true,(35423/125000)⟩, ⟨areaIndex (3,7,8),true,(48891/500000)⟩, ⟨areaIndex (4,5,8),true,(125327/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[11, 54, 19],⟨areaIndex (4,5,7),true,(325569/1000000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 42] ⟨areaIndex (1,2,3),true,(69911/500000)⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(69911/500000)⟩⟩, .regular ⟨.polynomial 39,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 39,[67],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 40,[66],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[56, 78, 14, 24, 93, 80, 68],⟨areaIndex (2,7,9),true,(28247/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[57, 9, 92, 23, 57],⟨areaIndex (0,1,8),false,(15269/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[58, 10, 93, 24, 104, 56],⟨areaIndex (0,2,8),false,(496259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,4, false⟩,[59, 11, 94, 25, 58, 54],⟨areaIndex (0,4,8),false,(89019/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[60, 12, 95, 26, 61, 54],⟨areaIndex (1,2,8),false,(8622/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[61, 13, 96, 27, 103, 9],⟨areaIndex (2,3,8),true,(48521/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(48521/200000)⟩, ⟨areaIndex (1,2,8),false,(8622/15625)⟩, ⟨areaIndex (0,4,8),false,(89019/200000)⟩,
   ⟨areaIndex (0,2,8),false,(496259/1000000)⟩, ⟨areaIndex (0,1,8),false,(15269/31250)⟩, ⟨areaIndex (2,7,9),true,(28247/250000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(69911/500000)⟩, ⟨areaIndex (1,2,3),true,(69911/500000)⟩, ⟨areaIndex (4,5,7),true,(325569/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[62, 14, 97, 28, 102, 9, 8],⟨areaIndex (2,5,8),false,(233289/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[61, 1, 98, 22, 96, 74, 70],⟨areaIndex (4,5,8),true,(31067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[61, 37, 29, 23, 21, 76, 69],⟨areaIndex (3,8,9),true,(31363/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,4, false⟩,[6, 73, 35, 104, 62, 5],⟨areaIndex (0,4,7),false,(31681/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[7, 74, 36, 105, 107, 39],⟨areaIndex (2,4,7),true,(155897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[8, 75, 37, 106, 24, 79, 2],⟨areaIndex (3,7,9),true,(137897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[64, 11, 96, 107, 98, 19, 71],⟨areaIndex (5,7,8),true,(60209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 73, 39, 34, 26, 74, 1],⟨areaIndex (3,8,9),true,(131051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[9, 78, 86, 46, 23, 84, 76],⟨areaIndex (3,4,7),true,(8221/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[62, 0, 90, 93, 71, 107],⟨areaIndex (0,3,7),false,(566633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 34, 23, 10, 118, 117, 115],⟨areaIndex (0,1,8),true,(287309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[60, 22, 83, 6, 17, 18],⟨areaIndex (3,4,7),false,(4276/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(4276/15625)⟩, ⟨areaIndex (0,1,8),true,(287309/1000000)⟩, ⟨areaIndex (0,3,7),false,(566633/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(8221/62500)⟩, ⟨areaIndex (3,8,9),true,(131051/1000000)⟩, ⟨areaIndex (5,7,8),true,(60209/500000)⟩,
   ⟨areaIndex (3,7,9),true,(137897/1000000)⟩, ⟨areaIndex (2,4,7),true,(155897/1000000)⟩, ⟨areaIndex (0,4,7),false,(31681/50000)⟩,
   ⟨areaIndex (3,8,9),true,(31363/250000)⟩, ⟨areaIndex (4,5,8),true,(31067/200000)⟩, ⟨areaIndex (2,5,8),false,(233289/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[61, 10, 25, 47, 71, 107],⟨areaIndex (0,4,8),false,(217179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[62, 11, 26, 48, 62],⟨areaIndex (4,5,8),false,(448929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[13, 7, 84, 86, 73, 109, 1],⟨areaIndex (0,4,7),false,(298633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 8, 85, 87, 88, 50],⟨areaIndex (2,4,7),true,(82907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[15, 9, 86, 88, 90, 28, 8],⟨areaIndex (3,7,9),true,(71541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[16, 10, 87, 89, 66, 3],⟨areaIndex (4,5,7),false,(618707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[0, 11, 84, 16, 91, 2],⟨areaIndex (2,4,8),true,(145947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[1, 12, 85, 17, 86, 31, 2],⟨areaIndex (3,8,9),true,(68811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[2, 13, 86, 18, 2],⟨areaIndex (4,5,8),false,(405289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[69, 86, 55, 19, 39, 114, 111],⟨areaIndex (0,7,8),true,(116667/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 100],⟨areaIndex (0,1,3),true,(716517/1000000)⟩⟩, .regular ⟨.polynomial 41,[93, 45],⟨areaIndex (0,2,3),true,(21801/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(21801/31250)⟩, ⟨areaIndex (0,1,3),true,(716517/1000000)⟩, ⟨areaIndex (0,7,8),true,(116667/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(405289/1000000)⟩, ⟨areaIndex (3,8,9),true,(68811/500000)⟩, ⟨areaIndex (2,4,8),true,(145947/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(618707/1000000)⟩, ⟨areaIndex (3,7,9),true,(71541/500000)⟩, ⟨areaIndex (2,4,7),true,(82907/500000)⟩,
   ⟨areaIndex (0,4,7),false,(298633/500000)⟩, ⟨areaIndex (4,5,8),false,(448929/1000000)⟩, ⟨areaIndex (0,4,8),false,(217179/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[102, 17],⟨areaIndex (1,3,5),true,(180067/250000)⟩⟩, .regular ⟨.polynomial 43,[95, 47],⟨areaIndex (2,3,5),true,(21801/31250)⟩⟩,
   .regular ⟨.polynomial 44,[123, 4, 48],⟨areaIndex (0,3,7),true,(307449/1000000)⟩⟩, .regular ⟨.polynomial 45,[54, 5, 93],⟨areaIndex (0,4,7),true,(31763/100000)⟩⟩,
   .regular ⟨.polynomial 46,[112, 109, 19],⟨areaIndex (1,3,4),true,(9923/31250)⟩⟩, .regular ⟨.polynomial 47,[101, 99, 22],⟨areaIndex (2,5,8),true,(153209/500000)⟩⟩,
   .regular ⟨.polynomial 48,[102, 35, 59],⟨areaIndex (2,5,9),true,(76161/250000)⟩⟩, .regular ⟨.polynomial 49,[55, 53, 24],⟨areaIndex (3,5,7),true,(163117/500000)⟩⟩,
   .regular ⟨.polynomial 50,[56, 12, 97],⟨areaIndex (3,5,9),true,(10583/31250)⟩⟩, .regular ⟨.polynomial 51,[31, 99, 26],⟨areaIndex (4,5,7),true,(368753/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 129, 139, 132, 95],⟨areaIndex (0,3,5),true,(93539/1000000)⟩⟩, .regular ⟨.polynomial 53,[108, 105, 16, 107, 34],⟨areaIndex (2,4,7),true,(167421/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(167421/1000000)⟩, ⟨areaIndex (0,3,5),true,(93539/1000000)⟩, ⟨areaIndex (4,5,7),true,(368753/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(10583/31250)⟩, ⟨areaIndex (3,5,7),true,(163117/500000)⟩, ⟨areaIndex (2,5,9),true,(76161/250000)⟩,
   ⟨areaIndex (2,5,8),true,(153209/500000)⟩, ⟨areaIndex (1,3,4),true,(9923/31250)⟩, ⟨areaIndex (0,4,7),true,(31763/100000)⟩,
   ⟨areaIndex (0,3,7),true,(307449/1000000)⟩, ⟨areaIndex (2,3,5),true,(21801/31250)⟩, ⟨areaIndex (1,3,5),true,(180067/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[12, 50, 133, 46, 98],⟨areaIndex (2,3,8),true,(60949/250000)⟩⟩, .regular ⟨.polynomial 54,[47, 104, 8, 111, 43],⟨areaIndex (1,3,9),true,(139/1000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 119, 10, 122, 26],⟨areaIndex (0,1,7),true,(106211/500000)⟩⟩, .regular ⟨.polynomial 56,[123, 3, 120, 65, 27],⟨areaIndex (1,2,7),true,(62593/500000)⟩⟩,
   .regular ⟨.polynomial 57,[124, 6, 121, 8, 28],⟨areaIndex (1,5,7),true,(236179/1000000)⟩⟩, .regular ⟨.polynomial 58,[50, 138, 11, 18, 57, 6, 101],⟨areaIndex (1,5,8),true,(72121/250000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 139, 108, 18, 112, 140, 32],⟨areaIndex (2,4,8),true,(79471/500000)⟩⟩, .regular ⟨.polynomial 14,[135, 5, 108, 20, 134, 57, 95],⟨areaIndex (0,8,9),true,(53847/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 4, 13, 128, 118, 3, 52],⟨areaIndex (1,7,9),true,(20439/200000)⟩⟩, .regular ⟨.polynomial 20,[143, 15, 113, 147, 142, 118, 53],⟨areaIndex (0,4,8),true,(115613/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 118, 11, 6, 151, 72, 98],⟨areaIndex (0,2,7),true,(24657/250000)⟩⟩, .regular ⟨.polynomial 21,[24, 117, 61, 0, 144, 7, 51],⟨areaIndex (2,3,7),true,(217489/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(217489/1000000)⟩, ⟨areaIndex (0,2,7),true,(24657/250000)⟩, ⟨areaIndex (0,4,8),true,(115613/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(20439/200000)⟩, ⟨areaIndex (0,8,9),true,(53847/500000)⟩, ⟨areaIndex (2,4,8),true,(79471/500000)⟩,
   ⟨areaIndex (1,5,8),true,(72121/250000)⟩, ⟨areaIndex (1,5,7),true,(236179/1000000)⟩, ⟨areaIndex (1,2,7),true,(62593/500000)⟩,
   ⟨areaIndex (0,1,7),true,(106211/500000)⟩, ⟨areaIndex (1,3,9),true,(139/1000)⟩, ⟨areaIndex (2,3,8),true,(60949/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[121, 145, 143, 11, 150, 116, 107],⟨areaIndex (3,5,8),true,(108929/1000000)⟩⟩, .regular ⟨.polynomial 62,[16, 6, 18, 117, 123, 47, 57],⟨areaIndex (4,8,9),true,(10651/100000)⟩⟩,
   .regular ⟨.polynomial 63,[26, 116, 126, 28, 148, 120, 109],⟨areaIndex (3,7,8),true,(20109/200000)⟩⟩, .regular ⟨.polynomial 64,[26, 141, 16, 6, 156, 34, 113],⟨areaIndex (5,7,9),true,(103827/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[114, 13, 136],⟨areaIndex (0,3,7),false,(17499/31250)⟩⟩, .regular ⟨.polynomial 66,[14, 143, 8],⟨areaIndex (0,1,9),true,(407617/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 32, 124],⟨areaIndex (0,2,8),true,(61659/200000)⟩⟩, .regular ⟨.polynomial 67,[8, 145, 60],⟨areaIndex (0,2,9),true,(38077/125000)⟩⟩,
   .regular ⟨.polynomial 27,[153, 34, 5],⟨areaIndex (0,3,7),true,(77553/250000)⟩⟩, .regular ⟨.polynomial 28,[154, 13, 37],⟨areaIndex (0,3,9),true,(84579/250000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 36, 124],⟨areaIndex (0,4,7),true,(2033/6250)⟩⟩, .regular ⟨.polynomial 30,[19, 140, 23],⟨areaIndex (1,2,4),true,(385607/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(385607/1000000)⟩, ⟨areaIndex (0,4,7),true,(2033/6250)⟩, ⟨areaIndex (0,3,9),true,(84579/250000)⟩,
   ⟨areaIndex (0,3,7),true,(77553/250000)⟩, ⟨areaIndex (0,2,9),true,(38077/125000)⟩, ⟨areaIndex (0,2,8),true,(61659/200000)⟩,
   ⟨areaIndex (0,1,9),true,(407617/1000000)⟩, ⟨areaIndex (0,3,7),false,(17499/31250)⟩, ⟨areaIndex (5,7,9),true,(103827/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(20109/200000)⟩, ⟨areaIndex (4,8,9),true,(10651/100000)⟩, ⟨areaIndex (3,5,8),true,(108929/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[20, 138, 130],⟨areaIndex (1,2,8),true,(155593/500000)⟩⟩, .regular ⟨.polynomial 33,[145, 139, 10],⟨areaIndex (1,3,8),true,(57309/200000)⟩⟩,
   .regular ⟨.polynomial 68,[142, 20, 60],⟨areaIndex (1,4,5),true,(536819/1000000)⟩⟩, .regular ⟨.polynomial 35,[14, 43, 128],⟨areaIndex (3,5,9),true,(339551/1000000)⟩⟩,
   .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 117] ⟨areaIndex (1,2,3),true,(34079/200000)⟩, .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(34079/200000)⟩⟩,
   .regular ⟨.polynomial 39,[40],⟨areaIndex (3,4,5),false,(9449/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[129, 151, 10, 28, 11, 153, 141],⟨areaIndex (2,7,9),true,(115741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[130, 6, 165, 57, 130],⟨areaIndex (0,1,8),false,(97169/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[131, 7, 166, 58, 177, 129],⟨areaIndex (0,2,8),false,(123349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[132, 8, 167, 59, 133, 126],⟨areaIndex (1,2,8),false,(551613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[133, 9, 168, 60, 47, 6],⟨areaIndex (2,3,8),true,(249309/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(249309/1000000)⟩, ⟨areaIndex (1,2,8),false,(551613/1000000)⟩, ⟨areaIndex (0,2,8),false,(123349/250000)⟩,
   ⟨areaIndex (0,1,8),false,(97169/200000)⟩, ⟨areaIndex (2,7,9),true,(115741/1000000)⟩, ⟨areaIndex (3,4,5),false,(9449/31250)⟩,
   ⟨areaIndex (1,2,5),true,(34079/200000)⟩, ⟨areaIndex (1,2,3),true,(34079/200000)⟩, ⟨areaIndex (3,5,9),true,(339551/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(536819/1000000)⟩, ⟨areaIndex (1,3,8),true,(57309/200000)⟩, ⟨areaIndex (1,2,8),true,(155593/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[134, 10, 169, 61, 174, 6, 80],⟨areaIndex (2,5,8),false,(4601/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[135, 11, 170, 62, 17, 159, 147],⟨areaIndex (2,8,9),true,(163069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[134, 2, 171, 19, 136, 9],⟨areaIndex (1,3,8),false,(460409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[5, 145, 53, 28, 17, 149, 55],⟨areaIndex (3,7,9),true,(148159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[134, 8, 166, 29, 168, 46, 141],⟨areaIndex (5,7,8),true,(61111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[62, 143, 55, 31, 19, 144, 1],⟨areaIndex (3,8,9),true,(227/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[7, 148, 156, 38, 49, 154, 146],⟨areaIndex (3,4,7),true,(67699/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 28, 157, 163, 184, 44, 171],⟨areaIndex (0,5,7),true,(23277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[88, 31, 50, 8, 188, 57, 185],⟨areaIndex (0,1,8),true,(303647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[130, 47, 153, 45, 87, 14],⟨areaIndex (3,4,7),false,(272973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[131, 80, 52, 39, 88, 15],⟨areaIndex (3,4,8),false,(99401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 6, 153, 155, 156, 40],⟨areaIndex (2,4,7),true,(34481/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(34481/200000)⟩, ⟨areaIndex (3,4,8),false,(99401/500000)⟩, ⟨areaIndex (3,4,7),false,(272973/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(303647/1000000)⟩, ⟨areaIndex (0,5,7),true,(23277/250000)⟩, ⟨areaIndex (3,4,7),true,(67699/500000)⟩,
   ⟨areaIndex (3,8,9),true,(227/1600)⟩, ⟨areaIndex (5,7,8),true,(61111/500000)⟩, ⟨areaIndex (3,7,9),true,(148159/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(460409/1000000)⟩, ⟨areaIndex (2,8,9),true,(163069/1000000)⟩, ⟨areaIndex (2,5,8),false,(4601/10000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 7, 154, 156, 158, 20, 6],⟨areaIndex (3,7,9),true,(76357/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[12, 8, 155, 157, 134, 64],⟨areaIndex (4,5,7),false,(606207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 9, 152, 84, 153, 22, 1],⟨areaIndex (3,8,9),true,(1169/8000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[135, 152, 37, 85, 28, 7, 177],⟨areaIndex (0,7,8),true,(59893/500000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 166],⟨areaIndex (0,1,3),true,(179909/250000)⟩⟩, .regular ⟨.polynomial 41,[159, 38],⟨areaIndex (0,2,3),true,(140079/200000)⟩⟩,
   .regular ⟨.polynomial 43,[160, 39],⟨areaIndex (2,3,5),true,(140079/200000)⟩⟩, .regular ⟨.polynomial 69,[10, 45, 171],⟨areaIndex (0,1,4),true,(25613/50000)⟩⟩,
   .regular ⟨.polynomial 70,[45, 4, 162],⟨areaIndex (0,2,8),true,(155707/500000)⟩⟩, .regular ⟨.polynomial 44,[190, 5, 42],⟨areaIndex (0,3,7),true,(313331/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 6, 160],⟨areaIndex (0,4,7),true,(328399/1000000)⟩⟩, .regular ⟨.polynomial 46,[179, 176, 16],⟨areaIndex (1,3,4),true,(160699/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(160699/500000)⟩, ⟨areaIndex (0,4,7),true,(328399/1000000)⟩, ⟨areaIndex (0,3,7),true,(313331/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(155707/500000)⟩, ⟨areaIndex (0,1,4),true,(25613/50000)⟩, ⟨areaIndex (2,3,5),true,(140079/200000)⟩,
   ⟨areaIndex (0,2,3),true,(140079/200000)⟩, ⟨areaIndex (0,1,3),true,(179909/250000)⟩, ⟨areaIndex (0,7,8),true,(59893/500000)⟩,
   ⟨areaIndex (3,8,9),true,(1169/8000)⟩, ⟨areaIndex (4,5,7),false,(606207/1000000)⟩, ⟨areaIndex (3,7,9),true,(76357/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[168, 166, 19],⟨areaIndex (2,5,8),true,(154111/500000)⟩⟩, .regular ⟨.polynomial 48,[169, 29, 45],⟨areaIndex (2,5,9),true,(39071/125000)⟩⟩,
   .regular ⟨.polynomial 49,[49, 47, 21],⟨areaIndex (3,5,7),true,(20731/62500)⟩⟩, .regular ⟨.polynomial 50,[50, 12, 164],⟨areaIndex (3,5,9),true,(174027/500000)⟩⟩,
   .regular ⟨.polynomial 51,[98, 166, 23],⟨areaIndex (4,5,7),true,(370557/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 196, 206, 199, 162],⟨areaIndex (0,3,5),true,(18779/200000)⟩⟩,
   .regular ⟨.polynomial 71,[207, 58, 48, 194, 33],⟨areaIndex (0,5,9),true,(1233/12500)⟩⟩, .regular ⟨.polynomial 7,[13, 41, 200, 38, 165],⟨areaIndex (2,3,8),true,(15639/62500)⟩⟩,
   .regular ⟨.polynomial 54,[39, 171, 8, 178, 110],⟨areaIndex (1,3,9),true,(74733/500000)⟩⟩, .regular ⟨.polynomial 55,[11, 186, 10, 189, 23],⟨areaIndex (0,1,7),true,(27329/125000)⟩⟩,
   .regular ⟨.polynomial 56,[190, 22, 187, 58, 24],⟨areaIndex (1,2,7),true,(66417/500000)⟩⟩, .regular ⟨.polynomial 57,[191, 6, 188, 8, 25],⟨areaIndex (1,5,7),true,(59813/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(59813/250000)⟩, ⟨areaIndex (1,2,7),true,(66417/500000)⟩, ⟨areaIndex (0,1,7),true,(27329/125000)⟩,
   ⟨areaIndex (1,3,9),true,(74733/500000)⟩, ⟨areaIndex (2,3,8),true,(15639/62500)⟩, ⟨areaIndex (0,5,9),true,(1233/12500)⟩,
   ⟨areaIndex (0,3,5),true,(18779/200000)⟩, ⟨areaIndex (4,5,7),true,(370557/1000000)⟩, ⟨areaIndex (3,5,9),true,(174027/500000)⟩,
   ⟨areaIndex (3,5,7),true,(20731/62500)⟩, ⟨areaIndex (2,5,9),true,(39071/125000)⟩, ⟨areaIndex (2,5,8),true,(154111/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 72,[205, 66, 200, 46, 39],⟨areaIndex (3,5,8),true,(110071/1000000)⟩⟩, .regular ⟨.polynomial 58,[43, 206, 12, 20, 48, 7, 169],⟨areaIndex (1,5,8),true,(74409/250000)⟩⟩,
   .regular ⟨.polynomial 59,[26, 207, 176, 20, 180, 208, 57],⟨areaIndex (2,4,8),true,(162121/1000000)⟩⟩, .regular ⟨.polynomial 14,[203, 6, 176, 22, 8, 49, 163],⟨areaIndex (0,8,9),true,(55441/500000)⟩⟩,
   .regular ⟨.polynomial 15,[65, 192, 182, 20, 19, 193, 167],⟨areaIndex (0,7,8),true,(15179/125000)⟩⟩, .regular ⟨.polynomial 73,[65, 193, 183, 17, 9, 194, 168],⟨areaIndex (3,7,8),true,(12987/125000)⟩⟩,
   .regular ⟨.polynomial 16,[186, 194, 184, 51, 17, 195, 169],⟨areaIndex (5,7,8),true,(24701/200000)⟩⟩, .regular ⟨.polynomial 60,[15, 8, 17, 199, 189, 7, 123],⟨areaIndex (1,7,9),true,(21511/200000)⟩⟩,
   .regular ⟨.polynomial 20,[214, 19, 184, 218, 213, 189, 124],⟨areaIndex (0,4,8),true,(115819/1000000)⟩⟩, .regular ⟨.polynomial 61,[28, 189, 15, 10, 222, 69, 169],⟨areaIndex (0,2,7),true,(5063/50000)⟩⟩,
   .regular ⟨.polynomial 21,[29, 188, 56, 0, 215, 11, 49],⟨areaIndex (2,3,7),true,(2229/10000)⟩⟩, .regular ⟨.polynomial 74,[39, 45, 209, 22, 16, 189, 49],⟨areaIndex (5,7,9),true,(107461/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(107461/1000000)⟩, ⟨areaIndex (2,3,7),true,(2229/10000)⟩, ⟨areaIndex (0,2,7),true,(5063/50000)⟩,
   ⟨areaIndex (0,4,8),true,(115819/1000000)⟩, ⟨areaIndex (1,7,9),true,(21511/200000)⟩, ⟨areaIndex (5,7,8),true,(24701/200000)⟩,
   ⟨areaIndex (3,7,8),true,(12987/125000)⟩, ⟨areaIndex (0,7,8),true,(15179/125000)⟩, ⟨areaIndex (0,8,9),true,(55441/500000)⟩,
   ⟨areaIndex (2,4,8),true,(162121/1000000)⟩, ⟨areaIndex (1,5,8),true,(74409/250000)⟩, ⟨areaIndex (3,5,8),true,(110071/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 75,[39, 50, 59],⟨areaIndex (0,1,2),true,(121437/1000000)⟩⟩, .regular ⟨.polynomial 65,[183, 15, 205],⟨areaIndex (0,3,7),false,(276879/500000)⟩⟩,
   .regular ⟨.polynomial 66,[16, 212, 6],⟨areaIndex (0,1,9),true,(419187/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 10, 193],⟨areaIndex (0,2,8),true,(78923/250000)⟩⟩,
   .regular ⟨.polynomial 67,[6, 214, 56],⟨areaIndex (0,2,9),true,(310001/1000000)⟩⟩, .regular ⟨.polynomial 27,[222, 12, 11],⟨areaIndex (0,3,7),true,(39791/125000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 13, 192],⟨areaIndex (0,4,7),true,(330251/1000000)⟩⟩, .regular ⟨.polynomial 30,[20, 208, 43],⟨areaIndex (1,2,4),true,(398239/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 206, 198],⟨areaIndex (1,2,8),true,(159417/500000)⟩⟩, .regular ⟨.polynomial 76,[54, 209, 46],⟨areaIndex (1,3,4),false,(566211/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[214, 208, 16],⟨areaIndex (1,3,8),true,(36237/125000)⟩⟩, .regular ⟨.polynomial 68,[211, 21, 129],⟨areaIndex (1,4,5),true,(545971/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(545971/1000000)⟩, ⟨areaIndex (1,3,8),true,(36237/125000)⟩, ⟨areaIndex (1,3,4),false,(566211/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(159417/500000)⟩, ⟨areaIndex (1,2,4),true,(398239/1000000)⟩, ⟨areaIndex (0,4,7),true,(330251/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(39791/125000)⟩, ⟨areaIndex (0,2,9),true,(310001/1000000)⟩, ⟨areaIndex (0,2,8),true,(78923/250000)⟩,
   ⟨areaIndex (0,1,9),true,(419187/1000000)⟩, ⟨areaIndex (0,3,7),false,(276879/500000)⟩, ⟨areaIndex (0,1,2),true,(121437/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[204, 202, 17],⟨areaIndex (2,5,8),true,(61901/200000)⟩⟩, .regular ⟨.polynomial 77,[24, 19, 18],⟨areaIndex (3,5,7),true,(5273/15625)⟩⟩,
   .regular ⟨.polynomial 35,[25, 47, 199],⟨areaIndex (3,5,9),true,(87299/250000)⟩⟩, .regular ⟨.polynomial 36,[133, 201, 20],⟨areaIndex (4,5,7),true,(1162/3125)⟩⟩,
   .regular ⟨.polynomial 36,[50, 202, 21],⟨areaIndex (4,5,8),false,(194851/500000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 7] ⟨areaIndex (1,2,3),true,(177821/1000000)⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(177821/1000000)⟩⟩, .regular ⟨.polynomial 39,[48],⟨areaIndex (3,4,5),false,(59921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[202, 224, 14, 34, 15, 226, 214],⟨areaIndex (2,7,9),true,(727/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[203, 10, 238, 60, 203],⟨areaIndex (0,1,8),false,(241247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[204, 11, 239, 61, 21, 202],⟨areaIndex (0,2,8),false,(121717/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[205, 12, 240, 62, 206, 199],⟨areaIndex (1,2,8),false,(551377/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(551377/1000000)⟩, ⟨areaIndex (0,2,8),false,(121717/250000)⟩, ⟨areaIndex (0,1,8),false,(241247/500000)⟩,
   ⟨areaIndex (2,7,9),true,(727/6250)⟩, ⟨areaIndex (3,4,5),false,(59921/200000)⟩, ⟨areaIndex (1,2,5),true,(177821/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(177821/1000000)⟩, ⟨areaIndex (4,5,8),false,(194851/500000)⟩, ⟨areaIndex (4,5,7),true,(1162/3125)⟩,
   ⟨areaIndex (3,5,9),true,(87299/250000)⟩, ⟨areaIndex (3,5,7),true,(5273/15625)⟩, ⟨areaIndex (2,5,8),true,(61901/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[206, 13, 241, 63, 54, 6],⟨areaIndex (2,3,8),true,(126867/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[207, 14, 242, 64, 247, 6, 153],⟨areaIndex (2,5,8),false,(45543/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[208, 15, 243, 65, 21, 232, 220],⟨areaIndex (2,8,9),true,(41423/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[207, 2, 244, 23, 209, 9],⟨areaIndex (1,3,8),false,(452499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[4, 218, 226, 41, 52, 224, 216],⟨areaIndex (3,4,7),true,(34017/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[200, 213, 33, 227, 254, 241, 46],⟨areaIndex (0,5,7),true,(46911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[158, 41, 17, 5, 29, 61, 255],⟨areaIndex (0,1,8),true,(77571/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[200, 15, 223, 67, 157, 11],⟨areaIndex (3,4,7),false,(272411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[201, 150, 19, 41, 158, 12],⟨areaIndex (3,4,8),false,(98603/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 38, 223, 225, 226, 42],⟨areaIndex (2,4,7),true,(87411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 39, 224, 226, 228, 19, 67],⟨areaIndex (3,7,9),true,(39041/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 40, 225, 227, 204, 18],⟨areaIndex (4,5,7),false,(75027/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(75027/125000)⟩, ⟨areaIndex (3,7,9),true,(39041/250000)⟩, ⟨areaIndex (2,4,7),true,(87411/500000)⟩,
   ⟨areaIndex (3,4,8),false,(98603/500000)⟩, ⟨areaIndex (3,4,7),false,(272411/1000000)⟩, ⟨areaIndex (0,1,8),true,(77571/250000)⟩,
   ⟨areaIndex (0,5,7),true,(46911/500000)⟩, ⟨areaIndex (3,4,7),true,(34017/250000)⟩, ⟨areaIndex (1,3,8),false,(452499/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(41423/250000)⟩, ⟨areaIndex (2,5,8),false,(45543/100000)⟩, ⟨areaIndex (2,3,8),true,(126867/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 41, 222, 154, 223, 21, 1],⟨areaIndex (3,8,9),true,(74521/500000)⟩⟩, .regular ⟨.polynomial 0,[44, 235],⟨areaIndex (0,1,3),true,(360641/500000)⟩⟩,
   .regular ⟨.polynomial 41,[228, 44],⟨areaIndex (0,2,3),true,(351873/500000)⟩⟩, .regular ⟨.polynomial 43,[229, 45],⟨areaIndex (2,3,5),true,(351873/500000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 43, 240],⟨areaIndex (0,1,4),true,(519103/1000000)⟩⟩, .regular ⟨.polynomial 46,[245, 242, 12],⟨areaIndex (1,3,4),true,(80517/250000)⟩⟩,
   .regular ⟨.polynomial 48,[234, 21, 42],⟨areaIndex (2,5,9),true,(316781/1000000)⟩⟩, .regular ⟨.polynomial 50,[54, 6, 228],⟨areaIndex (3,5,9),true,(352113/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[43, 259, 269, 267, 225],⟨areaIndex (0,2,5),true,(93033/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 260, 270, 263, 226],⟨areaIndex (0,3,5),true,(47041/500000)⟩⟩,
   .regular ⟨.polynomial 71,[271, 54, 43, 258, 24],⟨areaIndex (0,5,9),true,(10217/100000)⟩⟩, .regular ⟨.polynomial 7,[8, 36, 264, 29, 229],⟨areaIndex (2,3,8),true,(254857/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(254857/1000000)⟩, ⟨areaIndex (0,5,9),true,(10217/100000)⟩, ⟨areaIndex (0,3,5),true,(47041/500000)⟩,
   ⟨areaIndex (0,2,5),true,(93033/1000000)⟩, ⟨areaIndex (3,5,9),true,(352113/1000000)⟩, ⟨areaIndex (2,5,9),true,(316781/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(80517/250000)⟩, ⟨areaIndex (0,1,4),true,(519103/1000000)⟩, ⟨areaIndex (2,3,5),true,(351873/500000)⟩,
   ⟨areaIndex (0,2,3),true,(351873/500000)⟩, ⟨areaIndex (0,1,3),true,(360641/500000)⟩, ⟨areaIndex (3,8,9),true,(74521/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 54,[30, 235, 6, 242, 174],⟨areaIndex (1,3,9),true,(151927/1000000)⟩⟩, .regular ⟨.polynomial 55,[43, 250, 42, 253, 17],⟨areaIndex (0,1,7),true,(110711/500000)⟩⟩,
   .regular ⟨.polynomial 56,[254, 16, 251, 51, 18],⟨areaIndex (1,2,7),true,(6789/50000)⟩⟩, .regular ⟨.polynomial 57,[255, 35, 252, 37, 19],⟨areaIndex (1,5,7),true,(60539/250000)⟩⟩,
   .regular ⟨.polynomial 72,[269, 62, 264, 41, 30],⟨areaIndex (3,5,8),true,(22649/200000)⟩⟩, .regular ⟨.polynomial 58,[34, 270, 40, 15, 44, 7, 233],⟨areaIndex (1,5,8),true,(300871/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 271, 240, 15, 244, 272, 52],⟨areaIndex (2,4,8),true,(164907/1000000)⟩⟩, .regular ⟨.polynomial 14,[267, 6, 240, 17, 8, 44, 227],⟨areaIndex (0,8,9),true,(56323/500000)⟩⟩,
   .regular ⟨.polynomial 15,[58, 256, 246, 15, 52, 257, 231],⟨areaIndex (0,7,8),true,(123243/1000000)⟩⟩, .regular ⟨.polynomial 73,[58, 257, 247, 15, 9, 258, 232],⟨areaIndex (3,7,8),true,(105307/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[250, 258, 248, 46, 45, 259, 233],⟨areaIndex (5,7,8),true,(62439/500000)⟩⟩, .regular ⟨.polynomial 60,[15, 8, 16, 263, 253, 7, 187],⟨areaIndex (1,7,9),true,(110023/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(110023/1000000)⟩, ⟨areaIndex (5,7,8),true,(62439/500000)⟩, ⟨areaIndex (3,7,8),true,(105307/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(123243/1000000)⟩, ⟨areaIndex (0,8,9),true,(56323/500000)⟩, ⟨areaIndex (2,4,8),true,(164907/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(300871/1000000)⟩, ⟨areaIndex (3,5,8),true,(22649/200000)⟩, ⟨areaIndex (1,5,7),true,(60539/250000)⟩,
   ⟨areaIndex (1,2,7),true,(6789/50000)⟩, ⟨areaIndex (0,1,7),true,(110711/500000)⟩, ⟨areaIndex (1,3,9),true,(151927/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[278, 47, 248, 15, 277, 253, 188],⟨areaIndex (0,4,8),true,(115969/1000000)⟩⟩, .regular ⟨.polynomial 61,[23, 253, 15, 10, 286, 62, 233],⟨areaIndex (0,2,7),true,(51117/500000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 252, 51, 0, 279, 11, 40],⟨areaIndex (2,3,7),true,(113311/500000)⟩⟩, .regular ⟨.polynomial 74,[33, 36, 273, 50, 16, 253, 40],⟨areaIndex (5,7,9),true,(55283/500000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 41, 55],⟨areaIndex (0,1,2),true,(569/4000)⟩⟩, .regular ⟨.polynomial 65,[247, 15, 269],⟨areaIndex (0,3,7),false,(68871/125000)⟩⟩,
   .regular ⟨.polynomial 66,[16, 276, 6],⟨areaIndex (0,1,9),true,(84889/200000)⟩⟩, .regular ⟨.polynomial 26,[5, 10, 257],⟨areaIndex (0,2,8),true,(318477/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[6, 278, 47],⟨areaIndex (0,2,9),true,(155777/500000)⟩⟩, .regular ⟨.polynomial 27,[286, 12, 11],⟨areaIndex (0,3,7),true,(6431/20000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 13, 256],⟨areaIndex (0,4,7),true,(83053/250000)⟩⟩, .regular ⟨.polynomial 30,[20, 272, 37],⟨areaIndex (1,2,4),true,(201801/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(201801/500000)⟩, ⟨areaIndex (0,4,7),true,(83053/250000)⟩, ⟨areaIndex (0,3,7),true,(6431/20000)⟩,
   ⟨areaIndex (0,2,9),true,(155777/500000)⟩, ⟨areaIndex (0,2,8),true,(318477/1000000)⟩, ⟨areaIndex (0,1,9),true,(84889/200000)⟩,
   ⟨areaIndex (0,3,7),false,(68871/125000)⟩, ⟨areaIndex (0,1,2),true,(569/4000)⟩, ⟨areaIndex (5,7,9),true,(55283/500000)⟩,
   ⟨areaIndex (2,3,7),true,(113311/500000)⟩, ⟨areaIndex (0,2,7),true,(51117/500000)⟩, ⟨areaIndex (0,4,8),true,(115969/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 31,[21, 270, 262],⟨areaIndex (1,2,8),true,(16089/50000)⟩⟩, .regular ⟨.polynomial 76,[45, 273, 40],⟨areaIndex (1,3,4),false,(111341/200000)⟩⟩,
   .regular ⟨.polynomial 33,[278, 272, 16],⟨areaIndex (1,3,8),true,(291307/1000000)⟩⟩, .regular ⟨.polynomial 68,[275, 21, 193],⟨areaIndex (1,4,5),true,(274603/500000)⟩⟩,
   .regular ⟨.polynomial 34,[268, 266, 17],⟨areaIndex (2,5,8),true,(155439/500000)⟩⟩, .regular ⟨.polynomial 77,[24, 19, 18],⟨areaIndex (3,5,7),true,(34343/100000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 41, 263],⟨areaIndex (3,5,9),true,(355287/1000000)⟩⟩, .regular ⟨.polynomial 36,[197, 265, 20],⟨areaIndex (4,5,7),true,(373213/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[44, 266, 21],⟨areaIndex (4,5,8),false,(191169/500000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 7] ⟨areaIndex (1,2,3),true,(91983/500000)⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(91983/500000)⟩⟩, .regular ⟨.polynomial 39,[43],⟨areaIndex (3,4,5),false,(148127/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(148127/500000)⟩, ⟨areaIndex (1,2,5),true,(91983/500000)⟩, ⟨areaIndex (1,2,3),true,(91983/500000)⟩,
   ⟨areaIndex (4,5,8),false,(191169/500000)⟩, ⟨areaIndex (4,5,7),true,(373213/1000000)⟩, ⟨areaIndex (3,5,9),true,(355287/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(34343/100000)⟩, ⟨areaIndex (2,5,8),true,(155439/500000)⟩, ⟨areaIndex (1,4,5),true,(274603/500000)⟩,
   ⟨areaIndex (1,3,8),true,(291307/1000000)⟩, ⟨areaIndex (1,3,4),false,(111341/200000)⟩, ⟨areaIndex (1,2,8),true,(16089/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[266, 288, 14, 34, 15, 290, 278],⟨areaIndex (2,7,9),true,(116487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[267, 10, 302, 54, 267],⟨areaIndex (0,1,8),false,(481083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[268, 11, 303, 55, 21, 266],⟨areaIndex (0,2,8),false,(483169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[269, 12, 304, 56, 270, 263],⟨areaIndex (1,2,8),false,(551277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[270, 13, 305, 57, 49, 6],⟨areaIndex (2,3,8),true,(32083/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[271, 14, 306, 58, 44, 6, 217],⟨areaIndex (2,5,8),false,(56641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[272, 15, 307, 59, 21, 296, 284],⟨areaIndex (2,8,9),true,(166569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[271, 2, 308, 23, 273, 9],⟨areaIndex (1,3,8),false,(224587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[4, 282, 290, 41, 50, 288, 280],⟨areaIndex (3,4,7),true,(34047/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[264, 277, 33, 291, 318, 305, 46],⟨areaIndex (0,5,7),true,(94337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[222, 41, 17, 5, 29, 56, 319],⟨areaIndex (0,1,8),true,(62899/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[264, 15, 287, 61, 221, 11],⟨areaIndex (3,4,7),false,(16983/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(16983/62500)⟩, ⟨areaIndex (0,1,8),true,(62899/200000)⟩, ⟨areaIndex (0,5,7),true,(94337/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(34047/250000)⟩, ⟨areaIndex (1,3,8),false,(224587/500000)⟩, ⟨areaIndex (2,8,9),true,(166569/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(56641/125000)⟩, ⟨areaIndex (2,3,8),true,(32083/125000)⟩, ⟨areaIndex (1,2,8),false,(551277/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(483169/1000000)⟩, ⟨areaIndex (0,1,8),false,(481083/1000000)⟩, ⟨areaIndex (2,7,9),true,(116487/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[265, 214, 19, 41, 222, 12],⟨areaIndex (3,4,8),false,(196081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 38, 287, 289, 290, 42],⟨areaIndex (2,4,7),true,(88141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 39, 288, 290, 292, 19, 61],⟨areaIndex (3,7,9),true,(158333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 40, 289, 291, 268, 18],⟨areaIndex (4,5,7),false,(597283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 41, 286, 218, 287, 21, 1],⟨areaIndex (3,8,9),true,(15083/100000)⟩⟩, .regular ⟨.polynomial 0,[44, 299],⟨areaIndex (0,1,3),true,(723093/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[292, 44],⟨areaIndex (0,2,3),true,(705157/1000000)⟩⟩, .regular ⟨.polynomial 43,[293, 45],⟨areaIndex (2,3,5),true,(705157/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[9, 43, 304],⟨areaIndex (0,1,4),true,(65433/125000)⟩⟩, .regular ⟨.polynomial 46,[309, 306, 12],⟨areaIndex (1,3,4),true,(80547/250000)⟩⟩,
   .regular ⟨.polynomial 48,[298, 21, 42],⟨areaIndex (2,5,9),true,(320053/1000000)⟩⟩, .regular ⟨.polynomial 50,[54, 6, 292],⟨areaIndex (3,5,9),true,(14283/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(14283/40000)⟩, ⟨areaIndex (2,5,9),true,(320053/1000000)⟩, ⟨areaIndex (1,3,4),true,(80547/250000)⟩,
   ⟨areaIndex (0,1,4),true,(65433/125000)⟩, ⟨areaIndex (2,3,5),true,(705157/1000000)⟩, ⟨areaIndex (0,2,3),true,(705157/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(723093/1000000)⟩, ⟨areaIndex (3,8,9),true,(15083/100000)⟩, ⟨areaIndex (4,5,7),false,(597283/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(158333/1000000)⟩, ⟨areaIndex (2,4,7),true,(88141/500000)⟩, ⟨areaIndex (3,4,8),false,(196081/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 78,[43, 323, 333, 331, 289],⟨areaIndex (0,2,5),true,(95407/1000000)⟩⟩, .regular ⟨.polynomial 52,[7, 324, 334, 327, 290],⟨areaIndex (0,3,5),true,(94289/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[335, 54, 43, 322, 24],⟨areaIndex (0,5,9),true,(103827/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 36, 328, 29, 293],⟨areaIndex (2,3,8),true,(257139/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[30, 299, 6, 306, 238],⟨areaIndex (1,3,9),true,(153831/1000000)⟩⟩, .regular ⟨.polynomial 55,[43, 314, 42, 317, 17],⟨areaIndex (0,1,7),true,(27969/125000)⟩⟩,
   .regular ⟨.polynomial 56,[318, 16, 315, 51, 18],⟨areaIndex (1,2,7),true,(27579/200000)⟩⟩, .regular ⟨.polynomial 57,[319, 35, 316, 37, 19],⟨areaIndex (1,5,7),true,(245273/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[333, 62, 328, 41, 30],⟨areaIndex (3,5,8),true,(28619/250000)⟩⟩, .regular ⟨.polynomial 58,[34, 334, 40, 15, 44, 7, 297],⟨areaIndex (1,5,8),true,(37953/125000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 335, 304, 15, 308, 336, 52],⟨areaIndex (2,4,8),true,(166227/1000000)⟩⟩, .regular ⟨.polynomial 14,[331, 6, 304, 17, 8, 44, 291],⟨areaIndex (0,8,9),true,(22727/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(22727/200000)⟩, ⟨areaIndex (2,4,8),true,(166227/1000000)⟩, ⟨areaIndex (1,5,8),true,(37953/125000)⟩,
   ⟨areaIndex (3,5,8),true,(28619/250000)⟩, ⟨areaIndex (1,5,7),true,(245273/1000000)⟩, ⟨areaIndex (1,2,7),true,(27579/200000)⟩,
   ⟨areaIndex (0,1,7),true,(27969/125000)⟩, ⟨areaIndex (1,3,9),true,(153831/1000000)⟩, ⟨areaIndex (2,3,8),true,(257139/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(103827/1000000)⟩, ⟨areaIndex (0,3,5),true,(94289/1000000)⟩, ⟨areaIndex (0,2,5),true,(95407/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 15,[58, 320, 310, 15, 52, 321, 295],⟨areaIndex (0,7,8),true,(15539/125000)⟩⟩, .regular ⟨.polynomial 73,[58, 321, 311, 15, 9, 322, 296],⟨areaIndex (3,7,8),true,(106113/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[314, 322, 312, 46, 45, 323, 297],⟨areaIndex (5,7,8),true,(25097/200000)⟩⟩, .regular ⟨.polynomial 60,[15, 8, 16, 327, 317, 7, 251],⟨areaIndex (1,7,9),true,(112253/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[342, 47, 312, 15, 341, 317, 252],⟨areaIndex (0,4,8),true,(7273/62500)⟩⟩, .regular ⟨.polynomial 61,[23, 317, 15, 10, 350, 62, 297],⟨areaIndex (0,2,7),true,(102989/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 316, 51, 0, 343, 11, 40],⟨areaIndex (2,3,7),true,(228803/1000000)⟩⟩, .regular ⟨.polynomial 74,[33, 36, 337, 50, 16, 317, 40],⟨areaIndex (5,7,9),true,(14043/125000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 41, 55],⟨areaIndex (0,1,2),true,(76553/500000)⟩⟩, .regular ⟨.polynomial 65,[311, 15, 333],⟨areaIndex (0,3,7),false,(274319/500000)⟩⟩,
   .regular ⟨.polynomial 66,[16, 340, 6],⟨areaIndex (0,1,9),true,(85801/200000)⟩⟩, .regular ⟨.polynomial 26,[5, 10, 321],⟨areaIndex (0,2,8),true,(320301/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(320301/1000000)⟩, ⟨areaIndex (0,1,9),true,(85801/200000)⟩, ⟨areaIndex (0,3,7),false,(274319/500000)⟩,
   ⟨areaIndex (0,1,2),true,(76553/500000)⟩, ⟨areaIndex (5,7,9),true,(14043/125000)⟩, ⟨areaIndex (2,3,7),true,(228803/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(102989/1000000)⟩, ⟨areaIndex (0,4,8),true,(7273/62500)⟩, ⟨areaIndex (1,7,9),true,(112253/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(25097/200000)⟩, ⟨areaIndex (3,7,8),true,(106113/1000000)⟩, ⟨areaIndex (0,7,8),true,(15539/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 67,[6, 342, 47],⟨areaIndex (0,2,9),true,(78119/250000)⟩⟩, .regular ⟨.polynomial 27,[350, 12, 11],⟨areaIndex (0,3,7),true,(12937/40000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 13, 320],⟨areaIndex (0,4,7),true,(4171/12500)⟩⟩, .regular ⟨.polynomial 30,[20, 336, 37],⟨areaIndex (1,2,4),true,(407177/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 334, 326],⟨areaIndex (1,2,8),true,(64779/200000)⟩⟩, .regular ⟨.polynomial 76,[45, 337, 40],⟨areaIndex (1,3,4),false,(110451/200000)⟩⟩,
   .regular ⟨.polynomial 33,[342, 336, 16],⟨areaIndex (1,3,8),true,(292113/1000000)⟩⟩, .regular ⟨.polynomial 68,[339, 21, 257],⟨areaIndex (1,4,5),true,(551959/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[332, 330, 17],⟨areaIndex (2,5,8),true,(62297/200000)⟩⟩, .regular ⟨.polynomial 77,[24, 19, 18],⟨areaIndex (3,5,7),true,(173037/500000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 41, 327],⟨areaIndex (3,5,9),true,(179153/500000)⟩⟩, .regular ⟨.polynomial 36,[261, 329, 20],⟨areaIndex (4,5,7),true,(18691/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(18691/50000)⟩, ⟨areaIndex (3,5,9),true,(179153/500000)⟩, ⟨areaIndex (3,5,7),true,(173037/500000)⟩,
   ⟨areaIndex (2,5,8),true,(62297/200000)⟩, ⟨areaIndex (1,4,5),true,(551959/1000000)⟩, ⟨areaIndex (1,3,8),true,(292113/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(110451/200000)⟩, ⟨areaIndex (1,2,8),true,(64779/200000)⟩, ⟨areaIndex (1,2,4),true,(407177/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4171/12500)⟩, ⟨areaIndex (0,3,7),true,(12937/40000)⟩, ⟨areaIndex (0,2,9),true,(78119/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[44, 330, 21],⟨areaIndex (4,5,8),false,(189399/500000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 7] ⟨areaIndex (1,2,3),true,(187367/1000000)⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(187367/1000000)⟩⟩, .regular ⟨.polynomial 39,[43],⟨areaIndex (3,4,5),false,(294843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[330, 352, 14, 34, 15, 354, 342],⟨areaIndex (2,7,9),true,(58293/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[331, 10, 366, 54, 331],⟨areaIndex (0,1,8),false,(480277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[332, 11, 367, 55, 21, 330],⟨areaIndex (0,2,8),false,(30073/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[333, 12, 368, 56, 334, 327],⟨areaIndex (1,2,8),false,(551221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[334, 13, 369, 57, 49, 6],⟨areaIndex (2,3,8),true,(129081/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[335, 14, 370, 58, 44, 6, 281],⟨areaIndex (2,5,8),false,(45103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[336, 15, 371, 59, 21, 360, 348],⟨areaIndex (2,8,9),true,(41771/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[335, 2, 372, 23, 337, 9],⟨areaIndex (1,3,8),false,(447061/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(447061/1000000)⟩, ⟨areaIndex (2,8,9),true,(41771/250000)⟩, ⟨areaIndex (2,5,8),false,(45103/100000)⟩,
   ⟨areaIndex (2,3,8),true,(129081/500000)⟩, ⟨areaIndex (1,2,8),false,(551221/1000000)⟩, ⟨areaIndex (0,2,8),false,(30073/62500)⟩,
   ⟨areaIndex (0,1,8),false,(480277/1000000)⟩, ⟨areaIndex (2,7,9),true,(58293/500000)⟩, ⟨areaIndex (3,4,5),false,(294843/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(187367/1000000)⟩, ⟨areaIndex (1,2,3),true,(187367/1000000)⟩, ⟨areaIndex (4,5,8),false,(189399/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[5, 346, 35, 30, 339, 6],⟨areaIndex (0,1,7),false,(27897/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[5, 347, 355, 42, 51, 353, 345],⟨areaIndex (3,4,7),true,(136213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[329, 342, 34, 356, 383, 370, 47],⟨areaIndex (0,5,7),true,(94579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[287, 42, 18, 6, 30, 57, 384],⟨areaIndex (0,1,8),true,(158487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[288, 43, 19, 7, 288],⟨areaIndex (2,3,8),false,(481039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[330, 17, 353, 63, 287, 13],⟨areaIndex (3,4,7),false,(271429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[331, 280, 21, 43, 288, 14],⟨areaIndex (3,4,8),false,(48897/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 40, 353, 355, 356, 44],⟨areaIndex (2,4,7),true,(88687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 41, 354, 356, 358, 21, 63],⟨areaIndex (3,7,9),true,(39907/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 42, 355, 357, 334, 20],⟨areaIndex (4,5,7),false,(595237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 43, 352, 284, 353, 23, 1],⟨areaIndex (3,8,9),true,(75919/500000)⟩⟩, .regular ⟨.polynomial 0,[46, 365],⟨areaIndex (0,1,3),true,(362081/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(362081/500000)⟩, ⟨areaIndex (3,8,9),true,(75919/500000)⟩, ⟨areaIndex (4,5,7),false,(595237/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(39907/250000)⟩, ⟨areaIndex (2,4,7),true,(88687/500000)⟩, ⟨areaIndex (3,4,8),false,(48897/250000)⟩,
   ⟨areaIndex (3,4,7),false,(271429/1000000)⟩, ⟨areaIndex (2,3,8),false,(481039/1000000)⟩, ⟨areaIndex (0,1,8),true,(158487/500000)⟩,
   ⟨areaIndex (0,5,7),true,(94579/1000000)⟩, ⟨areaIndex (3,4,7),true,(136213/1000000)⟩, ⟨areaIndex (0,1,7),false,(27897/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[358, 46],⟨areaIndex (0,2,3),true,(705963/1000000)⟩⟩, .regular ⟨.polynomial 43,[359, 47],⟨areaIndex (2,3,5),true,(705963/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 45, 370],⟨areaIndex (0,1,4),true,(263171/500000)⟩⟩, .regular ⟨.polynomial 46,[375, 372, 13],⟨areaIndex (1,3,4),true,(322213/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[364, 23, 44],⟨areaIndex (2,5,9),true,(32193/100000)⟩⟩, .regular ⟨.polynomial 50,[56, 6, 358],⟨areaIndex (3,5,9),true,(179657/500000)⟩⟩,
   .regular ⟨.polynomial 78,[45, 389, 399, 397, 355],⟨areaIndex (0,2,5),true,(48323/500000)⟩⟩, .regular ⟨.polynomial 52,[7, 390, 400, 393, 356],⟨areaIndex (0,3,5),true,(94411/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[401, 56, 45, 388, 26],⟨areaIndex (0,5,9),true,(4203/40000)⟩⟩, .regular ⟨.polynomial 7,[8, 38, 394, 31, 359],⟨areaIndex (2,3,8),true,(129217/500000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 365, 6, 372, 304],⟨areaIndex (1,3,9),true,(19359/125000)⟩⟩, .regular ⟨.polynomial 55,[45, 380, 44, 383, 22],⟨areaIndex (3,4,7),true,(136911/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(136911/1000000)⟩, ⟨areaIndex (1,3,9),true,(19359/125000)⟩, ⟨areaIndex (2,3,8),true,(129217/500000)⟩,
   ⟨areaIndex (0,5,9),true,(4203/40000)⟩, ⟨areaIndex (0,3,5),true,(94411/1000000)⟩, ⟨areaIndex (0,2,5),true,(48323/500000)⟩,
   ⟨areaIndex (3,5,9),true,(179657/500000)⟩, ⟨areaIndex (2,5,9),true,(32193/100000)⟩, ⟨areaIndex (1,3,4),true,(322213/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(263171/500000)⟩, ⟨areaIndex (2,3,5),true,(705963/1000000)⟩, ⟨areaIndex (0,2,3),true,(705963/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 56,[384, 16, 381, 53, 18],⟨areaIndex (1,2,7),true,(4349/31250)⟩⟩, .regular ⟨.polynomial 57,[385, 37, 382, 39, 19],⟨areaIndex (1,5,7),true,(123329/500000)⟩⟩,
   .regular ⟨.polynomial 72,[399, 64, 394, 43, 32],⟨areaIndex (3,5,8),true,(115357/1000000)⟩⟩, .regular ⟨.polynomial 58,[36, 400, 42, 15, 46, 7, 363],⟨areaIndex (1,5,8),true,(61021/200000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 401, 370, 15, 374, 402, 54],⟨areaIndex (2,4,8),true,(33451/200000)⟩⟩, .regular ⟨.polynomial 14,[397, 6, 370, 17, 8, 46, 357],⟨areaIndex (0,8,9),true,(11429/100000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 386, 376, 15, 54, 387, 361],⟨areaIndex (0,7,8),true,(125031/1000000)⟩⟩, .regular ⟨.polynomial 73,[60, 387, 377, 15, 9, 388, 362],⟨areaIndex (3,7,8),true,(53287/500000)⟩⟩,
   .regular ⟨.polynomial 16,[380, 388, 378, 48, 47, 389, 363],⟨areaIndex (5,7,8),true,(15741/125000)⟩⟩, .regular ⟨.polynomial 17,[20, 387, 406, 8, 57, 393, 28],⟨areaIndex (0,1,7),true,(112657/500000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 9, 17, 394, 384, 8, 318],⟨areaIndex (1,7,9),true,(14179/125000)⟩⟩, .regular ⟨.polynomial 20,[409, 50, 379, 16, 408, 384, 319],⟨areaIndex (0,4,8),true,(23313/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(23313/200000)⟩, ⟨areaIndex (1,7,9),true,(14179/125000)⟩, ⟨areaIndex (0,1,7),true,(112657/500000)⟩,
   ⟨areaIndex (5,7,8),true,(15741/125000)⟩, ⟨areaIndex (3,7,8),true,(53287/500000)⟩, ⟨areaIndex (0,7,8),true,(125031/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(11429/100000)⟩, ⟨areaIndex (2,4,8),true,(33451/200000)⟩, ⟨areaIndex (1,5,8),true,(61021/200000)⟩,
   ⟨areaIndex (3,5,8),true,(115357/1000000)⟩, ⟨areaIndex (1,5,7),true,(123329/500000)⟩, ⟨areaIndex (1,2,7),true,(4349/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 61,[24, 384, 16, 11, 417, 65, 364],⟨areaIndex (0,2,7),true,(20687/200000)⟩⟩, .regular ⟨.polynomial 21,[25, 383, 54, 0, 410, 12, 43],⟨areaIndex (2,3,7),true,(57521/250000)⟩⟩,
   .regular ⟨.polynomial 74,[35, 39, 404, 53, 17, 384, 43],⟨areaIndex (5,7,9),true,(56677/500000)⟩⟩, .regular ⟨.polynomial 75,[35, 44, 58],⟨areaIndex (0,1,2),true,(159701/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[378, 6, 400],⟨areaIndex (0,3,7),false,(136769/250000)⟩⟩, .regular ⟨.polynomial 66,[7, 407, 6],⟨areaIndex (0,1,9),true,(215873/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 11, 388],⟨areaIndex (0,2,8),true,(160733/500000)⟩⟩, .regular ⟨.polynomial 67,[6, 409, 50],⟨areaIndex (0,2,9),true,(313021/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[417, 13, 12],⟨areaIndex (0,3,7),true,(64921/200000)⟩⟩, .regular ⟨.polynomial 29,[9, 14, 387],⟨areaIndex (0,4,7),true,(83649/250000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 403, 38],⟨areaIndex (1,2,4),true,(204771/500000)⟩⟩, .regular ⟨.polynomial 31,[22, 401, 393],⟨areaIndex (1,2,8),true,(20323/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(20323/62500)⟩, ⟨areaIndex (1,2,4),true,(204771/500000)⟩, ⟨areaIndex (0,4,7),true,(83649/250000)⟩,
   ⟨areaIndex (0,3,7),true,(64921/200000)⟩, ⟨areaIndex (0,2,9),true,(313021/1000000)⟩, ⟨areaIndex (0,2,8),true,(160733/500000)⟩,
   ⟨areaIndex (0,1,9),true,(215873/500000)⟩, ⟨areaIndex (0,3,7),false,(136769/250000)⟩, ⟨areaIndex (0,1,2),true,(159701/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(56677/500000)⟩, ⟨areaIndex (2,3,7),true,(57521/250000)⟩, ⟨areaIndex (0,2,7),true,(20687/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 32,[408, 405, 24],⟨areaIndex (1,3,4),true,(322911/1000000)⟩⟩, .regular ⟨.polynomial 76,[49, 405, 42],⟨areaIndex (1,3,4),false,(549649/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[410, 404, 18],⟨areaIndex (1,3,8),true,(146287/500000)⟩⟩, .regular ⟨.polynomial 68,[407, 23, 325],⟨areaIndex (1,4,5),true,(3459/6250)⟩⟩,
   .regular ⟨.polynomial 34,[400, 398, 19],⟨areaIndex (2,5,8),true,(38991/125000)⟩⟩, .regular ⟨.polynomial 77,[26, 21, 20],⟨areaIndex (3,5,7),true,(347859/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[27, 43, 395],⟨areaIndex (3,5,9),true,(72039/200000)⟩⟩, .regular ⟨.polynomial 36,[329, 397, 22],⟨areaIndex (4,5,7),true,(374263/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[46, 398, 23],⟨areaIndex (4,5,8),false,(376309/1000000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 7] ⟨areaIndex (1,2,3),true,(94749/500000)⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(94749/500000)⟩⟩, .regular ⟨.polynomial 39,[45],⟨areaIndex (3,4,5),false,(294037/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(294037/1000000)⟩, ⟨areaIndex (1,2,5),true,(94749/500000)⟩, ⟨areaIndex (1,2,3),true,(94749/500000)⟩,
   ⟨areaIndex (4,5,8),false,(376309/1000000)⟩, ⟨areaIndex (4,5,7),true,(374263/1000000)⟩, ⟨areaIndex (3,5,9),true,(72039/200000)⟩,
   ⟨areaIndex (3,5,7),true,(347859/1000000)⟩, ⟨areaIndex (2,5,8),true,(38991/125000)⟩, ⟨areaIndex (1,4,5),true,(3459/6250)⟩,
   ⟨areaIndex (1,3,8),true,(146287/500000)⟩, ⟨areaIndex (1,3,4),false,(549649/1000000)⟩, ⟨areaIndex (1,3,4),true,(322911/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[398, 420, 15, 26, 16, 422, 410],⟨areaIndex (2,7,9),true,(29161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[399, 10, 434, 57, 399],⟨areaIndex (0,1,8),false,(59977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[400, 11, 435, 58, 22, 398],⟨areaIndex (0,2,8),false,(479981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[401, 12, 436, 59, 50, 5],⟨areaIndex (2,3,8),true,(259039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[402, 13, 437, 60, 45, 5, 348],⟨areaIndex (2,5,8),false,(56231/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[403, 14, 438, 61, 21, 427, 415],⟨areaIndex (2,8,9),true,(33477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[402, 2, 439, 23, 404, 8],⟨areaIndex (1,3,8),false,(89143/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[4, 413, 36, 30, 406, 5],⟨areaIndex (0,1,7),false,(445831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[395, 408, 33, 422, 449, 436, 47],⟨areaIndex (0,5,7),true,(94761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[353, 42, 16, 5, 29, 57, 450],⟨areaIndex (0,1,8),true,(318547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[354, 43, 17, 6, 354],⟨areaIndex (2,3,8),false,(95943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[396, 15, 419, 63, 353, 11],⟨areaIndex (3,4,7),false,(271253/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(271253/1000000)⟩, ⟨areaIndex (2,3,8),false,(95943/200000)⟩, ⟨areaIndex (0,1,8),true,(318547/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(94761/1000000)⟩, ⟨areaIndex (0,1,7),false,(445831/1000000)⟩, ⟨areaIndex (1,3,8),false,(89143/200000)⟩,
   ⟨areaIndex (2,8,9),true,(33477/200000)⟩, ⟨areaIndex (2,5,8),false,(56231/125000)⟩, ⟨areaIndex (2,3,8),true,(259039/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(479981/1000000)⟩, ⟨areaIndex (0,1,8),false,(59977/125000)⟩, ⟨areaIndex (2,7,9),true,(29161/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[397, 346, 19, 43, 354, 12],⟨areaIndex (3,4,8),false,(48817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 40, 419, 421, 422, 44],⟨areaIndex (2,4,7),true,(44513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 41, 420, 422, 424, 19, 63],⟨areaIndex (3,7,9),true,(80201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[10, 42, 421, 423, 400, 18],⟨areaIndex (4,5,7),false,(23759/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 43, 418, 350, 419, 21, 1],⟨areaIndex (3,8,9),true,(76231/500000)⟩⟩, .regular ⟨.polynomial 0,[46, 431],⟨areaIndex (0,1,3),true,(724881/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[424, 46],⟨areaIndex (0,2,3),true,(88303/125000)⟩⟩, .regular ⟨.polynomial 43,[425, 47],⟨areaIndex (2,3,5),true,(88303/125000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 44, 436],⟨areaIndex (0,1,4),true,(33007/62500)⟩⟩, .regular ⟨.polynomial 48,[429, 20, 42],⟨areaIndex (2,5,9),true,(161499/500000)⟩⟩,
   .regular ⟨.polynomial 50,[55, 5, 423],⟨areaIndex (3,5,9),true,(360819/1000000)⟩⟩, .regular ⟨.polynomial 78,[43, 454, 464, 462, 420],⟨areaIndex (0,2,5),true,(48699/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(48699/500000)⟩, ⟨areaIndex (3,5,9),true,(360819/1000000)⟩, ⟨areaIndex (2,5,9),true,(161499/500000)⟩,
   ⟨areaIndex (0,1,4),true,(33007/62500)⟩, ⟨areaIndex (2,3,5),true,(88303/125000)⟩, ⟨areaIndex (0,2,3),true,(88303/125000)⟩,
   ⟨areaIndex (0,1,3),true,(724881/1000000)⟩, ⟨areaIndex (3,8,9),true,(76231/500000)⟩, ⟨areaIndex (4,5,7),false,(23759/40000)⟩,
   ⟨areaIndex (3,7,9),true,(80201/500000)⟩, ⟨areaIndex (2,4,7),true,(44513/250000)⟩, ⟨areaIndex (3,4,8),false,(48817/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 52,[6, 455, 465, 458, 421],⟨areaIndex (0,3,5),true,(94493/1000000)⟩⟩, .regular ⟨.polynomial 71,[466, 55, 43, 453, 23],⟨areaIndex (0,5,9),true,(21167/200000)⟩⟩,
   .regular ⟨.polynomial 7,[7, 35, 459, 28, 424],⟨areaIndex (2,3,8),true,(51839/200000)⟩⟩, .regular ⟨.polynomial 54,[29, 430, 38, 437, 369],⟨areaIndex (1,3,9),true,(38933/250000)⟩⟩,
   .regular ⟨.polynomial 55,[43, 445, 42, 448, 20],⟨areaIndex (3,4,7),true,(34377/250000)⟩⟩, .regular ⟨.polynomial 56,[449, 15, 446, 51, 17],⟨areaIndex (1,2,7),true,(13993/100000)⟩⟩,
   .regular ⟨.polynomial 57,[450, 34, 447, 36, 18],⟨areaIndex (1,5,7),true,(247581/1000000)⟩⟩, .regular ⟨.polynomial 72,[464, 63, 459, 40, 29],⟨areaIndex (3,5,8),true,(28961/250000)⟩⟩,
   .regular ⟨.polynomial 58,[33, 465, 39, 14, 44, 7, 428],⟨areaIndex (1,5,8),true,(306097/1000000)⟩⟩, .regular ⟨.polynomial 59,[19, 466, 435, 14, 439, 467, 52],⟨areaIndex (2,4,8),true,(83963/500000)⟩⟩,
   .regular ⟨.polynomial 14,[462, 6, 435, 16, 8, 43, 422],⟨areaIndex (0,8,9),true,(57357/500000)⟩⟩, .regular ⟨.polynomial 15,[58, 451, 441, 14, 52, 452, 426],⟨areaIndex (0,7,8),true,(31369/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(31369/250000)⟩, ⟨areaIndex (0,8,9),true,(57357/500000)⟩, ⟨areaIndex (2,4,8),true,(83963/500000)⟩,
   ⟨areaIndex (1,5,8),true,(306097/1000000)⟩, ⟨areaIndex (3,5,8),true,(28961/250000)⟩, ⟨areaIndex (1,5,7),true,(247581/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(13993/100000)⟩, ⟨areaIndex (3,4,7),true,(34377/250000)⟩, ⟨areaIndex (1,3,9),true,(38933/250000)⟩,
   ⟨areaIndex (2,3,8),true,(51839/200000)⟩, ⟨areaIndex (0,5,9),true,(21167/200000)⟩, ⟨areaIndex (0,3,5),true,(94493/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 73,[58, 452, 442, 47, 9, 453, 427],⟨areaIndex (3,7,8),true,(21387/200000)⟩⟩, .regular ⟨.polynomial 16,[445, 453, 443, 45, 44, 454, 428],⟨areaIndex (5,7,8),true,(126181/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 452, 471, 8, 55, 458, 27],⟨areaIndex (0,1,7),true,(226399/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 9, 17, 459, 449, 8, 383],⟨areaIndex (1,7,9),true,(114171/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[474, 47, 444, 16, 473, 449, 384],⟨areaIndex (0,4,8),true,(29173/250000)⟩⟩, .regular ⟨.polynomial 61,[23, 449, 16, 11, 482, 63, 429],⟨areaIndex (0,2,7),true,(103709/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 448, 51, 0, 475, 12, 40],⟨areaIndex (2,3,7),true,(230859/1000000)⟩⟩, .regular ⟨.polynomial 74,[34, 37, 469, 50, 17, 449, 40],⟨areaIndex (5,7,9),true,(113991/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[34, 41, 56],⟨areaIndex (0,1,2),true,(81867/500000)⟩⟩, .regular ⟨.polynomial 65,[443, 6, 465],⟨areaIndex (0,3,7),false,(545991/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 472, 6],⟨areaIndex (0,1,9),true,(43357/100000)⟩⟩, .regular ⟨.polynomial 26,[5, 11, 453],⟨areaIndex (0,2,8),true,(64437/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(64437/200000)⟩, ⟨areaIndex (0,1,9),true,(43357/100000)⟩, ⟨areaIndex (0,3,7),false,(545991/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(81867/500000)⟩, ⟨areaIndex (5,7,9),true,(113991/1000000)⟩, ⟨areaIndex (2,3,7),true,(230859/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(103709/1000000)⟩, ⟨areaIndex (0,4,8),true,(29173/250000)⟩, ⟨areaIndex (1,7,9),true,(114171/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(226399/1000000)⟩, ⟨areaIndex (5,7,8),true,(126181/1000000)⟩, ⟨areaIndex (3,7,8),true,(21387/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 67,[6, 474, 47],⟨areaIndex (0,2,9),true,(313353/1000000)⟩⟩, .regular ⟨.polynomial 27,[482, 13, 12],⟨areaIndex (0,3,7),true,(325411/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 14, 452],⟨areaIndex (0,4,7),true,(5237/15625)⟩⟩, .regular ⟨.polynomial 30,[21, 468, 37],⟨areaIndex (1,2,4),true,(205491/500000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 466, 458],⟨areaIndex (1,2,8),true,(32593/100000)⟩⟩, .regular ⟨.polynomial 32,[473, 470, 24],⟨areaIndex (1,3,4),true,(80877/250000)⟩⟩,
   .regular ⟨.polynomial 76,[47, 470, 41],⟨areaIndex (1,3,4),false,(547983/1000000)⟩⟩, .regular ⟨.polynomial 33,[475, 469, 18],⟨areaIndex (1,3,8),true,(58587/200000)⟩⟩,
   .regular ⟨.polynomial 68,[472, 23, 390],⟨areaIndex (1,4,5),true,(8663/15625)⟩⟩, .regular ⟨.polynomial 34,[465, 463, 19],⟨areaIndex (2,5,8),true,(312181/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[26, 21, 20],⟨areaIndex (3,5,7),true,(2181/6250)⟩⟩, .regular ⟨.polynomial 35,[27, 42, 460],⟨areaIndex (3,5,9),true,(180653/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(180653/500000)⟩, ⟨areaIndex (3,5,7),true,(2181/6250)⟩, ⟨areaIndex (2,5,8),true,(312181/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(8663/15625)⟩, ⟨areaIndex (1,3,8),true,(58587/200000)⟩, ⟨areaIndex (1,3,4),false,(547983/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(80877/250000)⟩, ⟨areaIndex (1,2,8),true,(32593/100000)⟩, ⟨areaIndex (1,2,4),true,(205491/500000)⟩,
   ⟨areaIndex (0,4,7),true,(5237/15625)⟩, ⟨areaIndex (0,3,7),true,(325411/1000000)⟩, ⟨areaIndex (0,2,9),true,(313353/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 36,[394, 462, 22],⟨areaIndex (4,5,7),true,(93629/250000)⟩⟩, .regular ⟨.polynomial 36,[45, 463, 23],⟨areaIndex (4,5,8),false,(187397/500000)⟩⟩,
   .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 7] ⟨areaIndex (1,2,3),true,(95417/500000)⟩, .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(95417/500000)⟩⟩,
   .regular ⟨.polynomial 39,[44],⟨areaIndex (3,4,5),false,(36697/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[463, 485, 15, 26, 16, 487, 475],⟨areaIndex (2,7,9),true,(2917/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[464, 10, 499, 56, 464],⟨areaIndex (0,1,8),false,(95891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[465, 11, 500, 57, 22, 463],⟨areaIndex (0,2,8),false,(239587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[466, 12, 501, 58, 49, 5],⟨areaIndex (2,3,8),true,(259633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[467, 13, 502, 59, 45, 5, 413],⟨areaIndex (2,5,8),false,(449031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[468, 14, 503, 60, 21, 492, 480],⟨areaIndex (2,8,9),true,(167589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[467, 2, 504, 23, 469, 8],⟨areaIndex (1,3,8),false,(444883/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(444883/1000000)⟩, ⟨areaIndex (2,8,9),true,(167589/1000000)⟩, ⟨areaIndex (2,5,8),false,(449031/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(259633/1000000)⟩, ⟨areaIndex (0,2,8),false,(239587/500000)⟩, ⟨areaIndex (0,1,8),false,(95891/200000)⟩,
   ⟨areaIndex (2,7,9),true,(2917/25000)⟩, ⟨areaIndex (3,4,5),false,(36697/125000)⟩, ⟨areaIndex (1,2,5),true,(95417/500000)⟩,
   ⟨areaIndex (1,2,3),true,(95417/500000)⟩, ⟨areaIndex (4,5,8),false,(187397/500000)⟩, ⟨areaIndex (4,5,7),true,(93629/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[4, 478, 36, 30, 471, 5],⟨areaIndex (0,1,7),false,(44547/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[460, 473, 33, 487, 514, 501, 47],⟨areaIndex (0,5,7),true,(11859/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[418, 42, 16, 5, 29, 56, 515],⟨areaIndex (0,1,8),true,(319521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[419, 43, 17, 6, 419],⟨areaIndex (2,3,8),false,(19159/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[461, 15, 484, 62, 418, 11],⟨areaIndex (3,4,7),false,(5423/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[462, 411, 19, 43, 419, 12],⟨areaIndex (3,4,8),false,(195083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 40, 484, 486, 487, 44],⟨areaIndex (2,4,7),true,(35703/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 41, 485, 487, 489, 19, 62],⟨areaIndex (3,7,9),true,(40221/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[10, 42, 486, 488, 465, 18],⟨areaIndex (4,5,7),false,(29657/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 43, 483, 415, 484, 21, 1],⟨areaIndex (3,8,9),true,(76423/500000)⟩⟩,
   .regular ⟨.polynomial 0,[46, 496],⟨areaIndex (0,1,3),true,(362663/500000)⟩⟩, .regular ⟨.polynomial 41,[489, 46],⟨areaIndex (0,2,3),true,(141357/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(141357/200000)⟩, ⟨areaIndex (0,1,3),true,(362663/500000)⟩, ⟨areaIndex (3,8,9),true,(76423/500000)⟩,
   ⟨areaIndex (4,5,7),false,(29657/50000)⟩, ⟨areaIndex (3,7,9),true,(40221/250000)⟩, ⟨areaIndex (2,4,7),true,(35703/200000)⟩,
   ⟨areaIndex (3,4,8),false,(195083/1000000)⟩, ⟨areaIndex (3,4,7),false,(5423/20000)⟩, ⟨areaIndex (2,3,8),false,(19159/40000)⟩,
   ⟨areaIndex (0,1,8),true,(319521/1000000)⟩, ⟨areaIndex (0,5,7),true,(11859/125000)⟩, ⟨areaIndex (0,1,7),false,(44547/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 43,[490, 47],⟨areaIndex (2,3,5),true,(141357/200000)⟩⟩, .regular ⟨.polynomial 69,[10, 44, 501],⟨areaIndex (0,1,4),true,(529213/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[494, 20, 42],⟨areaIndex (2,5,9),true,(323671/1000000)⟩⟩, .regular ⟨.polynomial 50,[55, 5, 488],⟨areaIndex (3,5,9),true,(36169/100000)⟩⟩,
   .regular ⟨.polynomial 78,[43, 519, 529, 527, 485],⟨areaIndex (0,2,5),true,(48929/500000)⟩⟩, .regular ⟨.polynomial 52,[6, 520, 530, 523, 486],⟨areaIndex (0,3,5),true,(5909/62500)⟩⟩,
   .regular ⟨.polynomial 71,[531, 55, 43, 518, 23],⟨areaIndex (0,5,9),true,(2127/20000)⟩⟩, .regular ⟨.polynomial 54,[28, 494, 37, 501, 433],⟨areaIndex (1,3,9),true,(156319/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[42, 509, 41, 512, 19],⟨areaIndex (3,4,7),true,(137907/1000000)⟩⟩, .regular ⟨.polynomial 56,[513, 14, 510, 50, 16],⟨areaIndex (1,2,7),true,(17551/125000)⟩⟩,
   .regular ⟨.polynomial 57,[514, 33, 511, 35, 17],⟨areaIndex (1,5,7),true,(12407/50000)⟩⟩, .regular ⟨.polynomial 79,[47, 39, 528, 42, 28],⟨areaIndex (2,3,8),true,(260067/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(260067/1000000)⟩, ⟨areaIndex (1,5,7),true,(12407/50000)⟩, ⟨areaIndex (1,2,7),true,(17551/125000)⟩,
   ⟨areaIndex (3,4,7),true,(137907/1000000)⟩, ⟨areaIndex (1,3,9),true,(156319/1000000)⟩, ⟨areaIndex (0,5,9),true,(2127/20000)⟩,
   ⟨areaIndex (0,3,5),true,(5909/62500)⟩, ⟨areaIndex (0,2,5),true,(48929/500000)⟩, ⟨areaIndex (3,5,9),true,(36169/100000)⟩,
   ⟨areaIndex (2,5,9),true,(323671/1000000)⟩, ⟨areaIndex (0,1,4),true,(529213/1000000)⟩, ⟨areaIndex (2,3,5),true,(141357/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 72,[529, 63, 524, 40, 29],⟨areaIndex (3,5,8),true,(58097/500000)⟩⟩, .regular ⟨.polynomial 58,[33, 530, 39, 14, 44, 7, 493],⟨areaIndex (1,5,8),true,(153347/500000)⟩⟩,
   .regular ⟨.polynomial 59,[19, 531, 500, 14, 504, 532, 52],⟨areaIndex (2,4,8),true,(421/2500)⟩⟩, .regular ⟨.polynomial 14,[527, 7, 500, 16, 8, 43, 487],⟨areaIndex (0,8,9),true,(28751/250000)⟩⟩,
   .regular ⟨.polynomial 15,[58, 516, 506, 14, 52, 517, 491],⟨areaIndex (0,7,8),true,(15719/125000)⟩⟩, .regular ⟨.polynomial 73,[58, 517, 507, 47, 5, 518, 492],⟨areaIndex (3,7,8),true,(10723/100000)⟩⟩,
   .regular ⟨.polynomial 16,[510, 518, 508, 45, 44, 519, 493],⟨areaIndex (5,7,8),true,(25269/200000)⟩⟩, .regular ⟨.polynomial 17,[19, 517, 536, 9, 55, 523, 27],⟨areaIndex (0,1,7),true,(227051/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[16, 10, 17, 524, 514, 9, 448],⟨areaIndex (1,7,9),true,(57311/500000)⟩⟩, .regular ⟨.polynomial 20,[539, 47, 509, 16, 538, 514, 449],⟨areaIndex (0,4,8),true,(3649/31250)⟩⟩,
   .regular ⟨.polynomial 61,[23, 514, 16, 12, 547, 63, 494],⟨areaIndex (0,2,7),true,(51939/500000)⟩⟩, .regular ⟨.polynomial 21,[24, 513, 51, 0, 540, 13, 40],⟨areaIndex (2,3,7),true,(231393/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(231393/1000000)⟩, ⟨areaIndex (0,2,7),true,(51939/500000)⟩, ⟨areaIndex (0,4,8),true,(3649/31250)⟩,
   ⟨areaIndex (1,7,9),true,(57311/500000)⟩, ⟨areaIndex (0,1,7),true,(227051/1000000)⟩, ⟨areaIndex (5,7,8),true,(25269/200000)⟩,
   ⟨areaIndex (3,7,8),true,(10723/100000)⟩, ⟨areaIndex (0,7,8),true,(15719/125000)⟩, ⟨areaIndex (0,8,9),true,(28751/250000)⟩,
   ⟨areaIndex (2,4,8),true,(421/2500)⟩, ⟨areaIndex (1,5,8),true,(153347/500000)⟩, ⟨areaIndex (3,5,8),true,(58097/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 74,[34, 37, 534, 50, 17, 514, 40],⟨areaIndex (5,7,9),true,(114411/1000000)⟩⟩, .regular ⟨.polynomial 75,[34, 41, 56],⟨areaIndex (0,1,2),true,(166277/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[508, 6, 530],⟨areaIndex (0,3,7),false,(545339/1000000)⟩⟩, .regular ⟨.polynomial 66,[7, 537, 6],⟨areaIndex (0,1,9),true,(434673/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 11, 518],⟨areaIndex (0,2,8),true,(32263/100000)⟩⟩, .regular ⟨.polynomial 67,[6, 539, 47],⟨areaIndex (0,2,9),true,(156779/500000)⟩⟩,
   .regular ⟨.polynomial 27,[547, 13, 12],⟨areaIndex (0,3,7),true,(162991/500000)⟩⟩, .regular ⟨.polynomial 29,[9, 14, 517],⟨areaIndex (0,4,7),true,(2097/6250)⟩⟩,
   .regular ⟨.polynomial 30,[22, 533, 37],⟨areaIndex (1,2,4),true,(411923/1000000)⟩⟩, .regular ⟨.polynomial 31,[23, 531, 523],⟨areaIndex (1,2,8),true,(40801/125000)⟩⟩,
   .regular ⟨.polynomial 32,[538, 535, 25],⟨areaIndex (1,3,4),true,(323907/1000000)⟩⟩, .regular ⟨.polynomial 76,[47, 535, 41],⟨areaIndex (1,3,4),false,(273483/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(273483/500000)⟩, ⟨areaIndex (1,3,4),true,(323907/1000000)⟩, ⟨areaIndex (1,2,8),true,(40801/125000)⟩,
   ⟨areaIndex (1,2,4),true,(411923/1000000)⟩, ⟨areaIndex (0,4,7),true,(2097/6250)⟩, ⟨areaIndex (0,3,7),true,(162991/500000)⟩,
   ⟨areaIndex (0,2,9),true,(156779/500000)⟩, ⟨areaIndex (0,2,8),true,(32263/100000)⟩, ⟨areaIndex (0,1,9),true,(434673/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(545339/1000000)⟩, ⟨areaIndex (0,1,2),true,(166277/1000000)⟩, ⟨areaIndex (5,7,9),true,(114411/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 33,[540, 534, 18],⟨areaIndex (1,3,8),true,(29323/100000)⟩⟩, .regular ⟨.polynomial 68,[537, 23, 455],⟨areaIndex (1,4,5),true,(555029/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[530, 528, 19],⟨areaIndex (2,5,8),true,(62469/200000)⟩⟩, .regular ⟨.polynomial 77,[26, 21, 20],⟨areaIndex (3,5,7),true,(349769/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[27, 42, 525],⟨areaIndex (3,5,9),true,(9051/25000)⟩⟩, .regular ⟨.polynomial 36,[459, 527, 22],⟨areaIndex (4,5,7),true,(9367/25000)⟩⟩,
   .regular ⟨.polynomial 36,[45, 528, 23],⟨areaIndex (4,5,8),false,(74759/200000)⟩⟩, .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [10, 7] ⟨areaIndex (1,2,3),true,(599/3125)⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(599/3125)⟩⟩, .regular ⟨.polynomial 39,[44],⟨areaIndex (3,4,5),false,(58643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[528, 550, 15, 26, 16, 552, 540],⟨areaIndex (2,7,9),true,(58351/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[529, 10, 564, 56, 529],⟨areaIndex (0,1,8),false,(11979/25000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(11979/25000)⟩, ⟨areaIndex (2,7,9),true,(58351/500000)⟩, ⟨areaIndex (3,4,5),false,(58643/200000)⟩,
   ⟨areaIndex (1,2,5),true,(599/3125)⟩, ⟨areaIndex (1,2,3),true,(599/3125)⟩, ⟨areaIndex (4,5,8),false,(74759/200000)⟩,
   ⟨areaIndex (4,5,7),true,(9367/25000)⟩, ⟨areaIndex (3,5,9),true,(9051/25000)⟩, ⟨areaIndex (3,5,7),true,(349769/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(62469/200000)⟩, ⟨areaIndex (1,4,5),true,(555029/1000000)⟩, ⟨areaIndex (1,3,8),true,(29323/100000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[530, 11, 565, 57, 22, 528],⟨areaIndex (0,2,8),false,(95719/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[531, 12, 566, 58, 49, 5],⟨areaIndex (2,3,8),true,(260087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[532, 13, 567, 59, 45, 5, 478],⟨areaIndex (2,5,8),false,(224221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[531, 1, 568, 22, 533, 7],⟨areaIndex (1,3,8),false,(88873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[3, 542, 35, 29, 535, 4],⟨areaIndex (0,1,7),false,(445209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[481, 40, 14, 3, 27, 54, 578],⟨areaIndex (0,1,8),true,(160071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[482, 41, 15, 4, 482],⟨areaIndex (2,3,8),false,(478461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[524, 13, 547, 60, 481, 9],⟨areaIndex (3,4,7),false,(271071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[525, 474, 17, 41, 482, 10],⟨areaIndex (3,4,8),false,(3899/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 38, 547, 549, 550, 42],⟨areaIndex (2,4,7),true,(5589/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 39, 548, 550, 552, 17, 60],⟨areaIndex (3,7,9),true,(32241/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[8, 40, 549, 551, 528, 16],⟨areaIndex (4,5,7),false,(148139/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(148139/250000)⟩, ⟨areaIndex (3,7,9),true,(32241/200000)⟩, ⟨areaIndex (2,4,7),true,(5589/31250)⟩,
   ⟨areaIndex (3,4,8),false,(3899/20000)⟩, ⟨areaIndex (3,4,7),false,(271071/1000000)⟩, ⟨areaIndex (2,3,8),false,(478461/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(160071/500000)⟩, ⟨areaIndex (0,1,7),false,(445209/1000000)⟩, ⟨areaIndex (1,3,8),false,(88873/200000)⟩,
   ⟨areaIndex (2,5,8),false,(224221/500000)⟩, ⟨areaIndex (2,3,8),true,(260087/1000000)⟩, ⟨areaIndex (0,2,8),false,(95719/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 41, 546, 478, 547, 19, 1],⟨areaIndex (3,8,9),true,(9569/62500)⟩⟩, .regular ⟨.polynomial 0,[44, 559],⟨areaIndex (0,1,3),true,(362801/500000)⟩⟩,
   .regular ⟨.polynomial 41,[552, 44],⟨areaIndex (0,2,3),true,(17677/25000)⟩⟩, .regular ⟨.polynomial 43,[553, 45],⟨areaIndex (2,3,5),true,(17677/25000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 42, 564],⟨areaIndex (0,1,4),true,(52991/100000)⟩⟩, .regular ⟨.polynomial 48,[557, 18, 40],⟨areaIndex (2,5,9),true,(324113/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[53, 5, 551],⟨areaIndex (3,5,9),true,(181149/500000)⟩⟩, .regular ⟨.polynomial 78,[41, 582, 592, 590, 548],⟨areaIndex (0,2,5),true,(24537/250000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 583, 593, 586, 549],⟨areaIndex (0,3,5),true,(3783/40000)⟩⟩, .regular ⟨.polynomial 71,[594, 53, 41, 581, 21],⟨areaIndex (0,5,9),true,(53343/500000)⟩⟩,
   .regular ⟨.polynomial 54,[26, 557, 35, 564, 496],⟨areaIndex (1,3,9),true,(78349/500000)⟩⟩, .regular ⟨.polynomial 55,[40, 572, 39, 575, 18],⟨areaIndex (3,4,7),true,(138181/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(138181/1000000)⟩, ⟨areaIndex (1,3,9),true,(78349/500000)⟩, ⟨areaIndex (0,5,9),true,(53343/500000)⟩,
   ⟨areaIndex (0,3,5),true,(3783/40000)⟩, ⟨areaIndex (0,2,5),true,(24537/250000)⟩, ⟨areaIndex (3,5,9),true,(181149/500000)⟩,
   ⟨areaIndex (2,5,9),true,(324113/1000000)⟩, ⟨areaIndex (0,1,4),true,(52991/100000)⟩, ⟨areaIndex (2,3,5),true,(17677/25000)⟩,
   ⟨areaIndex (0,2,3),true,(17677/25000)⟩, ⟨areaIndex (0,1,3),true,(362801/500000)⟩, ⟨areaIndex (3,8,9),true,(9569/62500)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 56,[576, 14, 573, 48, 16],⟨areaIndex (1,2,7),true,(70373/500000)⟩⟩, .regular ⟨.polynomial 57,[577, 31, 574, 33, 17],⟨areaIndex (1,5,7),true,(124273/500000)⟩⟩,
   .regular ⟨.polynomial 79,[45, 37, 591, 40, 26],⟨areaIndex (2,3,8),true,(260791/1000000)⟩⟩, .regular ⟨.polynomial 72,[592, 61, 587, 38, 27],⟨areaIndex (3,5,8),true,(116439/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[31, 593, 37, 14, 42, 7, 556],⟨areaIndex (1,5,8),true,(4798/15625)⟩⟩, .regular ⟨.polynomial 59,[19, 594, 563, 14, 567, 595, 50],⟨areaIndex (2,4,8),true,(168709/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[590, 7, 563, 16, 8, 41, 550],⟨areaIndex (0,8,9),true,(57599/500000)⟩⟩, .regular ⟨.polynomial 15,[56, 579, 569, 14, 50, 580, 554],⟨areaIndex (0,7,8),true,(31481/250000)⟩⟩,
   .regular ⟨.polynomial 73,[56, 580, 570, 45, 5, 581, 555],⟨areaIndex (3,7,8),true,(13431/125000)⟩⟩, .regular ⟨.polynomial 16,[573, 581, 571, 43, 42, 582, 556],⟨areaIndex (5,7,8),true,(25289/200000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 580, 599, 9, 53, 586, 27],⟨areaIndex (0,1,7),true,(45501/200000)⟩⟩, .regular ⟨.polynomial 60,[16, 10, 17, 587, 577, 9, 511],⟨areaIndex (1,7,9),true,(57469/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(57469/500000)⟩, ⟨areaIndex (0,1,7),true,(45501/200000)⟩, ⟨areaIndex (5,7,8),true,(25289/200000)⟩,
   ⟨areaIndex (3,7,8),true,(13431/125000)⟩, ⟨areaIndex (0,7,8),true,(31481/250000)⟩, ⟨areaIndex (0,8,9),true,(57599/500000)⟩,
   ⟨areaIndex (2,4,8),true,(168709/1000000)⟩, ⟨areaIndex (1,5,8),true,(4798/15625)⟩, ⟨areaIndex (3,5,8),true,(116439/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(260791/1000000)⟩, ⟨areaIndex (1,5,7),true,(124273/500000)⟩, ⟨areaIndex (1,2,7),true,(70373/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 20,[602, 45, 572, 16, 601, 577, 512],⟨areaIndex (0,4,8),true,(116817/1000000)⟩⟩, .regular ⟨.polynomial 61,[23, 577, 16, 12, 610, 61, 557],⟨areaIndex (0,2,7),true,(103991/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[24, 576, 49, 0, 603, 13, 38],⟨areaIndex (2,3,7),true,(57947/250000)⟩⟩, .regular ⟨.polynomial 75,[33, 38, 53],⟨areaIndex (0,1,2),true,(33591/200000)⟩⟩,
   .regular ⟨.polynomial 66,[5, 598, 4],⟨areaIndex (0,1,9),true,(435443/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 9, 579],⟨areaIndex (0,2,8),true,(64583/200000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 591, 32],⟨areaIndex (1,2,4),true,(206297/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 589, 581],⟨areaIndex (1,2,8),true,(163373/500000)⟩⟩,
   .regular ⟨.polynomial 32,[596, 593, 20],⟨areaIndex (1,3,4),true,(324181/1000000)⟩⟩, .regular ⟨.polynomial 76,[41, 593, 36],⟨areaIndex (1,3,4),false,(109263/200000)⟩⟩,
   .regular ⟨.polynomial 33,[598, 592, 13],⟨areaIndex (1,3,8),true,(36681/125000)⟩⟩, .regular ⟨.polynomial 68,[595, 18, 513],⟨areaIndex (1,4,5),true,(555407/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(555407/1000000)⟩, ⟨areaIndex (1,3,8),true,(36681/125000)⟩, ⟨areaIndex (1,3,4),false,(109263/200000)⟩,
   ⟨areaIndex (1,3,4),true,(324181/1000000)⟩, ⟨areaIndex (1,2,8),true,(163373/500000)⟩, ⟨areaIndex (1,2,4),true,(206297/500000)⟩,
   ⟨areaIndex (0,2,8),true,(64583/200000)⟩, ⟨areaIndex (0,1,9),true,(435443/1000000)⟩, ⟨areaIndex (0,1,2),true,(33591/200000)⟩,
   ⟨areaIndex (2,3,7),true,(57947/250000)⟩, ⟨areaIndex (0,2,7),true,(103991/1000000)⟩, ⟨areaIndex (0,4,8),true,(116817/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 34,[588, 586, 14],⟨areaIndex (2,5,8),true,(62489/200000)⟩⟩, .regular ⟨.polynomial 35,[21, 36, 582],⟨areaIndex (3,5,9),true,(362543/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[516, 584, 16],⟨areaIndex (4,5,7),true,(18739/50000)⟩⟩, .regular ⟨.polynomial 36,[39, 585, 17],⟨areaIndex (4,5,8),false,(373111/1000000)⟩⟩,
   .support 37 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [9, 6] ⟨areaIndex (1,2,3),true,(38451/200000)⟩, .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(38451/200000)⟩⟩,
   .regular ⟨.polynomial 39,[38],⟨areaIndex (3,4,5),false,(7323/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[585, 8, 620, 49, 585],⟨areaIndex (0,1,8),false,(239471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[586, 9, 621, 50, 16, 584],⟨areaIndex (0,2,8),false,(478189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[587, 10, 622, 51, 37, 3, 533],⟨areaIndex (2,5,8),false,(448029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[534, 30, 9, 31, 18, 44, 631],⟨areaIndex (0,1,8),true,(160271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[535, 31, 10, 32, 535],⟨areaIndex (2,3,8),false,(119529/250000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(119529/250000)⟩, ⟨areaIndex (0,1,8),true,(160271/500000)⟩, ⟨areaIndex (2,5,8),false,(448029/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(478189/1000000)⟩, ⟨areaIndex (0,1,8),false,(239471/500000)⟩, ⟨areaIndex (3,4,5),false,(7323/25000)⟩,
   ⟨areaIndex (1,2,5),true,(38451/200000)⟩, ⟨areaIndex (1,2,3),true,(38451/200000)⟩, ⟨areaIndex (4,5,8),false,(373111/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(18739/50000)⟩, ⟨areaIndex (3,5,9),true,(362543/1000000)⟩, ⟨areaIndex (2,5,8),true,(62489/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[577, 9, 600, 50, 534, 5],⟨areaIndex (3,4,7),false,(135503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 27, 599, 601, 602, 31],⟨areaIndex (2,4,7),true,(179077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 28, 600, 602, 604, 12, 49],⟨areaIndex (3,7,9),true,(80713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 29, 601, 603, 580, 11],⟨areaIndex (4,5,7),false,(592149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[0, 30, 598, 530, 599, 14, 1],⟨areaIndex (3,8,9),true,(76641/500000)⟩⟩, .regular ⟨.polynomial 0,[33, 611],⟨areaIndex (0,1,3),true,(362887/500000)⟩⟩,
   .regular ⟨.polynomial 41,[604, 33],⟨areaIndex (0,2,3),true,(353649/500000)⟩⟩, .regular ⟨.polynomial 69,[8, 30, 615],⟨areaIndex (0,1,4),true,(530359/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 631, 641, 634, 597],⟨areaIndex (0,3,5),true,(18919/200000)⟩⟩, .regular ⟨.polynomial 71,[642, 38, 28, 629, 13],⟨areaIndex (0,5,9),true,(53461/500000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 605, 25, 612, 544],⟨areaIndex (1,3,9),true,(39239/250000)⟩⟩, .regular ⟨.polynomial 56,[623, 9, 620, 32, 10],⟨areaIndex (1,2,7),true,(70497/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(70497/500000)⟩, ⟨areaIndex (1,3,9),true,(39239/250000)⟩, ⟨areaIndex (0,5,9),true,(53461/500000)⟩,
   ⟨areaIndex (0,3,5),true,(18919/200000)⟩, ⟨areaIndex (0,1,4),true,(530359/1000000)⟩, ⟨areaIndex (0,2,3),true,(353649/500000)⟩,
   ⟨areaIndex (0,1,3),true,(362887/500000)⟩, ⟨areaIndex (3,8,9),true,(76641/500000)⟩, ⟨areaIndex (4,5,7),false,(592149/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(80713/500000)⟩, ⟨areaIndex (2,4,7),true,(179077/1000000)⟩, ⟨areaIndex (3,4,7),false,(135503/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 79,[30, 25, 637, 28, 16],⟨areaIndex (2,3,8),true,(261297/1000000)⟩⟩, .regular ⟨.polynomial 72,[638, 44, 633, 26, 17],⟨areaIndex (3,5,8),true,(116607/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[634, 3, 607, 8, 4, 27, 594],⟨areaIndex (0,8,9),true,(115333/1000000)⟩⟩, .regular ⟨.polynomial 15,[37, 623, 613, 7, 33, 624, 598],⟨areaIndex (0,7,8),true,(31509/250000)⟩⟩,
   .regular ⟨.polynomial 16,[616, 624, 614, 28, 27, 625, 599],⟨areaIndex (5,7,8),true,(31627/250000)⟩⟩, .regular ⟨.polynomial 17,[10, 623, 642, 5, 35, 629, 17],⟨areaIndex (0,1,7),true,(45563/200000)⟩⟩,
   .regular ⟨.polynomial 61,[12, 618, 9, 6, 651, 39, 598],⟨areaIndex (0,2,7),true,(104071/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 617, 32, 0, 644, 7, 23],⟨areaIndex (2,3,7),true,(232071/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[21, 23, 36],⟨areaIndex (0,1,2),true,(169099/1000000)⟩⟩, .regular ⟨.polynomial 26,[2, 5, 619],⟨areaIndex (0,2,8),true,(323107/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[647, 7, 17],⟨areaIndex (0,3,9),true,(72323/200000)⟩⟩, .regular ⟨.polynomial 30,[11, 632, 21],⟨areaIndex (1,2,4),true,(413071/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(413071/1000000)⟩, ⟨areaIndex (0,3,9),true,(72323/200000)⟩, ⟨areaIndex (0,2,8),true,(323107/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(169099/1000000)⟩, ⟨areaIndex (2,3,7),true,(232071/1000000)⟩, ⟨areaIndex (0,2,7),true,(104071/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(45563/200000)⟩, ⟨areaIndex (5,7,8),true,(31627/250000)⟩, ⟨areaIndex (0,7,8),true,(31509/250000)⟩,
   ⟨areaIndex (0,8,9),true,(115333/1000000)⟩, ⟨areaIndex (3,5,8),true,(116607/1000000)⟩, ⟨areaIndex (2,3,8),true,(261297/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 31,[12, 630, 622],⟨areaIndex (1,2,8),true,(163497/500000)⟩⟩, .regular ⟨.polynomial 34,[625, 623, 8],⟨areaIndex (2,5,8),true,(78127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[562, 12, 0, 13, 5, 20, 659],⟨areaIndex (0,1,8),true,(160403/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(160403/500000)⟩, ⟨areaIndex (2,5,8),true,(78127/250000)⟩, ⟨areaIndex (1,2,8),true,(163497/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(362887/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(45563/200000)⟩,
   ⟨areaIndex (0,1,8),true,(160403/500000)⟩, ⟨areaIndex (0,2,3),true,(353649/500000)⟩, ⟨areaIndex (0,2,8),true,(323107/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(72323/200000)⟩, ⟨areaIndex (1,2,4),true,(413071/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(14127/20000)⟩, ⟨areaIndex (1,2,7),true,(70497/500000)⟩, ⟨areaIndex (1,2,8),true,(163497/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(232071/1000000)⟩, ⟨areaIndex (2,3,8),true,(261297/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(78127/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmmmStage0
