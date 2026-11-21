module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((347/500),(881577/1000000)), ((52973/125000),(907/1000)), ((347/500),(881577/1000000)), ((52973/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((184423/1000000),(328331/500000)), ((31361/200000),(341761/500000)), ((191061/1000000),(144119/200000)), ((18663/50000),(223627/250000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(844145763417/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(72027/125000)⟩, ⟨areaIndex (2,5,9),false,(362268413/500000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩,
   ⟨areaIndex (0,2,8),false,(15385637873/20000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩,
   ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52973/125000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(52973/125000)⟩,
   ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(29800516971/100000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(165392087/500000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (844145763417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72027/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (362268413/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (84536417/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (15385637873/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (318878499293/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (4177914831/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52973/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (52973/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (29800516971/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (165392087/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 1 2 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 7 2 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 7 2 4 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 0 2 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 9 0 1 4 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,4,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,4,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[(2,5,9),(2,5,8)]), ((1023/1000),[(2,5,9)]), ((-1023/1000),[(2,8,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(1,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,2,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 7 2 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 8 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 0 3 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 3 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 1 3 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 4 7 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 4 8 2 3 5 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 8 0 1 2 4

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 0 2 4 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,3,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,4,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (2,4,5,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (0,1,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,2,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 5 0 1 4 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,1,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (2,3,5,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,1,3) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,4,5) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (2,4,5) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 1 7 0 4 5 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 4 0 5 7 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 5 0 1 3 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 5 0 2 4 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 4 8 3 5 7 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 5 7 2 3 4 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 7 8 1 2 4 5

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,2,4,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,4,5,7)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,4,5,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (1,5,7,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 49, 19],⟨areaIndex (0,5,8),false,(589909/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 37, 20],⟨areaIndex (1,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 31, 21],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 53, 60, 56, 17],⟨areaIndex (0,2,5),true,(54147/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 49, 56, 52, 12],⟨areaIndex (0,4,7),true,(27283/200000)⟩⟩, .regular ⟨.polynomial 5,[64, 33, 58, 45, 13],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩,
   .regular ⟨.polynomial 6,[59, 37, 57, 39, 17],⟨areaIndex (2,4,9),true,(108503/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 29, 38, 31, 12],⟨areaIndex (3,5,9),true,(213591/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 27, 57, 45, 15],⟨areaIndex (1,4,8),true,(116623/1000000)⟩⟩, .regular ⟨.polynomial 9,[62, 33, 59, 42, 13],⟨areaIndex (0,3,4),true,(128557/500000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 29, 59, 40, 17],⟨areaIndex (2,4,8),true,(41591/250000)⟩⟩, .regular ⟨.polynomial 11,[41, 33, 4, 35, 16],⟨areaIndex (4,5,9),true,(6197/20000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(6197/20000)⟩, ⟨areaIndex (2,4,8),true,(41591/250000)⟩, ⟨areaIndex (0,3,4),true,(128557/500000)⟩,
   ⟨areaIndex (1,4,8),true,(116623/1000000)⟩, ⟨areaIndex (3,5,9),true,(213591/1000000)⟩, ⟨areaIndex (2,4,9),true,(108503/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (0,4,7),true,(27283/200000)⟩, ⟨areaIndex (0,2,5),true,(54147/500000)⟩,
   ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(509577/1000000)⟩, ⟨areaIndex (0,5,8),false,(589909/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 36, 62, 44, 16],⟨areaIndex (0,3,5),true,(168391/1000000)⟩⟩, .regular ⟨.polynomial 13,[56, 33, 50, 40, 17],⟨areaIndex (1,5,7),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 33, 63, 50, 12],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 15,[57, 64, 50, 68, 56, 10, 29],⟨areaIndex (2,7,8),true,(4111/40000)⟩⟩,
   .regular ⟨.polynomial 16,[49, 61, 38, 68, 47, 11, 19],⟨areaIndex (0,3,7),true,(21143/200000)⟩⟩, .regular ⟨.polynomial 17,[47, 62, 5, 69, 10, 64, 19],⟨areaIndex (0,4,7),true,(142779/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 53, 7, 74, 67, 60, 27],⟨areaIndex (1,4,7),true,(57627/500000)⟩⟩, .regular ⟨.polynomial 19,[52, 5, 43, 61, 51, 0, 23],⟨areaIndex (1,3,7),true,(1541/15625)⟩⟩,
   .regular ⟨.polynomial 20,[38, 63, 55, 50, 11, 47, 17],⟨areaIndex (1,4,7),true,(7551/62500)⟩⟩, .regular ⟨.polynomial 21,[43, 47, 14, 42, 52, 40, 26],⟨areaIndex (5,8,9),true,(29207/200000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 67, 72, 56, 79, 39, 36],⟨areaIndex (5,7,9),true,(23729/200000)⟩⟩, .regular ⟨.polynomial 23,[79, 6, 3],⟨areaIndex (0,1,3),true,(297339/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(297339/1000000)⟩, ⟨areaIndex (5,7,9),true,(23729/200000)⟩, ⟨areaIndex (5,8,9),true,(29207/200000)⟩,
   ⟨areaIndex (1,4,7),true,(7551/62500)⟩, ⟨areaIndex (1,3,7),true,(1541/15625)⟩, ⟨areaIndex (1,4,7),true,(57627/500000)⟩,
   ⟨areaIndex (0,4,7),true,(142779/1000000)⟩, ⟨areaIndex (0,3,7),true,(21143/200000)⟩, ⟨areaIndex (2,7,8),true,(4111/40000)⟩,
   ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (1,5,7),true,(25661/250000)⟩, ⟨areaIndex (0,3,5),true,(168391/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[80, 6, 3],⟨areaIndex (0,1,4),true,(71319/200000)⟩⟩, .regular ⟨.polynomial 25,[74, 10, 44],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 15, 45],⟨areaIndex (2,5,8),false,(622213/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 11, 42],⟨areaIndex (2,5,8),true,(11551/40000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 53, 5],⟨areaIndex (2,5,9),true,(60929/200000)⟩⟩, .regular ⟨.polynomial 29,[48, 45, 7],⟨areaIndex (4,5,9),true,(66407/200000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,5,8), areaIndex (2,8,9), (1023/1000)⟩ [1, 3] ⟨areaIndex (2,8,9),true,(14919/125000)⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[56],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[45, 68, 79, 89, 86, 27, 22],⟨areaIndex (2,4,7),true,(101061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[46, 69, 80, 90, 85, 74, 3],⟨areaIndex (2,7,9),true,(24793/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[43, 0, 80, 87, 25, 68, 57],⟨areaIndex (3,4,7),true,(63289/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(63289/500000)⟩, ⟨areaIndex (2,7,9),true,(24793/200000)⟩, ⟨areaIndex (2,4,7),true,(101061/500000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (2,8,9),true,(14919/125000)⟩,
   ⟨areaIndex (4,5,9),true,(66407/200000)⟩, ⟨areaIndex (2,5,9),true,(60929/200000)⟩, ⟨areaIndex (2,5,8),true,(11551/40000)⟩,
   ⟨areaIndex (2,5,8),false,(622213/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (0,1,4),true,(71319/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[44, 1, 81, 88, 23, 68, 28],⟨areaIndex (3,5,7),true,(104863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[45, 2, 82, 89, 11, 67, 7],⟨areaIndex (4,5,7),true,(43721/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[46, 3, 83, 90, 87, 27, 54],⟨areaIndex (4,7,8),true,(6443/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[47, 4, 84, 91, 24, 11, 17],⟨areaIndex (5,7,8),true,(133621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[47, 59, 25, 89, 16, 79, 78],⟨areaIndex (1,3,8),true,(98547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,5, false⟩,[48, 60, 26, 90, 98, 47],⟨areaIndex (1,5,8),false,(6591/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[49, 61, 27, 91, 96, 75, 74],⟨areaIndex (2,3,8),true,(45119/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[50, 62, 28, 92, 94, 36, 14],⟨areaIndex (2,8,9),true,(2382/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[51, 63, 29, 93, 27, 8, 7],⟨areaIndex (3,7,8),true,(120919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 5, 80, 31, 89, 77, 2],⟨areaIndex (2,3,7),true,(153297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[4, 6, 81, 32, 86, 17, 2],⟨areaIndex (2,7,9),true,(132121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[51, 9, 74, 13, 106, 22, 104],⟨areaIndex (0,1,7),true,(120807/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(120807/1000000)⟩, ⟨areaIndex (2,7,9),true,(132121/1000000)⟩, ⟨areaIndex (2,3,7),true,(153297/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(120919/1000000)⟩, ⟨areaIndex (2,8,9),true,(2382/15625)⟩, ⟨areaIndex (2,3,8),true,(45119/250000)⟩,
   ⟨areaIndex (1,5,8),false,(6591/10000)⟩, ⟨areaIndex (1,3,8),true,(98547/500000)⟩, ⟨areaIndex (5,7,8),true,(133621/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6443/62500)⟩, ⟨areaIndex (4,5,7),true,(43721/125000)⟩, ⟨areaIndex (3,5,7),true,(104863/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[52, 10, 75, 14, 101, 16],⟨areaIndex (0,2,7),true,(27841/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[53, 11, 76, 15, 92, 86],⟨areaIndex (1,5,7),true,(110109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[54, 12, 77, 16, 54],⟨areaIndex (4,5,7),false,(117291/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[55, 70, 23, 40, 19, 25],⟨areaIndex (0,5,8),true,(2493/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[54, 29, 5, 79, 85, 76, 74],⟨areaIndex (3,4,7),true,(3277/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[54, 72, 74, 76, 107, 106, 21],⟨areaIndex (0,2,8),true,(180161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 14, 15, 73, 91, 33],⟨areaIndex (1,4,8),true,(141151/1000000)⟩⟩, .regular ⟨.polynomial 33,[90, 16],⟨areaIndex (1,4,5),true,(351469/500000)⟩⟩,
   .regular ⟨.polynomial 34,[40, 17],⟨areaIndex (2,4,5),true,(712713/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 102, 10],⟨areaIndex (0,2,9),true,(182163/500000)⟩⟩,
   .regular ⟨.polynomial 0,[107, 6, 77],⟨areaIndex (0,4,5),true,(6213/20000)⟩⟩, .regular ⟨.polynomial 1,[65, 4, 78],⟨areaIndex (1,5,8),false,(323713/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(323713/500000)⟩, ⟨areaIndex (0,4,5),true,(6213/20000)⟩, ⟨areaIndex (0,2,9),true,(182163/500000)⟩,
   ⟨areaIndex (2,4,5),true,(712713/1000000)⟩, ⟨areaIndex (1,4,5),true,(351469/500000)⟩, ⟨areaIndex (1,4,8),true,(141151/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(180161/500000)⟩, ⟨areaIndex (3,4,7),true,(3277/25000)⟩, ⟨areaIndex (0,5,8),true,(2493/20000)⟩,
   ⟨areaIndex (4,5,7),false,(117291/200000)⟩, ⟨areaIndex (1,5,7),true,(110109/1000000)⟩, ⟨areaIndex (0,2,7),true,(27841/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[14, 87, 23],⟨areaIndex (2,3,5),true,(456023/1000000)⟩⟩, .regular ⟨.polynomial 37,[88, 45, 21],⟨areaIndex (2,5,8),true,(82349/250000)⟩⟩,
   .regular ⟨.polynomial 38,[89, 15, 39],⟨areaIndex (2,5,9),true,(171883/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 98, 8, 13, 3],⟨areaIndex (1,4,7),true,(124979/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[123, 7, 32, 58, 74],⟨areaIndex (1,2,5),true,(110521/1000000)⟩⟩, .regular ⟨.polynomial 41,[75, 32, 33, 98, 8],⟨areaIndex (0,2,3),false,(422001/500000)⟩⟩,
   .regular ⟨.polynomial 6,[119, 97, 8, 99, 0],⟨areaIndex (2,4,9),true,(12759/100000)⟩⟩, .regular ⟨.polynomial 42,[2, 0, 107, 10, 69],⟨areaIndex (1,2,4),true,(3467/31250)⟩⟩,
   .regular ⟨.polynomial 43,[101, 5, 99, 11, 35],⟨areaIndex (2,4,9),true,(74197/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 91, 100, 93, 74],⟨areaIndex (3,5,9),true,(223389/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[123, 94, 11, 103, 74],⟨areaIndex (0,3,4),true,(52273/200000)⟩⟩, .regular ⟨.polynomial 10,[124, 90, 120, 14, 78],⟨areaIndex (2,4,8),true,(168607/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(168607/1000000)⟩, ⟨areaIndex (0,3,4),true,(52273/200000)⟩, ⟨areaIndex (3,5,9),true,(223389/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(74197/500000)⟩, ⟨areaIndex (1,2,4),true,(3467/31250)⟩, ⟨areaIndex (2,4,9),true,(12759/100000)⟩,
   ⟨areaIndex (0,2,3),false,(422001/500000)⟩, ⟨areaIndex (1,2,5),true,(110521/1000000)⟩, ⟨areaIndex (1,4,7),true,(124979/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(171883/500000)⟩, ⟨areaIndex (2,5,8),true,(82349/250000)⟩, ⟨areaIndex (2,3,5),true,(456023/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[16, 33, 8, 91, 21],⟨areaIndex (1,4,8),true,(71691/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 95, 4, 97, 73],⟨areaIndex (2,3,4),true,(25513/200000)⟩⟩,
   .regular ⟨.polynomial 12,[42, 98, 15, 13, 78],⟨areaIndex (0,3,5),true,(251787/1000000)⟩⟩, .regular ⟨.polynomial 45,[43, 37, 16, 102, 79],⟨areaIndex (0,5,7),true,(146971/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[44, 95, 17, 14, 80],⟨areaIndex (0,5,8),true,(146437/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 39, 21, 104, 81],⟨areaIndex (1,5,7),true,(29501/250000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 2, 102, 29, 21, 61, 45],⟨areaIndex (0,4,7),true,(18437/100000)⟩⟩, .regular ⟨.polynomial 16,[5, 124, 101, 30, 110, 0, 82],⟨areaIndex (0,3,7),true,(137111/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 3, 104, 26, 19, 129, 84],⟨areaIndex (0,3,8),true,(18333/100000)⟩⟩, .regular ⟨.polynomial 49,[10, 108, 28, 49, 1, 24, 48],⟨areaIndex (0,4,7),true,(221577/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[2, 20, 37, 50, 1, 109, 49],⟨areaIndex (0,7,8),true,(841/6250)⟩⟩, .regular ⟨.polynomial 51,[38, 18, 118, 22, 42, 110, 56],⟨areaIndex (1,3,7),true,(119097/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(119097/1000000)⟩, ⟨areaIndex (0,7,8),true,(841/6250)⟩, ⟨areaIndex (0,4,7),true,(221577/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(18333/100000)⟩, ⟨areaIndex (0,3,7),true,(137111/1000000)⟩, ⟨areaIndex (0,4,7),true,(18437/100000)⟩,
   ⟨areaIndex (1,5,7),true,(29501/250000)⟩, ⟨areaIndex (0,5,8),true,(146437/1000000)⟩, ⟨areaIndex (0,5,7),true,(146971/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(251787/1000000)⟩, ⟨areaIndex (2,3,4),true,(25513/200000)⟩, ⟨areaIndex (1,4,8),true,(71691/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[45, 19, 119, 27, 11, 111, 57],⟨areaIndex (1,4,7),true,(36567/250000)⟩⟩, .regular ⟨.polynomial 52,[15, 51, 22, 32, 116, 47, 52],⟨areaIndex (4,7,9),true,(170237/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 14, 23, 109, 117, 105, 53],⟨areaIndex (4,8,9),true,(108577/1000000)⟩⟩, .regular ⟨.polynomial 21,[109, 25, 18, 108, 118, 106, 92],⟨areaIndex (5,8,9),true,(6939/40000)⟩⟩,
   .regular ⟨.polynomial 54,[147, 49, 20, 5, 141, 123, 102],⟨areaIndex (2,7,8),true,(106581/1000000)⟩⟩, .regular ⟨.polynomial 55,[32, 134, 30, 42, 57, 3, 99],⟨areaIndex (5,7,9),true,(7093/40000)⟩⟩,
   .regular ⟨.polynomial 23,[42, 10, 6],⟨areaIndex (0,1,3),true,(75403/200000)⟩⟩, .regular ⟨.polynomial 24,[43, 9, 6],⟨areaIndex (0,1,4),true,(122163/250000)⟩⟩,
   .regular ⟨.polynomial 56,[43, 12, 46],⟨areaIndex (0,2,3),true,(429613/1000000)⟩⟩, .regular ⟨.polynomial 25,[142, 16, 112],⟨areaIndex (0,4,5),true,(332437/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 16, 57],⟨areaIndex (1,3,5),true,(446827/1000000)⟩⟩, .regular ⟨.polynomial 58,[101, 22, 114],⟨areaIndex (1,5,8),false,(129039/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(129039/200000)⟩, ⟨areaIndex (1,3,5),true,(446827/1000000)⟩, ⟨areaIndex (0,4,5),true,(332437/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(429613/1000000)⟩, ⟨areaIndex (0,1,4),true,(122163/250000)⟩, ⟨areaIndex (0,1,3),true,(75403/200000)⟩,
   ⟨areaIndex (5,7,9),true,(7093/40000)⟩, ⟨areaIndex (2,7,8),true,(106581/1000000)⟩, ⟨areaIndex (5,8,9),true,(6939/40000)⟩,
   ⟨areaIndex (4,8,9),true,(108577/1000000)⟩, ⟨areaIndex (4,7,9),true,(170237/1000000)⟩, ⟨areaIndex (1,4,7),true,(36567/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[100, 99, 33],⟨areaIndex (4,5,9),false,(843811/1000000)⟩⟩, .regular ⟨.polynomial 27,[124, 8, 57],⟨areaIndex (2,5,8),true,(166601/500000)⟩⟩,
   .regular ⟨.polynomial 28,[125, 51, 8],⟨areaIndex (2,5,9),true,(201223/500000)⟩⟩, .regular ⟨.polynomial 29,[118, 12, 11],⟨areaIndex (4,5,9),true,(93763/250000)⟩⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (0,2,5),true,(332437/1000000)⟩⟩, .regular ⟨.polynomial 32,[40],⟨areaIndex (3,4,5),false,(543977/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[28],⟨areaIndex (2,4,5),false,(174487/200000)⟩⟩, .regular ⟨.polynomial 60,[46],⟨areaIndex (2,3,4),false,(287287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[118, 19, 22, 56, 46, 144, 35],⟨areaIndex (2,7,9),true,(18563/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[113, 0, 150, 56, 34, 31, 127],⟨areaIndex (3,4,7),true,(134723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[114, 1, 151, 57, 31, 45, 36],⟨areaIndex (3,5,7),true,(52323/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[115, 2, 152, 58, 13, 50, 7],⟨areaIndex (4,5,7),true,(196751/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(196751/500000)⟩, ⟨areaIndex (3,5,7),true,(52323/200000)⟩, ⟨areaIndex (3,4,7),true,(134723/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(18563/125000)⟩, ⟨areaIndex (2,3,4),false,(287287/1000000)⟩, ⟨areaIndex (2,4,5),false,(174487/200000)⟩,
   ⟨areaIndex (3,4,5),false,(543977/1000000)⟩, ⟨areaIndex (0,2,5),true,(332437/1000000)⟩, ⟨areaIndex (4,5,9),true,(93763/250000)⟩,
   ⟨areaIndex (2,5,9),true,(201223/500000)⟩, ⟨areaIndex (2,5,8),true,(166601/500000)⟩, ⟨areaIndex (4,5,9),false,(843811/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[116, 3, 153, 59, 157, 36, 21],⟨areaIndex (4,7,8),true,(106603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[117, 4, 154, 60, 32, 11, 21],⟨areaIndex (5,7,8),true,(35537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[117, 129, 33, 159, 19, 149, 15],⟨areaIndex (1,3,8),true,(104703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[118, 130, 34, 160, 18, 37, 50],⟨areaIndex (2,3,8),true,(203137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[119, 131, 35, 161, 54, 43, 13],⟨areaIndex (2,8,9),true,(102363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[120, 132, 36, 162, 33, 7, 6],⟨areaIndex (3,7,8),true,(75109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[120, 6, 36, 29, 120],⟨areaIndex (1,5,7),false,(341807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[19, 5, 150, 37, 128, 114],⟨areaIndex (0,5,7),false,(485393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 6, 151, 38, 160, 55, 4],⟨areaIndex (2,3,7),true,(16547/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[21, 7, 152, 39, 49, 60, 45],⟨areaIndex (2,4,7),true,(20823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[22, 8, 153, 40, 158, 19, 5],⟨areaIndex (2,7,9),true,(79019/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[16, 11, 146, 1, 178, 27, 176],⟨areaIndex (0,1,7),true,(5407/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(5407/40000)⟩, ⟨areaIndex (2,7,9),true,(79019/500000)⟩, ⟨areaIndex (2,4,7),true,(20823/100000)⟩,
   ⟨areaIndex (2,3,7),true,(16547/100000)⟩, ⟨areaIndex (0,5,7),false,(485393/1000000)⟩, ⟨areaIndex (1,5,7),false,(341807/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(75109/500000)⟩, ⟨areaIndex (2,8,9),true,(102363/500000)⟩, ⟨areaIndex (2,3,8),true,(203137/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(104703/500000)⟩, ⟨areaIndex (5,7,8),true,(35537/200000)⟩, ⟨areaIndex (4,7,8),true,(106603/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[17, 12, 147, 2, 173, 19],⟨areaIndex (0,2,7),true,(38331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[18, 13, 148, 3, 20, 27],⟨areaIndex (0,5,7),true,(185379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[19, 14, 149, 4, 19],⟨areaIndex (2,4,7),false,(385933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[20, 15, 150, 5, 20],⟨areaIndex (4,5,7),false,(114241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[21, 143, 26, 52, 23, 30],⟨areaIndex (0,5,8),true,(81201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[22, 144, 27, 53, 22],⟨areaIndex (2,5,8),false,(152707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[128, 36, 7, 153, 52, 150, 148],⟨areaIndex (3,4,7),true,(14203/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[25, 146, 148, 150, 47, 45, 5],⟨areaIndex (0,7,8),true,(159803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[4, 18, 19, 147, 135, 12],⟨areaIndex (0,5,8),false,(583803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 19, 20, 148, 61, 64, 171],⟨areaIndex (1,2,8),true,(101851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[6, 20, 21, 149, 136, 15],⟨areaIndex (1,5,8),false,(39323/62500)⟩⟩, .regular ⟨.polynomial 33,[166, 22],⟨areaIndex (1,4,5),true,(706453/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(706453/1000000)⟩, ⟨areaIndex (1,5,8),false,(39323/62500)⟩, ⟨areaIndex (1,2,8),true,(101851/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(583803/1000000)⟩, ⟨areaIndex (0,7,8),true,(159803/1000000)⟩, ⟨areaIndex (3,4,7),true,(14203/100000)⟩,
   ⟨areaIndex (2,5,8),false,(152707/250000)⟩, ⟨areaIndex (0,5,8),true,(81201/500000)⟩, ⟨areaIndex (4,5,7),false,(114241/200000)⟩,
   ⟨areaIndex (2,4,7),false,(385933/1000000)⟩, ⟨areaIndex (0,5,7),true,(185379/1000000)⟩, ⟨areaIndex (0,2,7),true,(38331/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[43, 23],⟨areaIndex (2,4,5),true,(360017/500000)⟩⟩, .regular ⟨.polynomial 61,[13, 51, 48],⟨areaIndex (0,1,4),true,(25151/50000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 6, 45],⟨areaIndex (0,2,8),true,(104927/250000)⟩⟩, .regular ⟨.polynomial 35,[14, 180, 16],⟨areaIndex (0,2,9),true,(202181/500000)⟩⟩,
   .regular ⟨.polynomial 0,[185, 11, 155],⟨areaIndex (0,4,5),true,(174201/500000)⟩⟩, .regular ⟨.polynomial 36,[20, 164, 30],⟨areaIndex (2,3,5),true,(104017/200000)⟩⟩,
   .regular ⟨.polynomial 37,[165, 49, 28],⟨areaIndex (2,5,8),true,(188633/500000)⟩⟩, .regular ⟨.polynomial 38,[166, 20, 49],⟨areaIndex (2,5,9),true,(428363/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[199, 7, 39, 72, 150],⟨areaIndex (1,2,5),true,(58897/500000)⟩⟩, .regular ⟨.polynomial 42,[0, 72, 181, 8, 143],⟨areaIndex (1,2,4),true,(116547/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[68, 2, 173, 9, 109],⟨areaIndex (2,4,9),true,(21083/125000)⟩⟩, .regular ⟨.polynomial 43,[110, 146, 69, 3, 10],⟨areaIndex (2,3,9),false,(5763/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(5763/25000)⟩, ⟨areaIndex (2,4,9),true,(21083/125000)⟩, ⟨areaIndex (1,2,4),true,(116547/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(58897/500000)⟩, ⟨areaIndex (2,5,9),true,(428363/1000000)⟩, ⟨areaIndex (2,5,8),true,(188633/500000)⟩,
   ⟨areaIndex (2,3,5),true,(104017/200000)⟩, ⟨areaIndex (0,4,5),true,(174201/500000)⟩, ⟨areaIndex (0,2,9),true,(202181/500000)⟩,
   ⟨areaIndex (0,2,8),true,(104927/250000)⟩, ⟨areaIndex (0,1,4),true,(25151/50000)⟩, ⟨areaIndex (2,4,5),true,(360017/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[6, 166, 175, 168, 40],⟨areaIndex (3,5,9),true,(129339/500000)⟩⟩, .regular ⟨.polynomial 9,[198, 169, 8, 71, 42],⟨areaIndex (0,3,4),true,(272879/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[199, 165, 195, 13, 153],⟨areaIndex (2,4,8),true,(33897/200000)⟩⟩, .regular ⟨.polynomial 44,[15, 38, 62, 166, 23],⟨areaIndex (1,4,8),true,(77829/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 170, 5, 172, 51],⟨areaIndex (2,3,4),true,(1081/8000)⟩⟩, .regular ⟨.polynomial 12,[48, 173, 12, 11, 46],⟨areaIndex (0,3,5),true,(78501/250000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 42, 13, 177, 47],⟨areaIndex (0,5,7),true,(4677/25000)⟩⟩, .regular ⟨.polynomial 46,[50, 170, 14, 12, 48],⟨areaIndex (0,5,8),true,(11631/62500)⟩⟩,
   .regular ⟨.polynomial 63,[19, 7, 12, 176, 119],⟨areaIndex (4,5,9),true,(424091/1000000)⟩⟩, .regular ⟨.polynomial 64,[195, 45, 68, 180, 30],⟨areaIndex (1,5,7),true,(13007/100000)⟩⟩,
   .regular ⟨.polynomial 65,[185, 1, 14, 176, 157],⟨areaIndex (3,5,9),true,(259079/1000000)⟩⟩, .regular ⟨.polynomial 15,[197, 204, 190, 208, 25, 73, 169],⟨areaIndex (2,7,8),true,(114601/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(114601/1000000)⟩, ⟨areaIndex (3,5,9),true,(259079/1000000)⟩, ⟨areaIndex (1,5,7),true,(13007/100000)⟩,
   ⟨areaIndex (4,5,9),true,(424091/1000000)⟩, ⟨areaIndex (0,5,8),true,(11631/62500)⟩, ⟨areaIndex (0,5,7),true,(4677/25000)⟩,
   ⟨areaIndex (0,3,5),true,(78501/250000)⟩, ⟨areaIndex (2,3,4),true,(1081/8000)⟩, ⟨areaIndex (1,4,8),true,(77829/500000)⟩,
   ⟨areaIndex (2,4,8),true,(33897/200000)⟩, ⟨areaIndex (0,3,4),true,(272879/1000000)⟩, ⟨areaIndex (3,5,9),true,(129339/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[7, 5, 180, 35, 23, 76, 123],⟨areaIndex (0,4,7),true,(231319/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 202, 179, 36, 188, 0, 160],⟨areaIndex (0,3,7),true,(9873/62500)⟩⟩,
   .regular ⟨.polynomial 48,[9, 6, 182, 23, 20, 207, 55],⟨areaIndex (0,3,8),true,(218483/1000000)⟩⟩, .regular ⟨.polynomial 66,[25, 186, 74, 58, 2, 18, 56],⟨areaIndex (0,1,7),true,(140587/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 187, 33, 59, 2, 27, 127],⟨areaIndex (0,4,7),true,(258441/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 22, 47, 60, 2, 188, 128],⟨areaIndex (0,7,8),true,(180101/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 21, 197, 24, 51, 189, 36],⟨areaIndex (1,3,7),true,(28007/200000)⟩⟩, .regular ⟨.polynomial 20,[54, 22, 198, 30, 15, 190, 37],⟨areaIndex (1,4,7),true,(153883/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 46, 24, 37, 195, 56, 131],⟨areaIndex (4,7,9),true,(52491/250000)⟩⟩, .regular ⟨.polynomial 53,[10, 18, 25, 188, 196, 184, 132],⟨areaIndex (4,8,9),true,(2563/20000)⟩⟩,
   .regular ⟨.polynomial 21,[188, 27, 23, 187, 197, 185, 62],⟨areaIndex (5,8,9),true,(206833/1000000)⟩⟩, .regular ⟨.polynomial 55,[34, 212, 30, 48, 66, 2, 177],⟨areaIndex (5,7,9),true,(217591/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(217591/1000000)⟩, ⟨areaIndex (5,8,9),true,(206833/1000000)⟩, ⟨areaIndex (4,8,9),true,(2563/20000)⟩,
   ⟨areaIndex (4,7,9),true,(52491/250000)⟩, ⟨areaIndex (1,4,7),true,(153883/1000000)⟩, ⟨areaIndex (1,3,7),true,(28007/200000)⟩,
   ⟨areaIndex (0,7,8),true,(180101/1000000)⟩, ⟨areaIndex (0,4,7),true,(258441/1000000)⟩, ⟨areaIndex (0,1,7),true,(140587/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(218483/1000000)⟩, ⟨areaIndex (0,3,7),true,(9873/62500)⟩, ⟨areaIndex (0,4,7),true,(231319/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 67,[8, 6, 203],⟨areaIndex (0,1,8),true,(51711/125000)⟩⟩, .regular ⟨.polynomial 56,[48, 11, 52],⟨areaIndex (0,2,3),true,(238381/500000)⟩⟩,
   .regular ⟨.polynomial 25,[219, 18, 189],⟨areaIndex (0,4,5),true,(5814/15625)⟩⟩, .regular ⟨.polynomial 68,[138, 27, 16],⟨areaIndex (2,5,9),false,(692441/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[139, 28, 32],⟨areaIndex (3,5,9),false,(523157/1000000)⟩⟩, .regular ⟨.polynomial 59,[70, 176, 33],⟨areaIndex (4,5,9),false,(93759/125000)⟩⟩,
   .regular ⟨.polynomial 27,[201, 18, 64],⟨areaIndex (2,5,8),true,(192643/500000)⟩⟩, .regular ⟨.polynomial 28,[202, 56, 7],⟨areaIndex (2,5,9),true,(468629/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[195, 10, 9],⟨areaIndex (4,5,9),true,(427983/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (0,2,5),true,(5814/15625)⟩⟩,
   .regular ⟨.polynomial 32,[40],⟨areaIndex (3,4,5),false,(95983/200000)⟩⟩, .regular ⟨.polynomial 60,[30],⟨areaIndex (2,4,5),false,(6919/8000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(6919/8000)⟩, ⟨areaIndex (3,4,5),false,(95983/200000)⟩, ⟨areaIndex (0,2,5),true,(5814/15625)⟩,
   ⟨areaIndex (4,5,9),true,(427983/1000000)⟩, ⟨areaIndex (2,5,9),true,(468629/1000000)⟩, ⟨areaIndex (2,5,8),true,(192643/500000)⟩,
   ⟨areaIndex (4,5,9),false,(93759/125000)⟩, ⟨areaIndex (3,5,9),false,(523157/1000000)⟩, ⟨areaIndex (2,5,9),false,(692441/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(5814/15625)⟩, ⟨areaIndex (0,2,3),true,(238381/500000)⟩, ⟨areaIndex (0,1,8),true,(51711/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 60,[47],⟨areaIndex (2,3,4),false,(139983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[195, 17, 20, 21, 45, 221, 38],⟨areaIndex (2,7,9),true,(163071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[190, 0, 227, 61, 32, 44, 27],⟨areaIndex (3,5,7),true,(154107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[191, 1, 228, 62, 12, 50, 6],⟨areaIndex (4,5,7),true,(108153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[192, 2, 229, 63, 233, 37, 18],⟨areaIndex (4,7,8),true,(55743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[193, 3, 230, 64, 33, 10, 18],⟨areaIndex (5,7,8),true,(54547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[193, 205, 34, 235, 16, 37, 48],⟨areaIndex (2,3,8),true,(111107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[194, 206, 35, 236, 51, 44, 11],⟨areaIndex (2,8,9),true,(58217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[57, 2, 223, 34, 201, 59],⟨areaIndex (0,5,7),false,(47509/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[58, 3, 224, 35, 233, 51, 2],⟨areaIndex (2,3,7),true,(91421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[59, 4, 225, 36, 48, 57, 43],⟨areaIndex (2,4,7),true,(43339/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[60, 5, 226, 37, 231, 15, 3],⟨areaIndex (2,7,9),true,(88719/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(88719/500000)⟩, ⟨areaIndex (2,4,7),true,(43339/200000)⟩, ⟨areaIndex (2,3,7),true,(91421/500000)⟩,
   ⟨areaIndex (0,5,7),false,(47509/100000)⟩, ⟨areaIndex (2,8,9),true,(58217/250000)⟩, ⟨areaIndex (2,3,8),true,(111107/500000)⟩,
   ⟨areaIndex (5,7,8),true,(54547/250000)⟩, ⟨areaIndex (4,7,8),true,(55743/500000)⟩, ⟨areaIndex (4,5,7),true,(108153/250000)⟩,
   ⟨areaIndex (3,5,7),true,(154107/500000)⟩, ⟨areaIndex (2,7,9),true,(163071/1000000)⟩, ⟨areaIndex (2,3,4),false,(139983/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[12, 8, 219, 1, 245, 14],⟨areaIndex (0,2,7),true,(83927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[13, 9, 220, 2, 15, 22],⟨areaIndex (0,5,7),true,(113067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[14, 10, 221, 3, 52, 200],⟨areaIndex (1,4,7),false,(143759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[15, 11, 222, 4, 54, 63],⟨areaIndex (1,5,7),true,(26977/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[16, 12, 223, 5, 16],⟨areaIndex (2,4,7),false,(339263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,5, false⟩,[17, 13, 224, 6, 17],⟨areaIndex (2,5,7),false,(13473/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 14, 225, 7, 165, 222],⟨areaIndex (3,5,7),false,(432823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 15, 226, 8, 230, 221, 44],⟨areaIndex (3,7,9),true,(134611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[20, 16, 227, 9, 20],⟨areaIndex (4,5,7),false,(27759/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[21, 220, 26, 54, 23, 30],⟨areaIndex (0,5,8),true,(205773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[22, 221, 27, 55, 22],⟨areaIndex (2,5,8),false,(60239/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 17, 47, 230, 262, 260, 34],⟨areaIndex (0,1,7),true,(142509/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(142509/1000000)⟩, ⟨areaIndex (2,5,8),false,(60239/100000)⟩, ⟨areaIndex (0,5,8),true,(205773/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(27759/50000)⟩, ⟨areaIndex (3,7,9),true,(134611/1000000)⟩, ⟨areaIndex (3,5,7),false,(432823/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(13473/62500)⟩, ⟨areaIndex (2,4,7),false,(339263/1000000)⟩, ⟨areaIndex (1,5,7),true,(26977/200000)⟩,
   ⟨areaIndex (1,4,7),false,(143759/500000)⟩, ⟨areaIndex (0,5,7),true,(113067/500000)⟩, ⟨areaIndex (0,2,7),true,(83927/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[32, 36, 12, 231, 55, 228, 226],⟨areaIndex (3,4,7),true,(153899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[26, 224, 226, 228, 47, 44, 11],⟨areaIndex (0,7,8),true,(190647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, false⟩,[5, 20, 21, 225, 26, 8],⟨areaIndex (2,5,8),false,(18201/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,7, false⟩,[6, 21, 22, 226, 10, 234],⟨areaIndex (2,7,8),false,(195629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,7, true⟩,[7, 22, 23, 227, 7],⟨areaIndex (5,7,8),false,(175347/500000)⟩⟩, .regular ⟨.polynomial 69,[5, 51, 46],⟨areaIndex (0,1,3),true,(6883/15625)⟩⟩,
   .regular ⟨.polynomial 35,[17, 255, 18],⟨areaIndex (0,2,9),true,(109573/250000)⟩⟩, .regular ⟨.polynomial 0,[260, 9, 230],⟨areaIndex (0,4,5),true,(391773/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[48, 16, 28],⟨areaIndex (1,4,5),true,(36069/50000)⟩⟩, .regular ⟨.polynomial 36,[23, 240, 30],⟨areaIndex (2,3,5),true,(73007/125000)⟩⟩,
   .regular ⟨.polynomial 71,[23, 241, 30],⟨areaIndex (2,4,5),true,(742307/1000000)⟩⟩, .regular ⟨.polynomial 37,[242, 59, 29],⟨areaIndex (2,5,8),true,(425789/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(425789/1000000)⟩, ⟨areaIndex (2,4,5),true,(742307/1000000)⟩, ⟨areaIndex (2,3,5),true,(73007/125000)⟩,
   ⟨areaIndex (1,4,5),true,(36069/50000)⟩, ⟨areaIndex (0,4,5),true,(391773/1000000)⟩, ⟨areaIndex (0,2,9),true,(109573/250000)⟩,
   ⟨areaIndex (0,1,3),true,(6883/15625)⟩, ⟨areaIndex (5,7,8),false,(175347/500000)⟩, ⟨areaIndex (2,7,8),false,(195629/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(18201/31250)⟩, ⟨areaIndex (0,7,8),true,(190647/1000000)⟩, ⟨areaIndex (3,4,7),true,(153899/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 38,[243, 24, 48],⟨areaIndex (2,5,9),true,(488029/1000000)⟩⟩, .regular ⟨.polynomial 40,[276, 2, 39, 75, 227],⟨areaIndex (1,2,5),true,(51/400)⟩⟩,
   .regular ⟨.polynomial 42,[0, 75, 258, 3, 46],⟨areaIndex (1,2,4),true,(130753/1000000)⟩⟩, .regular ⟨.polynomial 43,[70, 2, 250, 4, 186],⟨areaIndex (2,4,9),true,(187211/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 242, 251, 244, 47],⟨areaIndex (2,3,4),true,(76711/500000)⟩⟩, .regular ⟨.polynomial 7,[7, 243, 252, 245, 40],⟨areaIndex (3,5,9),true,(71673/250000)⟩⟩,
   .regular ⟨.polynomial 9,[275, 246, 10, 1, 42],⟨areaIndex (0,3,4),true,(146687/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 38, 59, 242, 22],⟨areaIndex (1,4,8),true,(85319/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 246, 4, 248, 50],⟨areaIndex (2,3,4),true,(161673/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 40, 34, 244, 24],⟨areaIndex (2,4,8),true,(92681/500000)⟩⟩,
   .regular ⟨.polynomial 12,[48, 250, 14, 12, 46],⟨areaIndex (0,3,5),true,(384601/1000000)⟩⟩, .regular ⟨.polynomial 73,[49, 5, 0, 10, 194],⟨areaIndex (0,5,9),true,(102071/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(102071/250000)⟩, ⟨areaIndex (0,3,5),true,(384601/1000000)⟩, ⟨areaIndex (2,4,8),true,(92681/500000)⟩,
   ⟨areaIndex (2,3,4),true,(161673/1000000)⟩, ⟨areaIndex (1,4,8),true,(85319/500000)⟩, ⟨areaIndex (0,3,4),true,(146687/500000)⟩,
   ⟨areaIndex (3,5,9),true,(71673/250000)⟩, ⟨areaIndex (2,3,4),true,(76711/500000)⟩, ⟨areaIndex (2,4,9),true,(187211/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(130753/1000000)⟩, ⟨areaIndex (1,2,5),true,(51/400)⟩, ⟨areaIndex (2,5,9),true,(488029/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[50, 44, 16, 255, 48],⟨areaIndex (0,5,7),true,(913/4000)⟩⟩, .regular ⟨.polynomial 63,[14, 7, 12, 253, 196],⟨areaIndex (4,5,9),true,(484013/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[37, 265, 24, 272, 22],⟨areaIndex (0,1,7),true,(170427/1000000)⟩⟩, .regular ⟨.polynomial 64,[273, 47, 67, 258, 34],⟨areaIndex (1,5,7),true,(40193/250000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 47, 267, 48, 23],⟨areaIndex (1,4,7),true,(165833/1000000)⟩⟩, .regular ⟨.polynomial 65,[264, 3, 16, 255, 236],⟨areaIndex (3,5,9),true,(4616/15625)⟩⟩,
   .regular ⟨.polynomial 47,[9, 5, 258, 41, 19, 76, 201],⟨areaIndex (0,4,7),true,(27877/100000)⟩⟩, .regular ⟨.polynomial 16,[10, 280, 257, 42, 266, 0, 238],⟨areaIndex (0,3,7),true,(92437/500000)⟩⟩,
   .regular ⟨.polynomial 76,[24, 271, 255, 5, 285, 4, 41],⟨areaIndex (0,5,8),true,(233851/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 5, 261, 279, 23, 4, 57],⟨areaIndex (1,3,7),true,(86021/500000)⟩⟩,
   .regular ⟨.polynomial 77,[9, 18, 283, 23, 10, 47, 248],⟨areaIndex (5,7,9),true,(3549/15625)⟩⟩, .regular ⟨.polynomial 78,[29, 266, 1, 61, 3, 21, 206],⟨areaIndex (0,1,7),true,(178301/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(178301/1000000)⟩, ⟨areaIndex (5,7,9),true,(3549/15625)⟩, ⟨areaIndex (1,3,7),true,(86021/500000)⟩,
   ⟨areaIndex (0,5,8),true,(233851/1000000)⟩, ⟨areaIndex (0,3,7),true,(92437/500000)⟩, ⟨areaIndex (0,4,7),true,(27877/100000)⟩,
   ⟨areaIndex (3,5,9),true,(4616/15625)⟩, ⟨areaIndex (1,4,7),true,(165833/1000000)⟩, ⟨areaIndex (1,5,7),true,(40193/250000)⟩,
   ⟨areaIndex (0,1,7),true,(170427/1000000)⟩, ⟨areaIndex (4,5,9),true,(484013/1000000)⟩, ⟨areaIndex (0,5,7),true,(913/4000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[17, 267, 35, 62, 4, 25, 207],⟨areaIndex (0,4,7),true,(307603/1000000)⟩⟩, .regular ⟨.polynomial 20,[56, 23, 276, 26, 17, 268, 34],⟨areaIndex (1,4,7),true,(8509/50000)⟩⟩,
   .regular ⟨.polynomial 79,[295, 8, 22, 15, 31, 266, 209],⟨areaIndex (0,4,9),true,(276913/500000)⟩⟩, .regular ⟨.polynomial 80,[4, 266, 43, 262, 9, 58, 44],⟨areaIndex (4,8,9),true,(76911/500000)⟩⟩,
   .regular ⟨.polynomial 81,[19, 5, 266, 271, 275, 60, 45],⟨areaIndex (2,4,9),true,(197779/1000000)⟩⟩, .regular ⟨.polynomial 21,[267, 29, 0, 266, 276, 264, 64],⟨areaIndex (5,8,9),true,(238031/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[27, 60, 31, 281, 28, 61, 252],⟨areaIndex (2,7,8),true,(15849/125000)⟩⟩, .regular ⟨.polynomial 24,[7, 6, 5],⟨areaIndex (0,1,4),true,(164021/250000)⟩⟩,
   .regular ⟨.polynomial 83,[258, 5, 251],⟨areaIndex (0,2,9),false,(633751/1000000)⟩⟩, .regular ⟨.polynomial 84,[8, 60, 48],⟨areaIndex (0,4,5),false,(722667/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[299, 13, 269],⟨areaIndex (0,4,5),true,(419851/1000000)⟩⟩, .regular ⟨.polynomial 85,[9, 19, 67],⟨areaIndex (1,4,5),true,(190891/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(190891/250000)⟩, ⟨areaIndex (0,4,5),true,(419851/1000000)⟩, ⟨areaIndex (0,4,5),false,(722667/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(633751/1000000)⟩, ⟨areaIndex (0,1,4),true,(164021/250000)⟩, ⟨areaIndex (2,7,8),true,(15849/125000)⟩,
   ⟨areaIndex (5,8,9),true,(238031/1000000)⟩, ⟨areaIndex (2,4,9),true,(197779/1000000)⟩, ⟨areaIndex (4,8,9),true,(76911/500000)⟩,
   ⟨areaIndex (0,4,9),true,(276913/500000)⟩, ⟨areaIndex (1,4,7),true,(8509/50000)⟩, ⟨areaIndex (0,4,7),true,(307603/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 86,[20, 287, 66],⟨areaIndex (1,5,8),true,(11799/25000)⟩⟩, .regular ⟨.polynomial 27,[280, 6, 67],⟨areaIndex (2,5,8),true,(21899/50000)⟩⟩,
   .regular ⟨.polynomial 29,[273, 10, 8],⟨areaIndex (4,5,9),true,(484853/1000000)⟩⟩, .regular ⟨.polynomial 60,[30],⟨areaIndex (2,4,5),false,(838327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[270, 14, 15, 16, 45, 296, 11],⟨areaIndex (2,7,9),true,(92841/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[8, 0, 302, 64, 6, 42, 2],⟨areaIndex (4,5,7),true,(242193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[9, 1, 303, 65, 21, 4, 12],⟨areaIndex (5,7,8),true,(264913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,4, false⟩,[9, 278, 22, 308, 11, 7],⟨areaIndex (1,4,8),true,(91347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[266, 2, 28, 18, 266],⟨areaIndex (1,5,7),false,(227011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,5, false⟩,[267, 280, 8, 1, 267],⟨areaIndex (1,5,8),false,(605883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[0, 3, 297, 30, 43, 47, 36],⟨areaIndex (2,4,7),true,(119557/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(119557/500000)⟩, ⟨areaIndex (1,5,8),false,(605883/1000000)⟩, ⟨areaIndex (1,5,7),false,(227011/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(91347/500000)⟩, ⟨areaIndex (5,7,8),true,(264913/1000000)⟩, ⟨areaIndex (4,5,7),true,(242193/500000)⟩,
   ⟨areaIndex (2,7,9),true,(92841/500000)⟩, ⟨areaIndex (2,4,5),false,(838327/1000000)⟩, ⟨areaIndex (4,5,9),true,(484853/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(21899/50000)⟩, ⟨areaIndex (1,5,8),true,(11799/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,4,5), 7,1,7, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,4,5),false,(838327/1000000)⟩, ⟨areaIndex (4,5,7),true,(242193/500000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(119557/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(8509/50000)⟩,
   ⟨areaIndex (1,5,7),false,(227011/1000000)⟩]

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
  have hsub : zeroInputs.all (state21.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-1638160649/838327000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppmpStage0
