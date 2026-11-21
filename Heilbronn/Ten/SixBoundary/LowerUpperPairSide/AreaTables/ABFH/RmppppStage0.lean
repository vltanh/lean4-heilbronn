module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

/-! The scalar stage AB_FH/rmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppppStage0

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(362268413/500000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(84536417/125000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (0,1,8),false,(318878499293/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(4177914831/5000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(137731587/500000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(29800516971/100000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (120431961/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (137731587/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 1 2 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 1 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 2 3 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 2 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 8 2 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 5 0 3 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 0 4 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 1 3 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 1 4 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 3 5 0 1 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 3 5 0 2 4 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 9 0 1 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((1),[(1,7,8)]), ((1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨1,4,5,7,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,1,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,1,4,5,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 5 0 3 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 5 0 3 7 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 5 1 4 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 7 9 0 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (0,1,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,2,3) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,5,8) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,5,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 3 1 5 7 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 5 0 1 3 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 5 0 3 4 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 3 5 2 4 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 4 7 2 3 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 7 8 1 2 4 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 7 9 0 2 4 5

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,2,4,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,3,5,7)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,5,7,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,3,5,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (3,5,7) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 4 7 2 3 5 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,2,7,9)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (0,4,5,7)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (1,3,5,7)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (4,5,7,8)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (0,2,4) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (1,3,5) 8

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .fan (2,3,5) 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (2,4,5) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (2,5,8) 7

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨1,3,5,7,8⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨2,1,3,7,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .six 0 3 1 2 7 8

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .six 0 3 2 5 7 8

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 0 4 1 5 7 8

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .six 0 7 2 3 4 8

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .six 0 7 2 3 4 9

def clause122 : Clause := [(relation122.index facts false).getD []]

def relation123 : Relation := .six 0 7 2 4 5 9

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .six 0 8 2 3 5 9

def clause124 : Clause := [(relation124.index facts false).getD []]

def relation125 : Relation := .six 0 9 1 2 7 8

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .six 0 9 1 3 4 8

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .six 0 9 2 5 7 8

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 1 3 0 2 4 5

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .six 1 3 0 2 5 7

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .six 1 3 2 4 7 8

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .six 1 7 0 2 4 9

def clause131 : Clause := [(relation131.index facts false).getD []]

def relation132 : Relation := .six 1 7 0 3 4 8

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 1 7 0 3 4 9

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .six 1 8 0 2 4 7

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .six 1 8 0 2 4 9

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .six 1 8 0 3 4 9

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .six 2 3 0 4 7 9

def clause137 : Clause := [(relation137.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 20],⟨areaIndex (2,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 43, 23],⟨areaIndex (1,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 45, 24],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 35, 28],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 36, 26],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 40, 27],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 62, 69, 66, 21],⟨areaIndex (0,2,5),true,(54147/500000)⟩⟩, .regular ⟨.polynomial 5,[67, 58, 66, 61, 17],⟨areaIndex (0,4,7),true,(27283/200000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 42, 68, 55, 18],⟨areaIndex (1,2,4),true,(1691/15625)⟩⟩, .regular ⟨.polynomial 7,[69, 46, 66, 48, 21],⟨areaIndex (2,4,9),true,(108503/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 47, 57, 48, 10],⟨areaIndex (1,2,3),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 38, 48, 40, 16],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (1,2,3),true,(101017/1000000)⟩, ⟨areaIndex (2,4,9),true,(108503/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(1691/15625)⟩, ⟨areaIndex (0,4,7),true,(27283/200000)⟩, ⟨areaIndex (0,2,5),true,(54147/500000)⟩,
   ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩,
   ⟨areaIndex (1,5,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[76, 34, 67, 56, 20],⟨areaIndex (1,4,8),true,(116623/1000000)⟩⟩, .regular ⟨.polynomial 11,[73, 41, 68, 52, 8],⟨areaIndex (0,3,4),true,(14827/100000)⟩⟩,
   .regular ⟨.polynomial 12,[64, 37, 58, 47, 16],⟨areaIndex (1,5,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 13,[51, 40, 47, 44, 19],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩,
   .regular ⟨.polynomial 14,[77, 0, 71, 58, 14],⟨areaIndex (0,5,8),true,(2597/25000)⟩⟩, .regular ⟨.polynomial 15,[66, 72, 58, 77, 65, 9, 32],⟨areaIndex (2,7,8),true,(4111/40000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 73, 59, 78, 66, 10, 17],⟨areaIndex (0,1,4),true,(12193/40000)⟩⟩, .regular ⟨.polynomial 16,[64, 74, 44, 0, 61, 5, 27],⟨areaIndex (1,3,8),true,(173033/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 75, 45, 80, 52, 6, 28],⟨areaIndex (2,3,8),true,(219679/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 76, 46, 81, 53, 7, 17],⟨areaIndex (0,4,5),true,(302509/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 73, 10, 81, 59, 75, 22],⟨areaIndex (0,3,7),true,(131719/1000000)⟩⟩, .regular ⟨.polynomial 19,[11, 14, 54, 69, 60, 67, 27],⟨areaIndex (1,4,9),true,(140077/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(140077/1000000)⟩, ⟨areaIndex (0,3,7),true,(131719/1000000)⟩, ⟨areaIndex (0,4,5),true,(302509/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(219679/1000000)⟩, ⟨areaIndex (1,3,8),true,(173033/1000000)⟩, ⟨areaIndex (0,1,4),true,(12193/40000)⟩,
   ⟨areaIndex (2,7,8),true,(4111/40000)⟩, ⟨areaIndex (0,5,8),true,(2597/25000)⟩, ⟨areaIndex (4,5,8),true,(24183/250000)⟩,
   ⟨areaIndex (1,5,7),true,(25661/250000)⟩, ⟨areaIndex (0,3,4),true,(14827/100000)⟩, ⟨areaIndex (1,4,8),true,(116623/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[62, 65, 50, 72, 57, 4, 21],⟨areaIndex (2,3,7),true,(76613/500000)⟩⟩, .regular ⟨.polynomial 21,[11, 57, 53, 18, 80, 63, 27],⟨areaIndex (0,3,8),true,(3289/25000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 19, 77, 62, 80, 59, 26],⟨areaIndex (0,4,7),true,(8827/62500)⟩⟩, .regular ⟨.polynomial 23,[51, 77, 68, 65, 7, 60, 21],⟨areaIndex (1,3,7),true,(64179/500000)⟩⟩,
   .regular ⟨.polynomial 24,[48, 78, 69, 64, 15, 61, 22],⟨areaIndex (1,4,7),true,(7551/62500)⟩⟩, .regular ⟨.polynomial 25,[10, 54, 84, 74, 90, 58, 38],⟨areaIndex (1,4,8),true,(135021/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[90, 55, 85, 68, 88, 59, 39],⟨areaIndex (2,4,8),true,(11009/62500)⟩⟩, .regular ⟨.polynomial 27,[75, 82, 9, 71, 94, 50, 46],⟨areaIndex (5,7,9),true,(121261/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[94, 9, 4],⟨areaIndex (0,1,3),true,(353077/1000000)⟩⟩, .regular ⟨.polynomial 29,[92, 10, 8],⟨areaIndex (0,2,3),true,(75589/200000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 17, 59],⟨areaIndex (0,3,5),true,(8211/25000)⟩⟩, .regular ⟨.polynomial 31,[41, 5, 19],⟨areaIndex (1,5,8),false,(20307/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(20307/31250)⟩, ⟨areaIndex (0,3,5),true,(8211/25000)⟩, ⟨areaIndex (0,2,3),true,(75589/200000)⟩,
   ⟨areaIndex (0,1,3),true,(353077/1000000)⟩, ⟨areaIndex (5,7,9),true,(121261/1000000)⟩, ⟨areaIndex (2,4,8),true,(11009/62500)⟩,
   ⟨areaIndex (1,4,8),true,(135021/1000000)⟩, ⟨areaIndex (1,4,7),true,(7551/62500)⟩, ⟨areaIndex (1,3,7),true,(64179/500000)⟩,
   ⟨areaIndex (0,4,7),true,(8827/62500)⟩, ⟨areaIndex (0,3,8),true,(3289/25000)⟩, ⟨areaIndex (2,3,7),true,(76613/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[69, 18, 53],⟨areaIndex (2,5,8),true,(11551/40000)⟩⟩, .regular ⟨.polynomial 33,[70, 67, 5],⟨areaIndex (2,5,9),true,(307261/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(101017/1000000)⟩⟩, .regular ⟨.polynomial 35,[17],⟨areaIndex (0,2,5),true,(302509/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[56, 12, 14, 103, 98, 88, 31],⟨areaIndex (2,7,9),true,(121619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[55, 83, 94, 104, 8, 31, 21],⟨areaIndex (2,3,7),true,(158703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,4, false⟩,[56, 84, 95, 105, 103, 34, 12],⟨areaIndex (2,4,7),true,(50887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[57, 85, 96, 106, 30, 90, 72],⟨areaIndex (3,4,7),true,(108723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[58, 86, 97, 107, 99, 21, 63],⟨areaIndex (4,7,9),true,(129759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[58, 3, 23, 105, 101, 15, 74],⟨areaIndex (4,7,8),true,(105177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[57, 5, 98, 106, 12, 85, 35],⟨areaIndex (3,5,7),true,(15889/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15889/50000)⟩, ⟨areaIndex (4,7,8),true,(105177/1000000)⟩, ⟨areaIndex (4,7,9),true,(129759/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(108723/1000000)⟩, ⟨areaIndex (2,4,7),true,(50887/250000)⟩, ⟨areaIndex (2,3,7),true,(158703/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(121619/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(302509/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(101017/1000000)⟩, ⟨areaIndex (2,5,9),true,(307261/1000000)⟩, ⟨areaIndex (2,5,8),true,(11551/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[58, 6, 99, 107, 26, 84, 69],⟨areaIndex (4,5,7),true,(337881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[57, 33, 32, 104, 16, 95, 94],⟨areaIndex (1,3,8),true,(237161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[58, 34, 33, 105, 16, 89, 88],⟨areaIndex (2,3,8),true,(43953/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[59, 35, 34, 106, 108, 41, 13],⟨areaIndex (2,8,9),true,(153581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[60, 36, 35, 107, 29, 7, 4],⟨areaIndex (3,7,8),true,(136647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,3, false⟩,[17, 70, 94, 38, 98, 3],⟨areaIndex (1,3,7),true,(136783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 71, 95, 39, 43, 92, 3],⟨areaIndex (2,3,7),true,(204639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 72, 96, 40, 102, 17, 3],⟨areaIndex (2,7,9),true,(133233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[15, 81, 19, 5, 16, 21],⟨areaIndex (0,5,8),true,(33897/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[16, 82, 20, 6, 16],⟨areaIndex (2,3,8),false,(21009/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[17, 83, 21, 7, 97, 60],⟨areaIndex (2,4,8),false,(472799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[18, 84, 22, 8, 18],⟨areaIndex (2,5,8),false,(118847/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(118847/200000)⟩, ⟨areaIndex (2,4,8),false,(472799/1000000)⟩, ⟨areaIndex (2,3,8),false,(21009/40000)⟩,
   ⟨areaIndex (0,5,8),true,(33897/250000)⟩, ⟨areaIndex (2,7,9),true,(133233/1000000)⟩, ⟨areaIndex (2,3,7),true,(204639/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(136783/1000000)⟩, ⟨areaIndex (3,7,8),true,(136647/1000000)⟩, ⟨areaIndex (2,8,9),true,(153581/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(43953/200000)⟩, ⟨areaIndex (1,3,8),true,(237161/1000000)⟩, ⟨areaIndex (4,5,7),true,(337881/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[19, 85, 23, 9, 96, 89],⟨areaIndex (4,5,8),true,(100769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[63, 12, 94, 17, 121, 21],⟨areaIndex (0,2,7),true,(71529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, true⟩,[64, 13, 95, 18, 53, 68],⟨areaIndex (1,4,7),false,(204609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[65, 14, 96, 19, 24, 107],⟨areaIndex (1,5,7),true,(13991/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[66, 15, 97, 20, 23, 93],⟨areaIndex (3,5,7),false,(59209/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[67, 16, 98, 21, 102, 92, 53],⟨areaIndex (3,7,9),true,(3961/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[68, 17, 99, 22, 68],⟨areaIndex (4,5,7),false,(585029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 84, 49, 100, 132, 130, 128],⟨areaIndex (0,1,7),true,(122109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 85, 21, 7, 59, 29, 117],⟨areaIndex (1,2,8),true,(96861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 86, 22, 8, 115, 114, 15],⟨areaIndex (1,3,8),true,(119177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 87, 23, 9, 114, 41],⟨areaIndex (1,4,8),true,(145577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 88, 24, 10, 110, 109, 16],⟨areaIndex (2,3,8),true,(236751/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(236751/1000000)⟩, ⟨areaIndex (1,4,8),true,(145577/1000000)⟩, ⟨areaIndex (1,3,8),true,(119177/500000)⟩,
   ⟨areaIndex (1,2,8),true,(96861/1000000)⟩, ⟨areaIndex (0,1,7),true,(122109/1000000)⟩, ⟨areaIndex (4,5,7),false,(585029/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3961/31250)⟩, ⟨areaIndex (3,5,7),false,(59209/100000)⟩, ⟨areaIndex (1,5,7),true,(13991/125000)⟩,
   ⟨areaIndex (1,4,7),false,(204609/500000)⟩, ⟨areaIndex (0,2,7),true,(71529/500000)⟩, ⟨areaIndex (4,5,8),true,(100769/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 37,[113, 19],⟨areaIndex (1,3,5),true,(736497/1000000)⟩⟩, .regular ⟨.polynomial 38,[114, 26],⟨areaIndex (1,4,5),true,(705027/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[56, 21],⟨areaIndex (2,3,5),true,(23321/31250)⟩⟩, .regular ⟨.polynomial 0,[57, 28],⟨areaIndex (2,4,5),true,(357401/500000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 128, 58],⟨areaIndex (0,2,8),true,(338833/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 128, 21],⟨areaIndex (0,2,9),true,(369291/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[52, 21, 103],⟨areaIndex (0,3,5),true,(90037/250000)⟩⟩, .regular ⟨.polynomial 43,[134, 22, 18],⟨areaIndex (0,4,5),true,(329357/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[86, 9, 19],⟨areaIndex (1,5,8),false,(635231/1000000)⟩⟩, .regular ⟨.polynomial 2,[40, 9, 106],⟨areaIndex (2,5,8),false,(577249/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[142, 133, 20, 136, 92],⟨areaIndex (0,4,7),true,(158473/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 124, 12, 19, 2],⟨areaIndex (1,4,7),true,(128869/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(128869/1000000)⟩, ⟨areaIndex (0,4,7),true,(158473/1000000)⟩, ⟨areaIndex (2,5,8),false,(577249/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(635231/1000000)⟩, ⟨areaIndex (0,4,5),true,(329357/1000000)⟩, ⟨areaIndex (0,3,5),true,(90037/250000)⟩,
   ⟨areaIndex (0,2,9),true,(369291/1000000)⟩, ⟨areaIndex (0,2,8),true,(338833/1000000)⟩, ⟨areaIndex (2,4,5),true,(357401/500000)⟩,
   ⟨areaIndex (2,3,5),true,(23321/31250)⟩, ⟨areaIndex (1,4,5),true,(705027/1000000)⟩, ⟨areaIndex (1,3,5),true,(736497/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 45,[149, 8, 44, 75, 95],⟨areaIndex (1,2,5),true,(56271/500000)⟩⟩, .regular ⟨.polynomial 7,[145, 122, 7, 124, 97],⟨areaIndex (2,4,9),true,(120393/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 123, 133, 11, 86],⟨areaIndex (1,2,3),true,(22047/200000)⟩⟩, .regular ⟨.polynomial 46,[2, 1, 134, 11, 87],⟨areaIndex (1,2,4),true,(110451/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[13, 115, 125, 117, 93],⟨areaIndex (3,5,9),true,(7971/31250)⟩⟩, .regular ⟨.polynomial 11,[149, 117, 144, 128, 30],⟨areaIndex (0,3,4),true,(39951/250000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 43, 6, 29, 23],⟨areaIndex (1,4,8),true,(148947/1000000)⟩⟩, .regular ⟨.polynomial 48,[51, 116, 12, 54, 50],⟨areaIndex (0,5,8),true,(145683/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[52, 43, 12, 125, 94],⟨areaIndex (0,5,7),true,(150687/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 44, 19, 126, 95],⟨areaIndex (1,5,7),true,(117509/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 119, 57, 123, 53],⟨areaIndex (4,5,8),true,(51451/500000)⟩⟩, .regular ⟨.polynomial 50,[1, 48, 136, 46, 32],⟨areaIndex (5,7,8),true,(106989/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(106989/1000000)⟩, ⟨areaIndex (4,5,8),true,(51451/500000)⟩, ⟨areaIndex (1,5,7),true,(117509/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(150687/1000000)⟩, ⟨areaIndex (0,5,8),true,(145683/1000000)⟩, ⟨areaIndex (1,4,8),true,(148947/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(39951/250000)⟩, ⟨areaIndex (3,5,9),true,(7971/31250)⟩, ⟨areaIndex (1,2,4),true,(110451/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22047/200000)⟩, ⟨areaIndex (2,4,9),true,(120393/1000000)⟩, ⟨areaIndex (1,2,5),true,(56271/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 51,[18, 123, 150, 133, 97],⟨areaIndex (0,3,9),true,(40561/200000)⟩⟩, .regular ⟨.polynomial 15,[146, 152, 138, 157, 28, 14, 112],⟨areaIndex (2,7,8),true,(52981/500000)⟩⟩,
   .regular ⟨.polynomial 17,[23, 153, 123, 158, 61, 8, 40],⟨areaIndex (0,4,5),true,(171443/500000)⟩⟩, .regular ⟨.polynomial 18,[24, 150, 10, 37, 136, 6, 99],⟨areaIndex (0,3,7),true,(33099/200000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 63, 128, 60, 155, 25, 102],⟨areaIndex (0,3,8),true,(32597/200000)⟩⟩, .regular ⟨.polynomial 52,[1, 64, 48, 61, 0, 134, 60],⟨areaIndex (0,7,8),true,(57489/500000)⟩⟩,
   .regular ⟨.polynomial 53,[36, 62, 153, 27, 5, 135, 102],⟨areaIndex (0,3,7),true,(174743/1000000)⟩⟩, .regular ⟨.polynomial 22,[57, 63, 154, 27, 157, 136, 103],⟨areaIndex (0,4,7),true,(92089/500000)⟩⟩,
   .regular ⟨.polynomial 23,[51, 19, 145, 29, 34, 137, 22],⟨areaIndex (1,3,7),true,(185273/1000000)⟩⟩, .regular ⟨.polynomial 24,[58, 20, 146, 29, 14, 138, 23],⟨areaIndex (1,4,7),true,(159663/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[166, 131, 161, 31, 29, 135, 115],⟨areaIndex (2,4,8),true,(187989/1000000)⟩⟩, .regular ⟨.polynomial 54,[1, 132, 60, 34, 148, 136, 42],⟨areaIndex (1,4,8),true,(85257/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(85257/500000)⟩, ⟨areaIndex (2,4,8),true,(187989/1000000)⟩, ⟨areaIndex (1,4,7),true,(159663/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(185273/1000000)⟩, ⟨areaIndex (0,4,7),true,(92089/500000)⟩, ⟨areaIndex (0,3,7),true,(174743/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(57489/500000)⟩, ⟨areaIndex (0,3,8),true,(32597/200000)⟩, ⟨areaIndex (0,3,7),true,(33099/200000)⟩,
   ⟨areaIndex (0,4,5),true,(171443/500000)⟩, ⟨areaIndex (2,7,8),true,(52981/500000)⟩, ⟨areaIndex (0,3,9),true,(40561/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 55,[33, 159, 29, 52, 68, 42, 120],⟨areaIndex (5,7,9),true,(4329/25000)⟩⟩, .regular ⟨.polynomial 28,[41, 6, 4],⟨areaIndex (0,1,3),true,(3857/8000)⟩⟩,
   .regular ⟨.polynomial 29,[48, 7, 55],⟨areaIndex (0,2,3),true,(13061/25000)⟩⟩, .regular ⟨.polynomial 30,[10, 19, 136],⟨areaIndex (0,3,5),true,(100417/250000)⟩⟩,
   .regular ⟨.polynomial 56,[120, 167, 17],⟨areaIndex (0,5,8),false,(580007/1000000)⟩⟩, .regular ⟨.polynomial 31,[119, 5, 18],⟨areaIndex (1,5,8),false,(608161/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[147, 16, 18],⟨areaIndex (2,5,8),true,(305951/1000000)⟩⟩, .regular ⟨.polynomial 33,[148, 59, 6],⟨areaIndex (2,5,9),true,(399393/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[17],⟨areaIndex (0,2,5),true,(171443/500000)⟩⟩, .regular ⟨.polynomial 57,[41],⟨areaIndex (2,3,4),false,(142599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[134, 13, 15, 50, 40, 165, 155],⟨areaIndex (2,7,9),true,(75569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[132, 160, 17, 51, 29, 165, 147],⟨areaIndex (3,4,7),true,(14027/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(14027/125000)⟩, ⟨areaIndex (2,7,9),true,(75569/500000)⟩, ⟨areaIndex (2,3,4),false,(142599/500000)⟩,
   ⟨areaIndex (0,2,5),true,(171443/500000)⟩, ⟨areaIndex (2,5,9),true,(399393/1000000)⟩, ⟨areaIndex (2,5,8),true,(305951/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(608161/1000000)⟩, ⟨areaIndex (0,5,8),false,(580007/1000000)⟩, ⟨areaIndex (0,3,5),true,(100417/250000)⟩,
   ⟨areaIndex (0,2,3),true,(13061/25000)⟩, ⟨areaIndex (0,1,3),true,(3857/8000)⟩, ⟨areaIndex (5,7,9),true,(4329/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[132, 65, 17, 58, 175, 13, 148],⟨areaIndex (4,7,8),true,(3483/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[131, 2, 172, 59, 9, 46, 32],⟨areaIndex (3,5,7),true,(17769/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[132, 3, 173, 60, 23, 46, 143],⟨areaIndex (4,5,7),true,(175473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[131, 28, 31, 178, 12, 162, 48],⟨areaIndex (2,3,8),true,(247257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[132, 29, 32, 179, 46, 38, 8],⟨areaIndex (2,8,9),true,(93421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[133, 30, 33, 180, 22, 5, 3],⟨areaIndex (3,7,8),true,(149653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[12, 30, 167, 32, 140, 13],⟨areaIndex (0,5,7),false,(15019/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[13, 31, 168, 33, 40, 52, 3],⟨areaIndex (2,3,7),true,(233973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[14, 32, 169, 34, 40, 52, 21],⟨areaIndex (2,4,7),true,(4357/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[15, 33, 170, 35, 176, 13, 4],⟨areaIndex (2,7,9),true,(31597/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[89, 8, 163, 2, 195, 20, 193],⟨areaIndex (0,1,7),true,(132899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[90, 9, 164, 3, 46, 58],⟨areaIndex (1,5,7),true,(119613/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(119613/1000000)⟩, ⟨areaIndex (0,1,7),true,(132899/1000000)⟩, ⟨areaIndex (2,7,9),true,(31597/200000)⟩,
   ⟨areaIndex (2,4,7),true,(4357/20000)⟩, ⟨areaIndex (2,3,7),true,(233973/1000000)⟩, ⟨areaIndex (0,5,7),false,(15019/31250)⟩,
   ⟨areaIndex (3,7,8),true,(149653/1000000)⟩, ⟨areaIndex (2,8,9),true,(93421/500000)⟩, ⟨areaIndex (2,3,8),true,(247257/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(175473/500000)⟩, ⟨areaIndex (3,5,7),true,(17769/50000)⟩, ⟨areaIndex (4,7,8),true,(3483/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[91, 157, 17, 8, 15, 20],⟨areaIndex (0,5,8),true,(170649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[92, 158, 18, 9, 172, 135],⟨areaIndex (2,4,8),false,(226931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[93, 159, 19, 10, 58, 163],⟨areaIndex (4,5,8),true,(104663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[137, 12, 168, 6, 195, 18],⟨areaIndex (0,2,7),true,(157943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[138, 13, 169, 7, 95, 165],⟨areaIndex (3,5,7),false,(4619/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[139, 14, 170, 8, 174, 164, 48],⟨areaIndex (3,7,9),true,(2661/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[140, 15, 171, 9, 140],⟨areaIndex (4,5,7),false,(570727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 43, 13, 164, 52, 54, 188],⟨areaIndex (1,2,8),true,(50629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[1, 44, 19, 5, 148, 13],⟨areaIndex (0,5,8),false,(57023/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[2, 45, 20, 6, 187, 68, 36],⟨areaIndex (1,3,8),true,(268241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 46, 21, 7, 181, 67, 14],⟨areaIndex (2,3,8),true,(16389/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 47, 22, 8, 170, 54, 5],⟨areaIndex (3,8,9),true,(26399/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(26399/200000)⟩, ⟨areaIndex (2,3,8),true,(16389/62500)⟩, ⟨areaIndex (1,3,8),true,(268241/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(57023/100000)⟩, ⟨areaIndex (1,2,8),true,(50629/500000)⟩, ⟨areaIndex (4,5,7),false,(570727/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2661/20000)⟩, ⟨areaIndex (3,5,7),false,(4619/8000)⟩, ⟨areaIndex (0,2,7),true,(157943/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(104663/1000000)⟩, ⟨areaIndex (2,4,8),false,(226931/500000)⟩, ⟨areaIndex (0,5,8),true,(170649/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[185, 18],⟨areaIndex (1,3,5),true,(749503/1000000)⟩⟩, .regular ⟨.polynomial 39,[47, 19],⟨areaIndex (2,3,5),true,(152493/200000)⟩⟩,
   .regular ⟨.polynomial 0,[48, 25],⟨areaIndex (2,4,5),true,(181067/250000)⟩⟩, .regular ⟨.polynomial 58,[16, 44, 42],⟨areaIndex (0,1,3),true,(98583/200000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 45, 20],⟨areaIndex (0,2,3),true,(566659/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 200, 19],⟨areaIndex (0,2,9),true,(12779/31250)⟩⟩,
   .regular ⟨.polynomial 42,[49, 17, 175],⟨areaIndex (0,3,5),true,(213317/500000)⟩⟩, .regular ⟨.polynomial 60,[19, 192, 55],⟨areaIndex (1,5,8),true,(159801/500000)⟩⟩,
   .regular ⟨.polynomial 2,[111, 9, 177],⟨areaIndex (2,5,8),false,(17243/31250)⟩⟩, .regular ⟨.polynomial 61,[186, 23, 44],⟨areaIndex (2,5,9),true,(84829/200000)⟩⟩,
   .regular ⟨.polynomial 62,[219, 8, 37, 67, 166],⟨areaIndex (1,2,5),true,(60437/500000)⟩⟩, .regular ⟨.polynomial 7,[215, 192, 5, 194, 167],⟨areaIndex (2,4,9),true,(31403/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(31403/250000)⟩, ⟨areaIndex (1,2,5),true,(60437/500000)⟩, ⟨areaIndex (2,5,9),true,(84829/200000)⟩,
   ⟨areaIndex (2,5,8),false,(17243/31250)⟩, ⟨areaIndex (1,5,8),true,(159801/500000)⟩, ⟨areaIndex (0,3,5),true,(213317/500000)⟩,
   ⟨areaIndex (0,2,9),true,(12779/31250)⟩, ⟨areaIndex (0,2,3),true,(566659/1000000)⟩, ⟨areaIndex (0,1,3),true,(98583/200000)⟩,
   ⟨areaIndex (2,4,5),true,(181067/250000)⟩, ⟨areaIndex (2,3,5),true,(152493/200000)⟩, ⟨areaIndex (1,3,5),true,(749503/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[1, 193, 203, 10, 156],⟨areaIndex (1,2,3),true,(113383/1000000)⟩⟩, .regular ⟨.polynomial 46,[2, 1, 204, 10, 157],⟨areaIndex (1,2,4),true,(113921/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[197, 4, 195, 11, 117],⟨areaIndex (2,4,9),true,(64821/500000)⟩⟩, .regular ⟨.polynomial 64,[10, 186, 69, 196, 41],⟨areaIndex (0,3,9),true,(236891/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 187, 197, 189, 42],⟨areaIndex (3,5,9),true,(278957/1000000)⟩⟩, .regular ⟨.polynomial 11,[221, 189, 216, 200, 27],⟨areaIndex (0,3,4),true,(20809/125000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 189, 3, 191, 44],⟨areaIndex (4,5,9),true,(5569/20000)⟩⟩, .regular ⟨.polynomial 66,[46, 41, 12, 196, 122],⟨areaIndex (0,5,7),true,(89047/500000)⟩⟩,
   .regular ⟨.polynomial 48,[47, 189, 13, 49, 123],⟨areaIndex (0,5,8),true,(179071/1000000)⟩⟩, .regular ⟨.polynomial 67,[10, 43, 20, 198, 124],⟨areaIndex (1,5,7),true,(124211/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 191, 51, 195, 125],⟨areaIndex (4,5,8),true,(52817/500000)⟩⟩, .regular ⟨.polynomial 68,[1, 66, 208, 16, 15, 64, 183],⟨areaIndex (5,7,8),true,(26297/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26297/200000)⟩, ⟨areaIndex (4,5,8),true,(52817/500000)⟩, ⟨areaIndex (1,5,7),true,(124211/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(179071/1000000)⟩, ⟨areaIndex (0,5,7),true,(89047/500000)⟩, ⟨areaIndex (4,5,9),true,(5569/20000)⟩,
   ⟨areaIndex (0,3,4),true,(20809/125000)⟩, ⟨areaIndex (3,5,9),true,(278957/1000000)⟩, ⟨areaIndex (0,3,9),true,(236891/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(64821/500000)⟩, ⟨areaIndex (1,2,4),true,(113921/1000000)⟩, ⟨areaIndex (1,2,3),true,(113383/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[217, 223, 209, 228, 28, 64, 183],⟨areaIndex (2,7,8),true,(109911/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 220, 8, 33, 206, 5, 169],⟨areaIndex (0,3,7),true,(90769/500000)⟩⟩,
   .regular ⟨.polynomial 69,[22, 203, 65, 53, 0, 15, 129],⟨areaIndex (0,1,7),true,(18097/125000)⟩⟩, .regular ⟨.polynomial 70,[9, 204, 51, 54, 1, 24, 130],⟨areaIndex (0,4,7),true,(40891/200000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 57, 200, 55, 227, 26, 174],⟨areaIndex (0,3,8),true,(8719/50000)⟩⟩, .regular ⟨.polynomial 52,[3, 58, 47, 56, 0, 206, 132],⟨areaIndex (0,7,8),true,(33923/250000)⟩⟩,
   .regular ⟨.polynomial 53,[36, 57, 225, 28, 14, 207, 174],⟨areaIndex (0,3,7),true,(4781/25000)⟩⟩, .regular ⟨.polynomial 23,[49, 20, 216, 29, 33, 208, 22],⟨areaIndex (1,3,7),true,(41301/200000)⟩⟩,
   .regular ⟨.polynomial 24,[55, 21, 217, 29, 68, 209, 23],⟨areaIndex (1,4,7),true,(43807/250000)⟩⟩, .regular ⟨.polynomial 54,[0, 202, 56, 32, 218, 206, 40],⟨areaIndex (1,4,8),true,(187887/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[49, 203, 57, 32, 9, 207, 41],⟨areaIndex (2,4,8),true,(199979/1000000)⟩⟩, .regular ⟨.polynomial 55,[33, 230, 28, 49, 62, 41, 191],⟨areaIndex (5,7,9),true,(102259/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(102259/500000)⟩, ⟨areaIndex (2,4,8),true,(199979/1000000)⟩, ⟨areaIndex (1,4,8),true,(187887/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(43807/250000)⟩, ⟨areaIndex (1,3,7),true,(41301/200000)⟩, ⟨areaIndex (0,3,7),true,(4781/25000)⟩,
   ⟨areaIndex (0,7,8),true,(33923/250000)⟩, ⟨areaIndex (0,3,8),true,(8719/50000)⟩, ⟨areaIndex (0,4,7),true,(40891/200000)⟩,
   ⟨areaIndex (0,1,7),true,(18097/125000)⟩, ⟨areaIndex (0,3,7),true,(90769/500000)⟩, ⟨areaIndex (2,7,8),true,(109911/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[9, 5, 4],⟨areaIndex (0,1,3),true,(542521/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 16, 206],⟨areaIndex (0,3,5),true,(446451/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[237, 17, 15],⟨areaIndex (0,4,5),true,(75541/200000)⟩⟩, .regular ⟨.polynomial 31,[189, 5, 16],⟨areaIndex (1,5,8),false,(73507/125000)⟩⟩,
   .regular ⟨.polynomial 32,[217, 15, 16],⟨areaIndex (2,5,8),true,(83599/250000)⟩⟩, .regular ⟨.polynomial 33,[218, 55, 5],⟨areaIndex (2,5,9),true,(455503/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[3],⟨areaIndex (0,2,5),true,(75541/200000)⟩⟩, .regular ⟨.polynomial 57,[40],⟨areaIndex (2,3,4),false,(68933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[204, 12, 13, 17, 38, 235, 225],⟨areaIndex (2,7,9),true,(20887/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[202, 230, 15, 18, 27, 235, 217],⟨areaIndex (3,4,7),true,(22979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[202, 62, 15, 54, 245, 11, 218],⟨areaIndex (4,7,8),true,(28937/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[201, 2, 242, 55, 9, 45, 30],⟨areaIndex (3,5,7),true,(38683/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(38683/100000)⟩, ⟨areaIndex (4,7,8),true,(28937/250000)⟩, ⟨areaIndex (3,4,7),true,(22979/200000)⟩,
   ⟨areaIndex (2,7,9),true,(20887/125000)⟩, ⟨areaIndex (2,3,4),false,(68933/250000)⟩, ⟨areaIndex (0,2,5),true,(75541/200000)⟩,
   ⟨areaIndex (2,5,9),true,(455503/1000000)⟩, ⟨areaIndex (2,5,8),true,(83599/250000)⟩, ⟨areaIndex (1,5,8),false,(73507/125000)⟩,
   ⟨areaIndex (0,4,5),true,(75541/200000)⟩, ⟨areaIndex (0,3,5),true,(446451/1000000)⟩, ⟨areaIndex (0,1,3),true,(542521/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[202, 3, 243, 56, 19, 49, 48],⟨areaIndex (3,7,8),true,(1283/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[203, 4, 244, 57, 10, 46, 30],⟨areaIndex (4,5,7),true,(9107/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,9, false⟩,[202, 27, 29, 249, 44, 35, 8],⟨areaIndex (2,8,9),true,(103361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[11, 27, 236, 29, 209, 54],⟨areaIndex (0,5,7),false,(46863/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 28, 237, 30, 39, 50, 53],⟨areaIndex (2,3,7),true,(15467/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[13, 29, 238, 31, 39, 50, 18],⟨areaIndex (2,4,7),true,(228623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[14, 30, 239, 32, 245, 12, 3],⟨areaIndex (2,7,9),true,(174349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[158, 7, 232, 2, 44, 54],⟨areaIndex (1,5,7),true,(64201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[159, 225, 15, 57, 13, 18],⟨areaIndex (0,5,8),true,(203327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[160, 226, 16, 58, 160],⟨areaIndex (2,3,8),false,(119901/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[161, 227, 17, 59, 241, 204],⟨areaIndex (2,4,8),false,(422501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[162, 228, 18, 60, 56, 232],⟨areaIndex (4,5,8),true,(2171/20000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(2171/20000)⟩, ⟨areaIndex (2,4,8),false,(422501/1000000)⟩, ⟨areaIndex (2,3,8),false,(119901/250000)⟩,
   ⟨areaIndex (0,5,8),true,(203327/1000000)⟩, ⟨areaIndex (1,5,7),true,(64201/500000)⟩, ⟨areaIndex (2,7,9),true,(174349/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(228623/1000000)⟩, ⟨areaIndex (2,3,7),true,(15467/62500)⟩, ⟨areaIndex (0,5,7),false,(46863/100000)⟩,
   ⟨areaIndex (2,8,9),true,(103361/500000)⟩, ⟨areaIndex (4,5,7),true,(9107/25000)⟩, ⟨areaIndex (3,7,8),true,(1283/8000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[206, 10, 237, 6, 264, 17],⟨areaIndex (0,2,7),true,(171163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[207, 11, 238, 7, 164, 234],⟨areaIndex (3,5,7),false,(141573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[208, 12, 239, 8, 243, 233, 45],⟨areaIndex (3,7,9),true,(17653/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[209, 13, 240, 9, 209],⟨areaIndex (4,5,7),false,(279977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 40, 15, 233, 51, 53, 257],⟨areaIndex (1,2,8),true,(52813/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[1, 41, 18, 5, 255, 64, 33],⟨areaIndex (1,3,8),true,(282211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 42, 19, 6, 249, 64, 13],⟨areaIndex (2,3,8),true,(276569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 43, 20, 7, 238, 50, 4],⟨areaIndex (3,8,9),true,(140787/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[253, 19],⟨areaIndex (1,3,5),true,(30409/40000)⟩⟩, .regular ⟨.polynomial 39,[44, 20],⟨areaIndex (2,3,5),true,(48571/62500)⟩⟩,
   .regular ⟨.polynomial 0,[45, 23],⟨areaIndex (2,4,5),true,(732509/1000000)⟩⟩, .regular ⟨.polynomial 59,[10, 40, 18],⟨areaIndex (0,2,3),true,(4879/8000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(4879/8000)⟩, ⟨areaIndex (2,4,5),true,(732509/1000000)⟩, ⟨areaIndex (2,3,5),true,(48571/62500)⟩,
   ⟨areaIndex (1,3,5),true,(30409/40000)⟩, ⟨areaIndex (3,8,9),true,(140787/1000000)⟩, ⟨areaIndex (2,3,8),true,(276569/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(282211/1000000)⟩, ⟨areaIndex (1,2,8),true,(52813/500000)⟩, ⟨areaIndex (4,5,7),false,(279977/500000)⟩,
   ⟨areaIndex (3,7,9),true,(17653/125000)⟩, ⟨areaIndex (3,5,7),false,(141573/250000)⟩, ⟨areaIndex (0,2,7),true,(171163/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[11, 267, 17],⟨areaIndex (0,2,9),true,(27407/62500)⟩⟩, .regular ⟨.polynomial 42,[44, 16, 242],⟨areaIndex (0,3,5),true,(470707/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 259, 50],⟨areaIndex (1,5,8),true,(352887/1000000)⟩⟩, .regular ⟨.polynomial 2,[178, 8, 244],⟨areaIndex (2,5,8),false,(537431/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[253, 21, 40],⟨areaIndex (2,5,9),true,(471867/1000000)⟩⟩, .regular ⟨.polynomial 62,[286, 7, 34, 64, 233],⟨areaIndex (1,2,5),true,(127981/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 259, 269, 8, 222],⟨areaIndex (1,2,3),true,(58089/500000)⟩⟩, .regular ⟨.polynomial 46,[1, 64, 270, 8, 223],⟨areaIndex (1,2,4),true,(116923/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[263, 3, 261, 9, 183],⟨areaIndex (2,4,9),true,(68359/500000)⟩⟩, .regular ⟨.polynomial 64,[9, 252, 63, 262, 37],⟨areaIndex (0,3,9),true,(261849/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[3, 65, 13, 263, 185],⟨areaIndex (1,3,9),true,(56841/500000)⟩⟩, .regular ⟨.polynomial 9,[13, 254, 264, 256, 39],⟨areaIndex (3,5,9),true,(146741/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(146741/500000)⟩, ⟨areaIndex (1,3,9),true,(56841/500000)⟩, ⟨areaIndex (0,3,9),true,(261849/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(68359/500000)⟩, ⟨areaIndex (1,2,4),true,(116923/1000000)⟩, ⟨areaIndex (1,2,3),true,(58089/500000)⟩,
   ⟨areaIndex (1,2,5),true,(127981/1000000)⟩, ⟨areaIndex (2,5,9),true,(471867/1000000)⟩, ⟨areaIndex (2,5,8),false,(537431/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(352887/1000000)⟩, ⟨areaIndex (0,3,5),true,(470707/1000000)⟩, ⟨areaIndex (0,2,9),true,(27407/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[288, 256, 283, 267, 25],⟨areaIndex (0,3,4),true,(44707/250000)⟩⟩, .regular ⟨.polynomial 65,[14, 256, 4, 258, 41],⟨areaIndex (4,5,9),true,(36647/125000)⟩⟩,
   .regular ⟨.polynomial 66,[43, 38, 12, 263, 189],⟨areaIndex (0,5,7),true,(209353/1000000)⟩⟩, .regular ⟨.polynomial 48,[44, 256, 13, 46, 190],⟨areaIndex (0,5,8),true,(21227/100000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 40, 19, 265, 191],⟨areaIndex (1,5,7),true,(132533/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 258, 48, 262, 192],⟨areaIndex (4,5,8),true,(21879/200000)⟩⟩,
   .regular ⟨.polynomial 68,[1, 61, 275, 16, 15, 59, 250],⟨areaIndex (5,7,8),true,(152613/1000000)⟩⟩, .regular ⟨.polynomial 15,[284, 290, 276, 295, 26, 63, 250],⟨areaIndex (2,7,8),true,(113437/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 291, 261, 296, 51, 7, 34],⟨areaIndex (0,4,5),true,(12811/31250)⟩⟩, .regular ⟨.polynomial 18,[23, 288, 9, 32, 274, 6, 237],⟨areaIndex (0,3,7),true,(39191/200000)⟩⟩,
   .regular ⟨.polynomial 69,[57, 271, 62, 51, 0, 16, 197],⟨areaIndex (0,1,7),true,(169273/1000000)⟩⟩, .regular ⟨.polynomial 70,[10, 272, 49, 52, 1, 24, 198],⟨areaIndex (0,4,7),true,(224439/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(224439/1000000)⟩, ⟨areaIndex (0,1,7),true,(169273/1000000)⟩, ⟨areaIndex (0,3,7),true,(39191/200000)⟩,
   ⟨areaIndex (0,4,5),true,(12811/31250)⟩, ⟨areaIndex (2,7,8),true,(113437/1000000)⟩, ⟨areaIndex (5,7,8),true,(152613/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21879/200000)⟩, ⟨areaIndex (1,5,7),true,(132533/1000000)⟩, ⟨areaIndex (0,5,8),true,(21227/100000)⟩,
   ⟨areaIndex (0,5,7),true,(209353/1000000)⟩, ⟨areaIndex (4,5,9),true,(36647/125000)⟩, ⟨areaIndex (0,3,4),true,(44707/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[11, 55, 268, 53, 295, 26, 242],⟨areaIndex (0,3,8),true,(189659/1000000)⟩⟩, .regular ⟨.polynomial 53,[34, 54, 292, 27, 15, 274, 241],⟨areaIndex (0,3,7),true,(103491/500000)⟩⟩,
   .regular ⟨.polynomial 23,[49, 20, 283, 28, 32, 275, 22],⟨areaIndex (1,3,7),true,(110753/500000)⟩⟩, .regular ⟨.polynomial 24,[52, 21, 284, 28, 65, 276, 23],⟨areaIndex (1,4,7),true,(186833/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 269, 53, 31, 285, 273, 38],⟨areaIndex (1,4,8),true,(201343/1000000)⟩⟩, .regular ⟨.polynomial 71,[47, 270, 54, 31, 9, 274, 39],⟨areaIndex (2,4,8),true,(107509/500000)⟩⟩,
   .regular ⟨.polynomial 73,[18, 48, 25, 56, 283, 52, 205],⟨areaIndex (4,7,9),true,(85551/500000)⟩⟩, .regular ⟨.polynomial 74,[23, 12, 32, 288, 25, 56, 253],⟨areaIndex (2,7,8),true,(57159/500000)⟩⟩,
   .regular ⟨.polynomial 75,[33, 299, 11, 49, 61, 1, 259],⟨areaIndex (5,7,9),true,(231657/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 7, 6],⟨areaIndex (0,1,3),true,(597761/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[261, 33, 251],⟨areaIndex (0,4,9),false,(149813/200000)⟩⟩, .regular ⟨.polynomial 77,[9, 55, 45],⟨areaIndex (0,3,5),false,(41397/50000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(41397/50000)⟩, ⟨areaIndex (0,4,9),false,(149813/200000)⟩, ⟨areaIndex (0,1,3),true,(597761/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(231657/1000000)⟩, ⟨areaIndex (2,7,8),true,(57159/500000)⟩, ⟨areaIndex (4,7,9),true,(85551/500000)⟩,
   ⟨areaIndex (2,4,8),true,(107509/500000)⟩, ⟨areaIndex (1,4,8),true,(201343/1000000)⟩, ⟨areaIndex (1,4,7),true,(186833/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(110753/500000)⟩, ⟨areaIndex (0,3,7),true,(103491/500000)⟩, ⟨areaIndex (0,3,8),true,(189659/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[11, 20, 277],⟨areaIndex (0,3,5),true,(494929/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 12, 278],⟨areaIndex (0,5,8),false,(545281/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[309, 22, 20],⟨areaIndex (0,4,5),true,(82933/200000)⟩⟩, .regular ⟨.polynomial 31,[261, 10, 21],⟨areaIndex (1,5,8),false,(570839/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[23, 297, 21],⟨areaIndex (1,5,8),true,(189073/500000)⟩⟩, .regular ⟨.polynomial 79,[216, 260, 36],⟨areaIndex (3,5,9),false,(675997/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[291, 10, 23],⟨areaIndex (2,5,8),true,(359931/1000000)⟩⟩, .regular ⟨.polynomial 33,[292, 60, 10],⟨areaIndex (2,5,9),true,(249503/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (0,2,5),true,(82933/200000)⟩⟩, .regular ⟨.polynomial 57,[46],⟨areaIndex (2,3,4),false,(267491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[278, 19, 20, 23, 45, 309, 299],⟨areaIndex (2,7,9),true,(89961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[275, 66, 21, 58, 318, 17, 291],⟨areaIndex (4,7,8),true,(60541/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(60541/500000)⟩, ⟨areaIndex (2,7,9),true,(89961/500000)⟩, ⟨areaIndex (2,3,4),false,(267491/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(82933/200000)⟩, ⟨areaIndex (2,5,9),true,(249503/500000)⟩, ⟨areaIndex (2,5,8),true,(359931/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(675997/1000000)⟩, ⟨areaIndex (1,5,8),true,(189073/500000)⟩, ⟨areaIndex (1,5,8),false,(570839/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(82933/200000)⟩, ⟨areaIndex (0,5,8),false,(545281/1000000)⟩, ⟨areaIndex (0,3,5),true,(494929/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[274, 1, 315, 59, 35, 303, 291],⟨areaIndex (3,4,7),true,(119329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[275, 2, 316, 60, 12, 51, 37],⟨areaIndex (3,5,7),true,(25849/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[276, 3, 317, 61, 25, 55, 54],⟨areaIndex (3,7,8),true,(172461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[277, 4, 318, 62, 12, 52, 37],⟨areaIndex (4,5,7),true,(385911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[16, 293, 36, 27, 51, 305, 8],⟨areaIndex (2,8,9),true,(44963/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[275, 35, 12, 24, 42, 296, 41],⟨areaIndex (3,8,9),true,(70677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[14, 35, 311, 37, 284, 16],⟨areaIndex (0,5,7),false,(449461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 36, 312, 38, 48, 57, 60],⟨areaIndex (2,3,7),true,(130549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[16, 37, 313, 39, 48, 57, 26],⟨areaIndex (2,4,7),true,(59997/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[17, 38, 314, 40, 320, 13, 4],⟨areaIndex (2,7,9),true,(189749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[18, 39, 315, 41, 47, 46, 4],⟨areaIndex (3,7,9),true,(149399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[234, 9, 308, 3, 53, 62],⟨areaIndex (1,5,7),true,(34077/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(34077/250000)⟩, ⟨areaIndex (3,7,9),true,(149399/1000000)⟩, ⟨areaIndex (2,7,9),true,(189749/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(59997/250000)⟩, ⟨areaIndex (2,3,7),true,(130549/500000)⟩, ⟨areaIndex (0,5,7),false,(449461/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(70677/500000)⟩, ⟨areaIndex (2,8,9),true,(44963/200000)⟩, ⟨areaIndex (4,5,7),true,(385911/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(172461/1000000)⟩, ⟨areaIndex (3,5,7),true,(25849/62500)⟩, ⟨areaIndex (3,4,7),true,(119329/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[235, 10, 309, 4, 235],⟨areaIndex (2,3,7),false,(12513/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[236, 11, 310, 5, 236],⟨areaIndex (2,5,7),false,(116159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[237, 12, 311, 6, 237],⟨areaIndex (3,5,7),false,(276451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[238, 304, 20, 68, 18, 26],⟨areaIndex (0,5,8),true,(59731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[239, 305, 21, 69, 239],⟨areaIndex (2,3,8),false,(454069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[240, 306, 22, 70, 320, 283],⟨areaIndex (2,4,8),false,(394347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[241, 307, 23, 71, 67, 311],⟨areaIndex (4,5,8),true,(56007/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[285, 15, 316, 10, 343, 22],⟨areaIndex (0,2,7),true,(93047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[286, 16, 317, 11, 286],⟨areaIndex (4,5,7),false,(548589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 50, 18, 310, 62, 63, 334],⟨areaIndex (1,2,8),true,(27577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[7, 51, 19, 311, 245, 8],⟨areaIndex (2,5,8),false,(255303/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, false⟩,[8, 52, 20, 312, 10, 320],⟨areaIndex (2,7,8),false,(179159/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(179159/1000000)⟩, ⟨areaIndex (2,5,8),false,(255303/500000)⟩, ⟨areaIndex (1,2,8),true,(27577/250000)⟩,
   ⟨areaIndex (4,5,7),false,(548589/1000000)⟩, ⟨areaIndex (0,2,7),true,(93047/500000)⟩, ⟨areaIndex (4,5,8),true,(56007/500000)⟩,
   ⟨areaIndex (2,4,8),false,(394347/1000000)⟩, ⟨areaIndex (2,3,8),false,(454069/1000000)⟩, ⟨areaIndex (0,5,8),true,(59731/250000)⟩,
   ⟨areaIndex (3,5,7),false,(276451/500000)⟩, ⟨areaIndex (2,5,7),false,(116159/500000)⟩, ⟨areaIndex (2,3,7),false,(12513/31250)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[3, 53, 24, 5, 334, 75, 45],⟨areaIndex (1,3,8),true,(296729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 54, 25, 6, 316, 61, 14],⟨areaIndex (3,8,9),true,(29753/200000)⟩⟩,
   .regular ⟨.polynomial 37,[331, 23],⟨areaIndex (1,3,5),true,(772311/1000000)⟩⟩, .regular ⟨.polynomial 39,[43, 24],⟨areaIndex (2,3,5),true,(793629/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[44, 28],⟨areaIndex (2,4,5),true,(2969/4000)⟩⟩, .regular ⟨.polynomial 59,[9, 51, 21],⟨areaIndex (0,2,3),true,(327087/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 345, 20],⟨areaIndex (0,2,9),true,(468843/1000000)⟩⟩, .regular ⟨.polynomial 42,[54, 15, 320],⟨areaIndex (0,3,5),true,(521583/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 337, 61],⟨areaIndex (1,5,8),true,(381921/1000000)⟩⟩, .regular ⟨.polynomial 61,[330, 23, 48],⟨areaIndex (2,5,9),true,(257203/500000)⟩⟩,
   .regular ⟨.polynomial 80,[323, 31, 63],⟨areaIndex (3,5,7),true,(209037/500000)⟩⟩, .regular ⟨.polynomial 62,[364, 7, 38, 76, 311],⟨areaIndex (1,2,5),true,(27127/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(27127/200000)⟩, ⟨areaIndex (3,5,7),true,(209037/500000)⟩, ⟨areaIndex (2,5,9),true,(257203/500000)⟩,
   ⟨areaIndex (1,5,8),true,(381921/1000000)⟩, ⟨areaIndex (0,3,5),true,(521583/1000000)⟩, ⟨areaIndex (0,2,9),true,(468843/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(327087/500000)⟩, ⟨areaIndex (2,4,5),true,(2969/4000)⟩, ⟨areaIndex (2,3,5),true,(793629/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(772311/1000000)⟩, ⟨areaIndex (3,8,9),true,(29753/200000)⟩, ⟨areaIndex (1,3,8),true,(296729/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 81,[6, 333, 39, 28, 259],⟨areaIndex (0,2,7),true,(37289/200000)⟩⟩, .regular ⟨.polynomial 8,[1, 338, 348, 9, 301],⟨areaIndex (1,2,3),true,(59639/500000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 77, 349, 9, 302],⟨areaIndex (1,2,4),true,(120867/1000000)⟩⟩, .regular ⟨.polynomial 63,[342, 5, 340, 10, 262],⟨areaIndex (2,4,9),true,(14327/100000)⟩⟩,
   .regular ⟨.polynomial 82,[10, 332, 63, 343, 23],⟨areaIndex (0,3,4),true,(22931/125000)⟩⟩, .regular ⟨.polynomial 64,[11, 332, 0, 342, 43],⟨areaIndex (0,3,9),true,(14561/50000)⟩⟩,
   .regular ⟨.polynomial 72,[4, 78, 15, 343, 265],⟨areaIndex (1,3,9),true,(14723/125000)⟩⟩, .regular ⟨.polynomial 9,[15, 334, 344, 336, 49],⟨areaIndex (2,3,4),true,(121977/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 335, 345, 337, 46],⟨areaIndex (3,5,9),true,(154129/500000)⟩⟩, .regular ⟨.polynomial 11,[369, 337, 364, 1, 27],⟨areaIndex (0,3,4),true,(96217/500000)⟩⟩,
   .regular ⟨.polynomial 83,[370, 337, 0, 6, 59],⟨areaIndex (2,3,4),true,(122969/1000000)⟩⟩, .regular ⟨.polynomial 66,[50, 12, 15, 344, 270],⟨areaIndex (0,5,7),true,(244617/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(244617/1000000)⟩, ⟨areaIndex (2,3,4),true,(122969/1000000)⟩, ⟨areaIndex (0,3,4),true,(96217/500000)⟩,
   ⟨areaIndex (3,5,9),true,(154129/500000)⟩, ⟨areaIndex (2,3,4),true,(121977/1000000)⟩, ⟨areaIndex (1,3,9),true,(14723/125000)⟩,
   ⟨areaIndex (0,3,9),true,(14561/50000)⟩, ⟨areaIndex (0,3,4),true,(22931/125000)⟩, ⟨areaIndex (2,4,9),true,(14327/100000)⟩,
   ⟨areaIndex (1,2,4),true,(120867/1000000)⟩, ⟨areaIndex (1,2,3),true,(59639/500000)⟩, ⟨areaIndex (0,2,7),true,(37289/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[51, 337, 16, 53, 271],⟨areaIndex (0,5,8),true,(249501/1000000)⟩⟩, .regular ⟨.polynomial 84,[362, 14, 70, 346, 36],⟨areaIndex (1,5,7),true,(148547/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[363, 47, 355, 42, 26],⟨areaIndex (1,3,7),true,(7033/31250)⟩⟩, .regular ⟨.polynomial 86,[69, 340, 56, 343, 34],⟨areaIndex (4,5,8),true,(117757/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[2, 75, 357, 20, 19, 74, 332],⟨areaIndex (5,7,8),true,(176871/1000000)⟩⟩, .regular ⟨.polynomial 15,[366, 372, 358, 377, 31, 77, 332],⟨areaIndex (2,7,8),true,(117221/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26, 373, 343, 378, 59, 8, 37],⟨areaIndex (0,4,5),true,(228613/500000)⟩⟩, .regular ⟨.polynomial 18,[27, 370, 10, 18, 356, 7, 319],⟨areaIndex (0,3,7),true,(212591/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[70, 353, 5, 59, 0, 20, 279],⟨areaIndex (0,1,7),true,(7839/40000)⟩⟩, .regular ⟨.polynomial 70,[11, 354, 56, 60, 1, 28, 280],⟨areaIndex (0,4,7),true,(248261/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 63, 350, 61, 377, 30, 324],⟨areaIndex (0,3,8),true,(206033/1000000)⟩⟩, .regular ⟨.polynomial 52,[3, 64, 56, 62, 0, 356, 282],⟨areaIndex (0,7,8),true,(36867/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(36867/200000)⟩, ⟨areaIndex (0,3,8),true,(206033/1000000)⟩, ⟨areaIndex (0,4,7),true,(248261/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(7839/40000)⟩, ⟨areaIndex (0,3,7),true,(212591/1000000)⟩, ⟨areaIndex (0,4,5),true,(228613/500000)⟩,
   ⟨areaIndex (2,7,8),true,(117221/1000000)⟩, ⟨areaIndex (5,7,8),true,(176871/1000000)⟩, ⟨areaIndex (4,5,8),true,(117757/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(7033/31250)⟩, ⟨areaIndex (1,5,7),true,(148547/1000000)⟩, ⟨areaIndex (0,5,8),true,(249501/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 53,[49, 63, 375, 32, 18, 357, 324],⟨areaIndex (0,3,7),true,(14047/62500)⟩⟩, .regular ⟨.polynomial 23,[58, 25, 366, 33, 36, 358, 38],⟨areaIndex (1,3,7),true,(48881/200000)⟩⟩,
   .regular ⟨.polynomial 24,[62, 26, 367, 33, 81, 359, 39],⟨areaIndex (1,4,7),true,(102013/500000)⟩⟩, .regular ⟨.polynomial 54,[0, 352, 63, 36, 368, 356, 48],⟨areaIndex (1,4,8),true,(219091/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[55, 353, 64, 36, 10, 357, 49],⟨areaIndex (2,4,8),true,(233883/1000000)⟩⟩, .regular ⟨.polynomial 87,[37, 65, 354, 56, 70, 64, 44],⟨areaIndex (2,3,8),true,(147071/500000)⟩⟩,
   .regular ⟨.polynomial 73,[21, 57, 32, 65, 367, 62, 289],⟨areaIndex (4,7,9),true,(18881/100000)⟩⟩, .regular ⟨.polynomial 74,[28, 14, 38, 372, 31, 67, 337],⟨areaIndex (2,7,8),true,(6059/50000)⟩⟩,
   .regular ⟨.polynomial 75,[39, 383, 13, 58, 71, 1, 343],⟨areaIndex (5,7,9),true,(66381/250000)⟩⟩, .regular ⟨.polynomial 29,[32, 8, 61],⟨areaIndex (0,2,3),true,(134459/200000)⟩⟩,
   .regular ⟨.polynomial 76,[345, 39, 335],⟨areaIndex (0,4,9),false,(359367/500000)⟩⟩, .regular ⟨.polynomial 88,[34, 386, 61],⟨areaIndex (0,2,9),true,(234597/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(234597/500000)⟩, ⟨areaIndex (0,4,9),false,(359367/500000)⟩, ⟨areaIndex (0,2,3),true,(134459/200000)⟩,
   ⟨areaIndex (5,7,9),true,(66381/250000)⟩, ⟨areaIndex (2,7,8),true,(6059/50000)⟩, ⟨areaIndex (4,7,9),true,(18881/100000)⟩,
   ⟨areaIndex (2,3,8),true,(147071/500000)⟩, ⟨areaIndex (2,4,8),true,(233883/1000000)⟩, ⟨areaIndex (1,4,8),true,(219091/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(102013/500000)⟩, ⟨areaIndex (1,3,7),true,(48881/200000)⟩, ⟨areaIndex (0,3,7),true,(14047/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 77,[11, 65, 57],⟨areaIndex (0,3,5),false,(777611/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 24, 362],⟨areaIndex (0,3,5),true,(274267/500000)⟩⟩,
   .regular ⟨.polynomial 89,[16, 67, 53],⟨areaIndex (0,4,5),false,(749789/1000000)⟩⟩, .regular ⟨.polynomial 56,[394, 26, 23],⟨areaIndex (0,4,5),true,(230129/500000)⟩⟩,
   .regular ⟨.polynomial 90,[14, 26, 41],⟨areaIndex (1,3,5),true,(405513/500000)⟩⟩, .regular ⟨.polynomial 31,[347, 13, 25],⟨areaIndex (1,5,8),false,(544729/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[28, 383, 25],⟨areaIndex (1,5,8),true,(209209/500000)⟩⟩, .regular ⟨.polynomial 79,[302, 346, 45],⟨areaIndex (3,5,9),false,(316729/500000)⟩⟩,
   .regular ⟨.polynomial 32,[377, 12, 27],⟨areaIndex (2,5,8),true,(391051/1000000)⟩⟩, .regular ⟨.polynomial 33,[378, 71, 12],⟨areaIndex (2,5,9),true,(548273/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[30, 82, 29],⟨areaIndex (4,5,7),true,(41571/100000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (0,2,5),true,(230129/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(230129/500000)⟩, ⟨areaIndex (4,5,7),true,(41571/100000)⟩, ⟨areaIndex (2,5,9),true,(548273/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(391051/1000000)⟩, ⟨areaIndex (3,5,9),false,(316729/500000)⟩, ⟨areaIndex (1,5,8),true,(209209/500000)⟩,
   ⟨areaIndex (1,5,8),false,(544729/1000000)⟩, ⟨areaIndex (1,3,5),true,(405513/500000)⟩, ⟨areaIndex (0,4,5),true,(230129/500000)⟩,
   ⟨areaIndex (0,4,5),false,(749789/1000000)⟩, ⟨areaIndex (0,3,5),true,(274267/500000)⟩, ⟨areaIndex (0,3,5),false,(777611/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 57,[37],⟨areaIndex (2,4,5),false,(877031/1000000)⟩⟩, .regular ⟨.polynomial 57,[56],⟨areaIndex (2,3,4),false,(1031/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[366, 24, 25, 29, 14, 397, 387],⟨areaIndex (2,7,9),true,(12339/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[363, 79, 26, 50, 406, 22, 379],⟨areaIndex (4,7,8),true,(128207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[362, 1, 403, 51, 42, 41, 379],⟨areaIndex (3,4,7),true,(31537/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[363, 2, 404, 52, 15, 61, 44],⟨areaIndex (3,5,7),true,(89029/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[364, 3, 405, 53, 31, 24, 64],⟨areaIndex (3,7,8),true,(92737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[18, 380, 42, 32, 19, 392, 9],⟨areaIndex (2,8,9),true,(258619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[17, 40, 43, 411, 50, 383, 47],⟨areaIndex (3,8,9),true,(15083/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[363, 10, 43, 30, 363],⟨areaIndex (1,5,7),false,(261841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[16, 41, 399, 44, 56, 66, 28],⟨areaIndex (2,3,7),true,(282093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,4, false⟩,[17, 42, 400, 45, 56, 66, 30],⟨areaIndex (2,4,7),true,(257773/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(257773/1000000)⟩, ⟨areaIndex (2,3,7),true,(282093/1000000)⟩, ⟨areaIndex (1,5,7),false,(261841/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(15083/100000)⟩, ⟨areaIndex (2,8,9),true,(258619/1000000)⟩, ⟨areaIndex (3,7,8),true,(92737/500000)⟩,
   ⟨areaIndex (3,5,7),true,(89029/200000)⟩, ⟨areaIndex (3,4,7),true,(31537/250000)⟩, ⟨areaIndex (4,7,8),true,(128207/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12339/62500)⟩, ⟨areaIndex (2,3,4),false,(1031/4000)⟩, ⟨areaIndex (2,4,5),false,(877031/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 43, 401, 46, 407, 14, 4],⟨areaIndex (2,7,9),true,(215891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[19, 44, 402, 47, 54, 52, 4],⟨areaIndex (3,7,9),true,(79657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[321, 8, 395, 3, 28, 14],⟨areaIndex (0,2,7),true,(106041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[322, 9, 396, 4, 61, 370],⟨areaIndex (1,3,7),false,(344139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, true⟩,[323, 10, 397, 5, 61, 410, 370],⟨areaIndex (1,4,7),false,(17767/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[324, 11, 398, 6, 65, 24],⟨areaIndex (1,5,7),true,(149727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[325, 12, 399, 7, 325],⟨areaIndex (2,3,7),false,(73771/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[326, 13, 400, 8, 326],⟨areaIndex (2,5,7),false,(89881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[327, 14, 401, 9, 327],⟨areaIndex (3,5,7),false,(531907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[328, 15, 402, 10, 369, 60],⟨areaIndex (5,7,9),false,(78659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[329, 395, 25, 40, 36, 33],⟨areaIndex (0,3,8),false,(293679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[330, 396, 26, 41, 23, 33],⟨areaIndex (0,5,8),true,(70923/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(70923/250000)⟩, ⟨areaIndex (0,3,8),false,(293679/1000000)⟩, ⟨areaIndex (5,7,9),false,(78659/200000)⟩,
   ⟨areaIndex (3,5,7),false,(531907/1000000)⟩, ⟨areaIndex (2,5,7),false,(89881/500000)⟩, ⟨areaIndex (2,3,7),false,(73771/200000)⟩,
   ⟨areaIndex (1,5,7),true,(149727/1000000)⟩, ⟨areaIndex (1,4,7),false,(17767/62500)⟩, ⟨areaIndex (1,3,7),false,(344139/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106041/500000)⟩, ⟨areaIndex (3,7,9),true,(79657/500000)⟩, ⟨areaIndex (2,7,9),true,(215891/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[331, 397, 27, 42, 70, 379],⟨areaIndex (1,3,8),false,(449503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[332, 398, 28, 43, 70, 419, 379],⟨areaIndex (1,4,8),false,(167973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[333, 399, 29, 44, 333],⟨areaIndex (2,3,8),false,(422949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[334, 400, 30, 45, 64, 26],⟨areaIndex (2,4,8),false,(355957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[27, 29, 409, 16, 1, 404, 401],⟨areaIndex (3,7,8),false,(216593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[28, 30, 410, 17, 28],⟨areaIndex (4,5,7),false,(263129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[9, 61, 23, 403, 385, 20],⟨areaIndex (1,5,8),false,(517559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[10, 62, 24, 404, 87, 20],⟨areaIndex (2,3,8),true,(326057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[11, 63, 25, 405, 339, 12],⟨areaIndex (2,5,8),false,(463581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, false⟩,[12, 64, 26, 406, 14, 414],⟨areaIndex (2,7,8),false,(143317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,3, false⟩,[4, 65, 30, 66, 428, 41, 56],⟨areaIndex (1,3,8),true,(164897/500000)⟩⟩, .regular ⟨.polynomial 59,[20, 58, 24],⟨areaIndex (0,2,3),true,(718927/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(718927/1000000)⟩, ⟨areaIndex (1,3,8),true,(164897/500000)⟩, ⟨areaIndex (2,7,8),false,(143317/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(463581/1000000)⟩, ⟨areaIndex (2,3,8),true,(326057/1000000)⟩, ⟨areaIndex (1,5,8),false,(517559/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(263129/500000)⟩, ⟨areaIndex (3,7,8),false,(216593/1000000)⟩, ⟨areaIndex (2,4,8),false,(355957/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(422949/1000000)⟩, ⟨areaIndex (1,4,8),false,(167973/500000)⟩, ⟨areaIndex (1,3,8),false,(449503/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 92,[21, 62, 24],⟨areaIndex (0,2,4),true,(179529/250000)⟩⟩, .regular ⟨.polynomial 40,[22, 61, 53],⟨areaIndex (0,2,8),true,(517597/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 437, 25],⟨areaIndex (0,2,9),true,(520973/1000000)⟩⟩, .regular ⟨.polynomial 42,[64, 15, 412],⟨areaIndex (0,3,5),true,(23309/40000)⟩⟩,
   .regular ⟨.polynomial 93,[5, 45, 413],⟨areaIndex (1,3,5),true,(210303/250000)⟩⟩, .regular ⟨.polynomial 94,[30, 422, 35],⟨areaIndex (2,3,5),true,(410119/500000)⟩⟩,
   .regular ⟨.polynomial 95,[30, 423, 43],⟨areaIndex (2,4,5),true,(766483/1000000)⟩⟩, .regular ⟨.polynomial 96,[10, 424, 59],⟨areaIndex (5,7,8),false,(249401/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[425, 31, 59],⟨areaIndex (2,5,9),true,(114883/200000)⟩⟩, .regular ⟨.polynomial 80,[418, 38, 76],⟨areaIndex (3,5,7),true,(91069/200000)⟩⟩,
   .regular ⟨.polynomial 97,[5, 435, 11, 28, 15],⟨areaIndex (1,3,7),true,(61641/250000)⟩⟩, .regular ⟨.polynomial 62,[460, 5, 47, 93, 407],⟨areaIndex (1,2,5),true,(145863/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(145863/1000000)⟩, ⟨areaIndex (1,3,7),true,(61641/250000)⟩, ⟨areaIndex (3,5,7),true,(91069/200000)⟩,
   ⟨areaIndex (2,5,9),true,(114883/200000)⟩, ⟨areaIndex (5,7,8),false,(249401/1000000)⟩, ⟨areaIndex (2,4,5),true,(766483/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(410119/500000)⟩, ⟨areaIndex (1,3,5),true,(210303/250000)⟩, ⟨areaIndex (0,3,5),true,(23309/40000)⟩,
   ⟨areaIndex (0,2,9),true,(520973/1000000)⟩, ⟨areaIndex (0,2,8),true,(517597/1000000)⟩, ⟨areaIndex (0,2,4),true,(179529/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 98,[48, 64, 10, 429, 15],⟨areaIndex (0,2,7),true,(224147/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 434, 444, 7, 397],⟨areaIndex (1,2,3),true,(62003/500000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 66, 447, 18, 31],⟨areaIndex (1,2,8),true,(30737/250000)⟩⟩, .regular ⟨.polynomial 63,[88, 6, 436, 8, 358],⟨areaIndex (2,4,9),true,(156469/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[16, 428, 77, 89, 25],⟨areaIndex (0,3,4),true,(217983/1000000)⟩⟩, .regular ⟨.polynomial 64,[17, 428, 0, 438, 51],⟨areaIndex (0,3,9),true,(6761/20000)⟩⟩,
   .regular ⟨.polynomial 100,[13, 47, 7, 427, 33],⟨areaIndex (1,3,8),true,(336437/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 430, 440, 432, 59],⟨areaIndex (2,3,4),true,(5363/40000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 431, 441, 433, 54],⟨areaIndex (3,5,9),true,(329509/1000000)⟩⟩, .regular ⟨.polynomial 101,[15, 50, 46, 430, 36],⟨areaIndex (2,3,8),true,(67067/200000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 434, 461, 2, 30],⟨areaIndex (0,3,4),true,(222649/1000000)⟩⟩, .regular ⟨.polynomial 83,[22, 434, 0, 7, 72],⟨areaIndex (2,3,4),true,(14139/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(14139/100000)⟩, ⟨areaIndex (0,3,4),true,(222649/1000000)⟩, ⟨areaIndex (2,3,8),true,(67067/200000)⟩,
   ⟨areaIndex (3,5,9),true,(329509/1000000)⟩, ⟨areaIndex (2,3,4),true,(5363/40000)⟩, ⟨areaIndex (1,3,8),true,(336437/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(6761/20000)⟩, ⟨areaIndex (0,3,4),true,(217983/1000000)⟩, ⟨areaIndex (2,4,9),true,(156469/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(30737/250000)⟩, ⟨areaIndex (1,2,3),true,(62003/500000)⟩, ⟨areaIndex (0,2,7),true,(224147/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 66,[60, 14, 20, 441, 367],⟨areaIndex (0,5,7),true,(58163/200000)⟩⟩, .regular ⟨.polynomial 102,[61, 4, 21, 16, 368],⟨areaIndex (0,5,9),true,(536257/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[19, 5, 17, 439, 369],⟨areaIndex (4,5,9),true,(337357/1000000)⟩⟩, .regular ⟨.polynomial 104,[14, 452, 87, 460, 29],⟨areaIndex (0,1,7),true,(66267/250000)⟩⟩,
   .regular ⟨.polynomial 105,[0, 57, 87, 453, 48],⟨areaIndex (0,7,8),true,(40719/200000)⟩⟩, .regular ⟨.polynomial 106,[88, 61, 0, 60, 36],⟨areaIndex (0,4,7),true,(125807/500000)⟩⟩,
   .regular ⟨.polynomial 107,[5, 52, 465, 20, 44],⟨areaIndex (0,3,7),true,(112737/500000)⟩⟩, .regular ⟨.polynomial 84,[464, 21, 20, 448, 48],⟨areaIndex (1,5,7),true,(176973/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[465, 61, 457, 57, 34],⟨areaIndex (1,3,7),true,(303409/1000000)⟩⟩, .regular ⟨.polynomial 85,[466, 62, 458, 58, 53],⟨areaIndex (2,7,8),true,(25271/200000)⟩⟩,
   .regular ⟨.polynomial 108,[467, 66, 459, 58, 36],⟨areaIndex (1,4,7),true,(125233/500000)⟩⟩, .regular ⟨.polynomial 108,[54, 37, 468, 67, 460],⟨areaIndex (2,4,7),false,(309869/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(309869/1000000)⟩, ⟨areaIndex (1,4,7),true,(125233/500000)⟩, ⟨areaIndex (2,7,8),true,(25271/200000)⟩,
   ⟨areaIndex (1,3,7),true,(303409/1000000)⟩, ⟨areaIndex (1,5,7),true,(176973/1000000)⟩, ⟨areaIndex (0,3,7),true,(112737/500000)⟩,
   ⟨areaIndex (0,4,7),true,(125807/500000)⟩, ⟨areaIndex (0,7,8),true,(40719/200000)⟩, ⟨areaIndex (0,1,7),true,(66267/250000)⟩,
   ⟨areaIndex (4,5,9),true,(337357/1000000)⟩, ⟨areaIndex (0,5,9),true,(536257/1000000)⟩, ⟨areaIndex (0,5,7),true,(58163/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 109,[4, 65, 461, 26, 56],⟨areaIndex (5,7,8),true,(3413/15625)⟩⟩, .regular ⟨.polynomial 110,[35, 462, 8, 22, 39],⟨areaIndex (0,1,8),true,(510533/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[0, 450, 477, 19, 48],⟨areaIndex (0,3,8),true,(117233/500000)⟩⟩, .regular ⟨.polynomial 112,[37, 451, 478, 17, 52],⟨areaIndex (2,4,8),true,(270099/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[38, 449, 1, 79, 49],⟨areaIndex (0,5,8),true,(165297/500000)⟩⟩, .regular ⟨.polynomial 114,[26, 73, 466, 1, 43],⟨areaIndex (1,4,8),true,(57051/200000)⟩⟩,
   .regular ⟨.polynomial 115,[27, 5, 467, 81, 44],⟨areaIndex (1,5,8),true,(55143/125000)⟩⟩, .regular ⟨.polynomial 116,[1, 452, 0, 455, 54],⟨areaIndex (4,5,8),true,(9393/62500)⟩⟩,
   .regular ⟨.polynomial 117,[83, 76, 10, 0, 36],⟨areaIndex (2,4,8),true,(69291/250000)⟩⟩, .regular ⟨.polynomial 118,[478, 6, 470, 45, 30, 14, 445],⟨areaIndex (2,7,8),true,(66093/500000)⟩⟩,
   .regular ⟨.polynomial 118,[479, 7, 471, 46, 31, 15, 48],⟨areaIndex (0,1,3),true,(162419/200000)⟩⟩, .regular ⟨.polynomial 118,[49, 447, 480, 8, 32, 16, 472],⟨areaIndex (0,2,3),false,(206077/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(206077/250000)⟩, ⟨areaIndex (0,1,3),true,(162419/200000)⟩, ⟨areaIndex (2,7,8),true,(66093/500000)⟩,
   ⟨areaIndex (2,4,8),true,(69291/250000)⟩, ⟨areaIndex (4,5,8),true,(9393/62500)⟩, ⟨areaIndex (1,5,8),true,(55143/125000)⟩,
   ⟨areaIndex (1,4,8),true,(57051/200000)⟩, ⟨areaIndex (0,5,8),true,(165297/500000)⟩, ⟨areaIndex (2,4,8),true,(270099/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(117233/500000)⟩, ⟨areaIndex (0,1,8),true,(510533/1000000)⟩, ⟨areaIndex (5,7,8),true,(3413/15625)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 119,[40, 0, 465, 9, 2, 44, 87],⟨areaIndex (0,3,7),false,(136491/500000)⟩⟩, .regular ⟨.polynomial 15,[482, 488, 474, 48, 34, 19, 51],⟨areaIndex (0,1,4),true,(148439/200000)⟩⟩,
   .regular ⟨.polynomial 15,[52, 449, 483, 489, 35, 20, 475],⟨areaIndex (0,2,4),false,(862031/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 490, 460, 1, 8, 28, 62],⟨areaIndex (0,4,5),true,(546107/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[44, 451, 20, 491, 477, 0, 9],⟨areaIndex (0,4,7),false,(319961/1000000)⟩⟩, .regular ⟨.polynomial 121,[29, 24, 465, 40, 8, 22, 62],⟨areaIndex (0,4,7),true,(265103/1000000)⟩⟩,
   .regular ⟨.polynomial 122,[30, 489, 465, 41, 475, 0, 5],⟨areaIndex (2,4,9),true,(214847/1000000)⟩⟩, .regular ⟨.polynomial 123,[48, 490, 28, 42, 0, 30, 2],⟨areaIndex (2,5,9),true,(163599/250000)⟩⟩,
   .regular ⟨.polynomial 123,[49, 491, 29, 43, 1, 31, 440],⟨areaIndex (0,4,7),true,(144493/500000)⟩⟩, .regular ⟨.polynomial 124,[36, 55, 1, 18, 478, 16, 400],⟨areaIndex (0,8,9),true,(6111/15625)⟩⟩,
   .regular ⟨.polynomial 125,[491, 0, 483, 55, 43, 493, 60],⟨areaIndex (0,1,9),true,(671639/1000000)⟩⟩, .regular ⟨.polynomial 126,[489, 1, 471, 0, 17, 41, 70],⟨areaIndex (0,4,9),true,(7502/15625)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(7502/15625)⟩, ⟨areaIndex (0,1,9),true,(671639/1000000)⟩, ⟨areaIndex (0,8,9),true,(6111/15625)⟩,
   ⟨areaIndex (0,4,7),true,(144493/500000)⟩, ⟨areaIndex (2,5,9),true,(163599/250000)⟩, ⟨areaIndex (2,4,9),true,(214847/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(265103/1000000)⟩, ⟨areaIndex (0,4,7),false,(319961/1000000)⟩, ⟨areaIndex (0,4,5),true,(546107/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(862031/1000000)⟩, ⟨areaIndex (0,1,4),true,(148439/200000)⟩, ⟨areaIndex (0,3,7),false,(136491/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 127,[477, 2, 14, 34, 99, 495, 52],⟨areaIndex (0,2,9),true,(143971/250000)⟩⟩, .regular ⟨.polynomial 128,[54, 14, 9, 47, 97, 491, 452],⟨areaIndex (0,2,4),true,(382343/500000)⟩⟩,
   .regular ⟨.polynomial 129,[98, 29, 479, 15, 37, 48, 453],⟨areaIndex (0,2,7),true,(7929/31250)⟩⟩, .regular ⟨.polynomial 130,[95, 49, 17, 493, 18, 30, 27],⟨areaIndex (1,3,8),true,(384783/1000000)⟩⟩,
   .regular ⟨.polynomial 131,[9, 36, 4, 497, 3, 29, 13],⟨areaIndex (1,7,9),true,(285187/1000000)⟩⟩, .regular ⟨.polynomial 132,[42, 490, 477, 37, 504, 32, 78],⟨areaIndex (1,4,7),true,(250527/1000000)⟩⟩,
   .regular ⟨.polynomial 133,[43, 1, 477, 38, 48, 0, 86],⟨areaIndex (0,4,9),true,(251117/500000)⟩⟩, .regular ⟨.polynomial 134,[5, 492, 10, 52, 4, 25, 31],⟨areaIndex (0,1,8),true,(288869/500000)⟩⟩,
   .regular ⟨.polynomial 135,[13, 0, 1, 53, 7, 26, 17],⟨areaIndex (1,8,9),true,(406189/1000000)⟩⟩, .regular ⟨.polynomial 136,[46, 0, 480, 1, 51, 27, 80],⟨areaIndex (0,4,9),true,(133813/250000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 495, 60, 55, 487, 6, 75],⟨areaIndex (2,3,7),true,(162349/500000)⟩⟩, .regular ⟨.polynomial 137,[14, 492, 506, 47, 1, 0, 23],⟨areaIndex (4,7,9),true,(259393/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(259393/1000000)⟩, ⟨areaIndex (2,3,7),true,(162349/500000)⟩, ⟨areaIndex (0,4,9),true,(133813/250000)⟩,
   ⟨areaIndex (1,8,9),true,(406189/1000000)⟩, ⟨areaIndex (0,1,8),true,(288869/500000)⟩, ⟨areaIndex (0,4,9),true,(251117/500000)⟩,
   ⟨areaIndex (1,4,7),true,(250527/1000000)⟩, ⟨areaIndex (1,7,9),true,(285187/1000000)⟩, ⟨areaIndex (1,3,8),true,(384783/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7929/31250)⟩, ⟨areaIndex (0,2,4),true,(382343/500000)⟩, ⟨areaIndex (0,2,9),true,(143971/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 22,[0, 108, 507, 65, 2, 489, 456],⟨areaIndex (0,4,7),true,(66373/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(66373/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 20)
    (index := areaIndex (0,4,7)) (low := (66373/200000))
    (high := (319961/1000000)) hb39
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABFH.RmppppStage0
