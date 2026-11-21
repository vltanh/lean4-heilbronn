module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((350851/500000),(881577/1000000)), ((563917/1000000),(907/1000)), ((350851/500000),(881577/1000000)), ((563917/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((284847/1000000),(687953/1000000)), ((106511/500000),(327533/500000)), ((21133/200000),(67233/125000)), ((89267/200000),(223627/250000)), ((843659/1000000),(1)), ((119863/1000000),(18601/31250))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(346890852153/500000000000)⟩, ⟨areaIndex (2,5,9),false,(11187085701/15625000000)⟩, ⟨areaIndex (2,4,9),false,(149149/500000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(117400696413/500000000000)⟩, ⟨areaIndex (2,3,5),false,(467370857/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(149149/500000)⟩, ⟨areaIndex (1,8,9),false,(7999808339/10000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,9),false,(31078436521/50000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,4),false,(9865675473/12500000000)⟩,
   ⟨areaIndex (0,1,3),false,(407671031323/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(350851/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(22369/200000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,4),true,(350851/500000)⟩,
   ⟨areaIndex (0,2,3),true,(107864144977/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (346890852153/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (11187085701/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (149149/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (117400696413/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467370857/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (149149/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (7999808339/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (31078436521/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (9865675473/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (407671031323/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (350851/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (22369/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (350851/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (107864144977/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 2 3 5 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 4 2 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 5 0 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 1 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 8 1 4 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 2 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 3 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (4,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 7 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 9 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,1,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,4,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,5,7,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .six 7 8 0 2 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 41, 21],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 33, 22],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 54, 61, 58, 16],⟨areaIndex (0,2,5),true,(57779/500000)⟩⟩, .regular ⟨.polynomial 3,[63, 46, 62, 50, 17],⟨areaIndex (1,2,5),true,(47477/500000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 37, 60, 49, 15],⟨areaIndex (1,2,4),true,(14863/125000)⟩⟩, .regular ⟨.polynomial 5,[61, 37, 2, 39, 8],⟨areaIndex (0,2,8),true,(27649/250000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 36, 0, 41, 4],⟨areaIndex (0,2,7),true,(21721/200000)⟩⟩, .regular ⟨.polynomial 7,[3, 44, 52, 45, 8],⟨areaIndex (1,2,3),true,(102479/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 39, 45, 44, 13],⟨areaIndex (2,4,9),true,(2629/25000)⟩⟩, .regular ⟨.polynomial 9,[45, 39, 44, 41, 7],⟨areaIndex (2,5,7),true,(106253/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 35, 47, 38, 16],⟨areaIndex (3,5,9),true,(122681/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 33, 53, 47, 19],⟨areaIndex (2,4,7),true,(22331/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(22331/200000)⟩, ⟨areaIndex (3,5,9),true,(122681/500000)⟩, ⟨areaIndex (2,5,7),true,(106253/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(2629/25000)⟩, ⟨areaIndex (1,2,3),true,(102479/1000000)⟩, ⟨areaIndex (0,2,7),true,(21721/200000)⟩,
   ⟨areaIndex (0,2,8),true,(27649/250000)⟩, ⟨areaIndex (1,2,4),true,(14863/125000)⟩, ⟨areaIndex (1,2,5),true,(47477/500000)⟩,
   ⟨areaIndex (0,2,5),true,(57779/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 34, 55, 2, 15],⟨areaIndex (1,5,7),true,(22739/200000)⟩⟩, .regular ⟨.polynomial 13,[56, 31, 0, 34, 13],⟨areaIndex (1,5,8),true,(108269/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 32, 4, 35, 14],⟨areaIndex (2,5,8),true,(6769/62500)⟩⟩, .regular ⟨.polynomial 15,[53, 57, 39, 10, 5, 59, 23],⟨areaIndex (2,3,7),true,(25677/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 11, 47, 60, 53, 59, 21],⟨areaIndex (1,4,9),true,(143703/1000000)⟩⟩, .regular ⟨.polynomial 17,[35, 12, 47, 60, 2, 59, 16],⟨areaIndex (2,5,7),true,(123167/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 0, 45, 15, 72, 54, 23],⟨areaIndex (0,4,7),true,(24263/250000)⟩⟩, .regular ⟨.polynomial 19,[63, 1, 46, 15, 61, 57, 22],⟨areaIndex (1,3,7),true,(25891/250000)⟩⟩,
   .regular ⟨.polynomial 20,[63, 50, 42, 66, 62, 5, 18],⟨areaIndex (1,5,7),true,(36143/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 39, 64, 51, 17, 41, 24],⟨areaIndex (1,7,8),true,(23943/250000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 38, 47, 52, 59, 42, 24],⟨areaIndex (3,7,8),true,(94909/1000000)⟩⟩, .regular ⟨.polynomial 23,[81, 77, 3],⟨areaIndex (0,1,3),true,(72391/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(72391/250000)⟩, ⟨areaIndex (3,7,8),true,(94909/1000000)⟩, ⟨areaIndex (1,7,8),true,(23943/250000)⟩,
   ⟨areaIndex (1,5,7),true,(36143/250000)⟩, ⟨areaIndex (1,3,7),true,(25891/250000)⟩, ⟨areaIndex (0,4,7),true,(24263/250000)⟩,
   ⟨areaIndex (2,5,7),true,(123167/1000000)⟩, ⟨areaIndex (1,4,9),true,(143703/1000000)⟩, ⟨areaIndex (2,3,7),true,(25677/200000)⟩,
   ⟨areaIndex (2,5,8),true,(6769/62500)⟩, ⟨areaIndex (1,5,8),true,(108269/1000000)⟩, ⟨areaIndex (1,5,7),true,(22739/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[32, 10, 45],⟨areaIndex (1,4,8),false,(170077/250000)⟩⟩, .regular ⟨.polynomial 25,[9, 55, 2],⟨areaIndex (2,3,8),true,(158147/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 56, 46],⟨areaIndex (2,4,8),true,(59531/200000)⟩⟩, .regular ⟨.polynomial 27,[50, 4, 45],⟨areaIndex (3,5,7),true,(280909/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20],⟨areaIndex (1,2,5),true,(102479/1000000)⟩⟩, .regular ⟨.polynomial 29,[81],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 30,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[46, 74, 13, 90, 89, 24, 71],⟨areaIndex (2,3,7),true,(71561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[46, 0, 87, 26, 84, 6, 59],⟨areaIndex (4,7,8),true,(22923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[46, 22, 15, 27, 87, 71, 59],⟨areaIndex (3,7,9),true,(116557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 56, 85, 86, 89, 62, 7],⟨areaIndex (3,7,8),true,(57761/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(57761/500000)⟩, ⟨areaIndex (3,7,9),true,(116557/1000000)⟩, ⟨areaIndex (4,7,8),true,(22923/200000)⟩,
   ⟨areaIndex (2,3,7),true,(71561/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(102479/1000000)⟩, ⟨areaIndex (3,5,7),true,(280909/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(59531/200000)⟩, ⟨areaIndex (2,3,8),true,(158147/500000)⟩, ⟨areaIndex (1,4,8),false,(170077/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[45, 55, 84, 17, 96, 31, 81],⟨areaIndex (1,2,7),true,(95737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[45, 59, 16, 79, 29, 76, 75],⟨areaIndex (2,3,7),true,(83747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[13, 4, 16, 80, 83, 29, 67],⟨areaIndex (2,7,9),true,(60069/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[46, 55, 79, 17, 83, 65, 64],⟨areaIndex (3,4,7),true,(99109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[9, 12, 22, 2, 9],⟨areaIndex (3,5,7),false,(616339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[10, 13, 23, 3, 44, 9],⟨areaIndex (4,5,7),false,(640617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 65, 27, 16, 102, 18, 101],⟨areaIndex (0,1,8),true,(116471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[12, 66, 28, 17, 38, 87, 51],⟨areaIndex (1,4,8),false,(82043/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 67, 29, 18, 13],⟨areaIndex (2,3,8),false,(22053/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[14, 68, 30, 19, 84, 48],⟨areaIndex (2,4,8),false,(26871/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[15, 69, 31, 20, 50, 47],⟨areaIndex (2,8,9),false,(117021/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 11, 77, 9, 107, 23, 4],⟨areaIndex (0,1,7),true,(62237/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(62237/500000)⟩, ⟨areaIndex (2,8,9),false,(117021/200000)⟩, ⟨areaIndex (2,4,8),false,(26871/40000)⟩,
   ⟨areaIndex (2,3,8),false,(22053/31250)⟩, ⟨areaIndex (1,4,8),false,(82043/125000)⟩, ⟨areaIndex (0,1,8),true,(116471/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(640617/1000000)⟩, ⟨areaIndex (3,5,7),false,(616339/1000000)⟩, ⟨areaIndex (3,4,7),true,(99109/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(60069/500000)⟩, ⟨areaIndex (2,3,7),true,(83747/500000)⟩, ⟨areaIndex (1,2,7),true,(95737/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[51, 70, 30, 36, 104, 18],⟨areaIndex (0,2,7),true,(33343/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 15, 79, 37, 20, 92, 35],⟨areaIndex (1,5,7),true,(185331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 66, 11, 80, 20, 100, 99],⟨areaIndex (0,5,7),true,(152127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[4, 67, 12, 81, 46, 7, 34],⟨areaIndex (1,4,7),false,(202979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[5, 68, 13, 82, 6, 43],⟨areaIndex (2,4,7),false,(441509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, true⟩,[12, 71, 17, 76, 97, 61, 1],⟨areaIndex (1,4,8),false,(327413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[13, 72, 18, 77, 93, 57, 1],⟨areaIndex (2,4,8),false,(166071/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 73, 19, 78, 93, 37],⟨areaIndex (2,5,8),true,(123303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 74, 22, 77, 112, 26, 7],⟨areaIndex (0,2,8),true,(60483/250000)⟩⟩, .regular ⟨.polynomial 31,[35, 75],⟨areaIndex (1,4,5),true,(347811/500000)⟩⟩,
   .regular ⟨.polynomial 32,[112, 106, 23],⟨areaIndex (0,3,9),true,(302557/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 107, 76],⟨areaIndex (0,5,9),true,(338127/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(338127/1000000)⟩, ⟨areaIndex (0,3,9),true,(302557/1000000)⟩, ⟨areaIndex (1,4,5),true,(347811/500000)⟩,
   ⟨areaIndex (0,2,8),true,(60483/250000)⟩, ⟨areaIndex (2,5,8),true,(123303/1000000)⟩, ⟨areaIndex (2,4,8),false,(166071/250000)⟩,
   ⟨areaIndex (1,4,8),false,(327413/500000)⟩, ⟨areaIndex (2,4,7),false,(441509/1000000)⟩, ⟨areaIndex (1,4,7),false,(202979/500000)⟩,
   ⟨areaIndex (0,5,7),true,(152127/1000000)⟩, ⟨areaIndex (1,5,7),true,(185331/1000000)⟩, ⟨areaIndex (0,2,7),true,(33343/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[68, 102, 10],⟨areaIndex (4,5,7),false,(301623/500000)⟩⟩, .regular ⟨.polynomial 35,[30, 5, 84],⟨areaIndex (2,3,8),false,(690697/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 92, 26],⟨areaIndex (2,3,8),true,(23501/62500)⟩⟩, .regular ⟨.polynomial 37,[45, 24, 80],⟨areaIndex (2,5,9),true,(67261/200000)⟩⟩,
   .regular ⟨.polynomial 38,[94, 25, 80],⟨areaIndex (2,8,9),true,(153069/500000)⟩⟩, .regular ⟨.polynomial 39,[88, 29, 83],⟨areaIndex (3,5,7),true,(150761/500000)⟩⟩,
   .regular ⟨.polynomial 40,[87, 32, 84],⟨areaIndex (4,5,7),true,(60123/200000)⟩⟩, .regular ⟨.polynomial 41,[127, 103, 37, 62, 79],⟨areaIndex (1,2,5),true,(22331/200000)⟩⟩,
   .regular ⟨.polynomial 4,[128, 59, 124, 113, 79],⟨areaIndex (1,2,4),true,(120723/1000000)⟩⟩, .regular ⟨.polynomial 6,[125, 99, 12, 57, 14],⟨areaIndex (0,2,7),true,(138903/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 107, 115, 108, 71],⟨areaIndex (1,2,3),true,(104649/1000000)⟩⟩, .regular ⟨.polynomial 8,[110, 7, 108, 107, 40],⟨areaIndex (2,4,9),true,(115859/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(115859/1000000)⟩, ⟨areaIndex (1,2,3),true,(104649/1000000)⟩, ⟨areaIndex (0,2,7),true,(138903/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(120723/1000000)⟩, ⟨areaIndex (1,2,5),true,(22331/200000)⟩, ⟨areaIndex (4,5,7),true,(60123/200000)⟩,
   ⟨areaIndex (3,5,7),true,(150761/500000)⟩, ⟨areaIndex (2,8,9),true,(153069/500000)⟩, ⟨areaIndex (2,5,9),true,(67261/200000)⟩,
   ⟨areaIndex (2,3,8),true,(23501/62500)⟩, ⟨areaIndex (2,3,8),false,(690697/1000000)⟩, ⟨areaIndex (4,5,7),false,(301623/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[110, 102, 34, 16, 10],⟨areaIndex (2,5,7),true,(24669/200000)⟩⟩, .regular ⟨.polynomial 11,[4, 6, 115, 109, 81],⟨areaIndex (2,4,7),true,(11519/100000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 92, 24, 95, 13],⟨areaIndex (1,5,8),true,(33953/250000)⟩⟩, .regular ⟨.polynomial 14,[111, 93, 2, 96, 14],⟨areaIndex (2,5,8),true,(63597/500000)⟩⟩,
   .regular ⟨.polynomial 17,[94, 7, 106, 18, 0, 118, 22],⟨areaIndex (2,5,7),true,(134003/1000000)⟩⟩, .regular ⟨.polynomial 43,[116, 27, 105, 40, 115, 119, 80],⟨areaIndex (1,3,7),true,(108207/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[133, 1, 38, 48, 132, 114, 47],⟨areaIndex (0,4,7),true,(60043/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 97, 21, 109, 11, 45, 82],⟨areaIndex (1,7,8),true,(50317/500000)⟩⟩,
   .regular ⟨.polynomial 44,[119, 97, 108, 41, 116, 45, 49],⟨areaIndex (4,7,9),true,(22927/200000)⟩⟩, .regular ⟨.polynomial 45,[33, 2, 123],⟨areaIndex (0,1,4),true,(8439/25000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 7, 103],⟨areaIndex (1,4,8),false,(130553/200000)⟩⟩, .regular ⟨.polynomial 46,[125, 3, 49],⟨areaIndex (1,4,8),true,(308249/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(308249/1000000)⟩, ⟨areaIndex (1,4,8),false,(130553/200000)⟩, ⟨areaIndex (0,1,4),true,(8439/25000)⟩,
   ⟨areaIndex (4,7,9),true,(22927/200000)⟩, ⟨areaIndex (1,7,8),true,(50317/500000)⟩, ⟨areaIndex (0,4,7),true,(60043/500000)⟩,
   ⟨areaIndex (1,3,7),true,(108207/1000000)⟩, ⟨areaIndex (2,5,7),true,(134003/1000000)⟩, ⟨areaIndex (2,5,8),true,(63597/500000)⟩,
   ⟨areaIndex (1,5,8),true,(33953/250000)⟩, ⟨areaIndex (2,4,7),true,(11519/100000)⟩, ⟨areaIndex (2,5,7),true,(24669/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[10, 114, 50],⟨areaIndex (2,4,8),true,(64561/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[100, 7, 139, 37, 136, 1, 111],⟨areaIndex (4,7,8),true,(117551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[98, 12, 7, 16, 27, 123, 111],⟨areaIndex (3,7,9),true,(120381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[97, 108, 137, 138, 141, 47, 21],⟨areaIndex (3,7,8),true,(4749/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[97, 7, 136, 9, 148, 19, 133],⟨areaIndex (1,2,7),true,(95929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[97, 22, 39, 131, 18, 128, 127],⟨areaIndex (2,3,7),true,(42429/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[7, 4, 10, 132, 135, 18, 25],⟨areaIndex (2,7,9),true,(12689/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[60, 114, 15, 28, 22, 135, 99],⟨areaIndex (1,4,8),false,(126953/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[61, 115, 16, 29, 131, 95],⟨areaIndex (2,4,8),false,(162737/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[62, 116, 17, 30, 97, 94],⟨areaIndex (2,8,9),false,(575083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[97, 27, 17, 20, 150, 64],⟨areaIndex (0,2,7),true,(35779/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[98, 116, 19, 10, 155, 13, 154],⟨areaIndex (0,1,8),true,(25657/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(25657/200000)⟩, ⟨areaIndex (0,2,7),true,(35779/250000)⟩, ⟨areaIndex (2,8,9),false,(575083/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(162737/250000)⟩, ⟨areaIndex (1,4,8),false,(126953/200000)⟩, ⟨areaIndex (2,7,9),true,(12689/100000)⟩,
   ⟨areaIndex (2,3,7),true,(42429/250000)⟩, ⟨areaIndex (1,2,7),true,(95929/1000000)⟩, ⟨areaIndex (3,7,8),true,(4749/40000)⟩,
   ⟨areaIndex (3,7,9),true,(120381/1000000)⟩, ⟨areaIndex (4,7,8),true,(117551/1000000)⟩, ⟨areaIndex (2,4,8),true,(64561/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 10, 126, 22, 156, 14, 0],⟨areaIndex (0,1,7),true,(134183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 11, 127, 23, 29, 39, 22],⟨areaIndex (1,5,7),true,(623/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 114, 7, 128, 68, 148, 38],⟨areaIndex (0,5,7),true,(1017/6250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[38, 117, 13, 120, 17, 158, 2],⟨areaIndex (0,1,8),true,(137051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[39, 118, 14, 121, 156, 70, 5],⟨areaIndex (0,2,8),true,(255709/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 119],⟨areaIndex (1,4,5),true,(175121/250000)⟩⟩,
   .regular ⟨.polynomial 32,[156, 150, 15],⟨areaIndex (0,3,9),true,(306381/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 151, 120],⟨areaIndex (0,5,9),true,(4359/12500)⟩⟩,
   .regular ⟨.polynomial 34,[112, 146, 6],⟨areaIndex (4,5,7),false,(589217/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 135, 17],⟨areaIndex (2,3,8),true,(381441/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 15, 123],⟨areaIndex (2,5,9),true,(353893/1000000)⟩⟩, .regular ⟨.polynomial 38,[137, 16, 123],⟨areaIndex (2,8,9),true,(31289/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(31289/100000)⟩, ⟨areaIndex (2,5,9),true,(353893/1000000)⟩, ⟨areaIndex (2,3,8),true,(381441/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(589217/1000000)⟩, ⟨areaIndex (0,5,9),true,(4359/12500)⟩, ⟨areaIndex (0,3,9),true,(306381/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(175121/250000)⟩, ⟨areaIndex (0,2,8),true,(255709/1000000)⟩, ⟨areaIndex (0,1,8),true,(137051/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(1017/6250)⟩, ⟨areaIndex (1,5,7),true,(623/3125)⟩, ⟨areaIndex (0,1,7),true,(134183/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[131, 20, 126],⟨areaIndex (3,5,7),true,(12189/40000)⟩⟩, .regular ⟨.polynomial 40,[130, 23, 127],⟨areaIndex (4,5,7),true,(303551/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[170, 146, 80, 41, 122],⟨areaIndex (1,2,5),true,(11223/100000)⟩⟩, .regular ⟨.polynomial 4,[171, 39, 167, 156, 122],⟨areaIndex (1,2,4),true,(30581/250000)⟩⟩,
   .regular ⟨.polynomial 6,[168, 142, 11, 38, 19],⟨areaIndex (0,2,7),true,(291/2000)⟩⟩, .regular ⟨.polynomial 7,[2, 150, 158, 151, 114],⟨areaIndex (1,2,3),true,(104723/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[153, 7, 151, 150, 83],⟨areaIndex (2,4,9),true,(23631/200000)⟩⟩, .regular ⟨.polynomial 11,[3, 5, 157, 151, 123],⟨areaIndex (2,4,7),true,(116143/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 134, 18, 137, 11],⟨areaIndex (1,5,8),true,(35507/250000)⟩⟩, .regular ⟨.polynomial 14,[153, 135, 40, 138, 12],⟨areaIndex (2,5,8),true,(2061/15625)⟩⟩,
   .regular ⟨.polynomial 17,[136, 6, 148, 16, 0, 160, 26],⟨areaIndex (2,5,7),true,(1119/8000)⟩⟩, .regular ⟨.polynomial 43,[158, 21, 147, 30, 157, 161, 122],⟨areaIndex (1,3,7),true,(110111/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(110111/1000000)⟩, ⟨areaIndex (2,5,7),true,(1119/8000)⟩, ⟨areaIndex (2,5,8),true,(2061/15625)⟩,
   ⟨areaIndex (1,5,8),true,(35507/250000)⟩, ⟨areaIndex (2,4,7),true,(116143/1000000)⟩, ⟨areaIndex (2,4,9),true,(23631/200000)⟩,
   ⟨areaIndex (1,2,3),true,(104723/1000000)⟩, ⟨areaIndex (0,2,7),true,(291/2000)⟩, ⟨areaIndex (1,2,4),true,(30581/250000)⟩,
   ⟨areaIndex (1,2,5),true,(11223/100000)⟩, ⟨areaIndex (4,5,7),true,(303551/1000000)⟩, ⟨areaIndex (3,5,7),true,(12189/40000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[175, 1, 80, 90, 174, 156, 89],⟨areaIndex (0,4,7),true,(120859/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 139, 19, 151, 10, 35, 124],⟨areaIndex (1,7,8),true,(20353/200000)⟩⟩,
   .regular ⟨.polynomial 44,[161, 139, 150, 31, 158, 35, 91],⟨areaIndex (4,7,9),true,(59143/500000)⟩⟩, .regular ⟨.polynomial 45,[26, 2, 165],⟨areaIndex (0,1,4),true,(174021/500000)⟩⟩,
   .regular ⟨.polynomial 46,[166, 2, 38],⟨areaIndex (1,4,8),true,(78079/250000)⟩⟩, .regular ⟨.polynomial 47,[6, 34, 142],⟨areaIndex (2,5,9),true,(71953/200000)⟩⟩,
   .regular ⟨.polynomial 48,[0],⟨areaIndex (4,5,9),false,(128047/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[142, 7, 181, 30, 178, 2, 153],⟨areaIndex (4,7,8),true,(23603/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[140, 12, 7, 15, 25, 165, 153],⟨areaIndex (3,7,9),true,(121111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[139, 150, 179, 180, 183, 89, 20],⟨areaIndex (3,7,8),true,(119109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[139, 7, 178, 9, 190, 18, 175],⟨areaIndex (1,2,7),true,(48049/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[139, 21, 33, 173, 17, 170, 169],⟨areaIndex (2,3,7),true,(33997/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(33997/200000)⟩, ⟨areaIndex (1,2,7),true,(48049/500000)⟩, ⟨areaIndex (3,7,8),true,(119109/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(121111/1000000)⟩, ⟨areaIndex (4,7,8),true,(23603/200000)⟩, ⟨areaIndex (4,5,9),false,(128047/200000)⟩,
   ⟨areaIndex (2,5,9),true,(71953/200000)⟩, ⟨areaIndex (1,4,8),true,(78079/250000)⟩, ⟨areaIndex (0,1,4),true,(174021/500000)⟩,
   ⟨areaIndex (4,7,9),true,(59143/500000)⟩, ⟨areaIndex (1,7,8),true,(20353/200000)⟩, ⟨areaIndex (0,4,7),true,(120859/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[40, 4, 10, 174, 177, 17, 24],⟨areaIndex (2,7,9),true,(129249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[102, 156, 15, 27, 21, 177, 141],⟨areaIndex (1,4,8),false,(629267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[103, 157, 16, 28, 173, 137],⟨areaIndex (2,4,8),false,(129151/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[104, 158, 17, 29, 139, 136],⟨areaIndex (2,8,9),false,(114517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[139, 26, 17, 20, 192, 106],⟨areaIndex (0,2,7),true,(148091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 9, 167, 21, 197, 13, 37],⟨areaIndex (0,1,7),true,(137653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 10, 168, 22, 27, 36, 21],⟨areaIndex (1,5,7),true,(50577/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 155, 6, 169, 109, 189, 35],⟨areaIndex (0,5,7),true,(20593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[35, 158, 12, 161, 16, 199, 2],⟨areaIndex (0,1,8),true,(70151/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[36, 159, 13, 162, 197, 111, 4],⟨areaIndex (0,2,8),true,(26169/100000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 160],⟨areaIndex (1,4,5),true,(140323/200000)⟩⟩, .regular ⟨.polynomial 32,[197, 191, 14],⟨areaIndex (0,3,9),true,(307111/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(307111/1000000)⟩, ⟨areaIndex (1,4,5),true,(140323/200000)⟩, ⟨areaIndex (0,2,8),true,(26169/100000)⟩,
   ⟨areaIndex (0,1,8),true,(70151/500000)⟩, ⟨areaIndex (0,5,7),true,(20593/125000)⟩, ⟨areaIndex (1,5,7),true,(50577/250000)⟩,
   ⟨areaIndex (0,1,7),true,(137653/1000000)⟩, ⟨areaIndex (0,2,7),true,(148091/1000000)⟩, ⟨areaIndex (2,8,9),false,(114517/200000)⟩,
   ⟨areaIndex (2,4,8),false,(129151/200000)⟩, ⟨areaIndex (1,4,8),false,(629267/1000000)⟩, ⟨areaIndex (2,7,9),true,(129249/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[4, 192, 161],⟨areaIndex (0,5,9),true,(43843/125000)⟩⟩, .regular ⟨.polynomial 34,[153, 187, 6],⟨areaIndex (4,5,7),false,(586269/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 176, 16],⟨areaIndex (2,3,8),true,(191047/500000)⟩⟩, .regular ⟨.polynomial 37,[28, 14, 164],⟨areaIndex (2,5,9),true,(90531/250000)⟩⟩,
   .regular ⟨.polynomial 38,[178, 15, 164],⟨areaIndex (2,8,9),true,(315249/1000000)⟩⟩, .regular ⟨.polynomial 39,[172, 19, 167],⟨areaIndex (3,5,7),true,(305109/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[171, 22, 168],⟨areaIndex (4,5,7),true,(60803/200000)⟩⟩, .regular ⟨.polynomial 41,[211, 187, 121, 39, 163],⟨areaIndex (1,2,5),true,(112737/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[212, 37, 208, 197, 163],⟨areaIndex (1,2,4),true,(30667/250000)⟩⟩, .regular ⟨.polynomial 6,[209, 183, 11, 37, 18],⟨areaIndex (0,2,7),true,(148123/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 191, 199, 192, 155],⟨areaIndex (1,2,3),true,(104789/1000000)⟩⟩, .regular ⟨.polynomial 8,[194, 7, 192, 191, 124],⟨areaIndex (2,4,9),true,(11923/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(11923/100000)⟩, ⟨areaIndex (1,2,3),true,(104789/1000000)⟩, ⟨areaIndex (0,2,7),true,(148123/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(30667/250000)⟩, ⟨areaIndex (1,2,5),true,(112737/1000000)⟩, ⟨areaIndex (4,5,7),true,(60803/200000)⟩,
   ⟨areaIndex (3,5,7),true,(305109/1000000)⟩, ⟨areaIndex (2,8,9),true,(315249/1000000)⟩, ⟨areaIndex (2,5,9),true,(90531/250000)⟩,
   ⟨areaIndex (2,3,8),true,(191047/500000)⟩, ⟨areaIndex (4,5,7),false,(586269/1000000)⟩, ⟨areaIndex (0,5,9),true,(43843/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[3, 5, 198, 192, 164],⟨areaIndex (2,4,7),true,(58163/500000)⟩⟩, .regular ⟨.polynomial 49,[193, 182, 1, 185, 30],⟨areaIndex (2,3,4),true,(119247/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 176, 19, 179, 12],⟨areaIndex (1,5,8),true,(143389/1000000)⟩⟩, .regular ⟨.polynomial 14,[195, 177, 40, 180, 13],⟨areaIndex (2,5,8),true,(133499/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[178, 7, 190, 17, 0, 202, 26],⟨areaIndex (2,5,7),true,(141551/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 22, 189, 30, 199, 203, 164],⟨areaIndex (1,3,7),true,(55357/500000)⟩⟩,
   .regular ⟨.polynomial 18,[217, 1, 122, 132, 216, 198, 131],⟨areaIndex (0,4,7),true,(3027/25000)⟩⟩, .regular ⟨.polynomial 21,[10, 181, 20, 193, 11, 35, 166],⟨areaIndex (1,7,8),true,(102047/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 181, 192, 31, 200, 35, 133],⟨areaIndex (4,7,9),true,(119177/1000000)⟩⟩, .regular ⟨.polynomial 45,[27, 2, 207],⟨areaIndex (0,1,4),true,(351733/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[208, 2, 38],⟨areaIndex (1,4,8),true,(156531/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 34, 184],⟨areaIndex (2,5,9),true,(1819/5000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(1819/5000)⟩, ⟨areaIndex (1,4,8),true,(156531/500000)⟩, ⟨areaIndex (0,1,4),true,(351733/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(119177/1000000)⟩, ⟨areaIndex (1,7,8),true,(102047/1000000)⟩, ⟨areaIndex (0,4,7),true,(3027/25000)⟩,
   ⟨areaIndex (1,3,7),true,(55357/500000)⟩, ⟨areaIndex (2,5,7),true,(141551/1000000)⟩, ⟨areaIndex (2,5,8),true,(133499/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(143389/1000000)⟩, ⟨areaIndex (2,3,4),true,(119247/1000000)⟩, ⟨areaIndex (2,4,7),true,(58163/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 48,[0],⟨areaIndex (4,5,9),false,(3181/5000)⟩⟩, .regular ⟨.polynomial 50,[11],⟨areaIndex (2,4,5),false,(880753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[185, 8, 224, 32, 221, 3, 196],⟨areaIndex (4,7,8),true,(1181/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[183, 14, 8, 17, 27, 208, 196],⟨areaIndex (3,7,9),true,(30313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[182, 193, 222, 223, 226, 132, 22],⟨areaIndex (3,7,8),true,(23831/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[182, 8, 221, 10, 233, 20, 218],⟨areaIndex (1,2,7),true,(48067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[182, 23, 35, 216, 19, 16, 212],⟨areaIndex (2,3,7),true,(21283/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[41, 4, 11, 217, 220, 19, 26],⟨areaIndex (2,7,9),true,(1301/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[145, 199, 16, 29, 23, 220, 184],⟨areaIndex (1,4,8),false,(313713/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[146, 200, 17, 30, 19, 7],⟨areaIndex (2,4,8),false,(643257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[147, 201, 18, 31, 182, 179],⟨areaIndex (2,8,9),false,(571739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 28, 18, 22, 235, 149],⟨areaIndex (0,2,7),true,(149623/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(149623/1000000)⟩, ⟨areaIndex (2,8,9),false,(571739/1000000)⟩, ⟨areaIndex (2,4,8),false,(643257/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(313713/500000)⟩, ⟨areaIndex (2,7,9),true,(1301/10000)⟩, ⟨areaIndex (2,3,7),true,(21283/125000)⟩,
   ⟨areaIndex (1,2,7),true,(48067/500000)⟩, ⟨areaIndex (3,7,8),true,(23831/200000)⟩, ⟨areaIndex (3,7,9),true,(30313/250000)⟩,
   ⟨areaIndex (4,7,8),true,(1181/10000)⟩, ⟨areaIndex (2,4,5),false,(880753/1000000)⟩, ⟨areaIndex (4,5,9),false,(3181/5000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 9, 210, 23, 240, 14, 39],⟨areaIndex (0,1,7),true,(1737/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 10, 211, 24, 29, 38, 22],⟨areaIndex (1,5,7),true,(101709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 198, 6, 212, 152, 232, 37],⟨areaIndex (0,5,7),true,(8259/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[37, 201, 12, 204, 17, 242, 2],⟨areaIndex (0,1,8),true,(141333/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 202],⟨areaIndex (1,4,5),true,(701897/1000000)⟩⟩, .regular ⟨.polynomial 32,[239, 233, 13],⟨areaIndex (0,3,9),true,(76813/250000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 234, 203],⟨areaIndex (0,5,9),true,(17559/50000)⟩⟩, .regular ⟨.polynomial 34,[195, 229, 5],⟨areaIndex (4,5,7),false,(585159/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 218, 15],⟨areaIndex (2,3,8),true,(382419/1000000)⟩⟩, .regular ⟨.polynomial 37,[28, 13, 206],⟨areaIndex (2,5,9),true,(364651/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[220, 14, 206],⟨areaIndex (2,8,9),true,(3161/10000)⟩⟩, .regular ⟨.polynomial 39,[214, 18, 209],⟨areaIndex (3,5,7),true,(61031/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(61031/200000)⟩, ⟨areaIndex (2,8,9),true,(3161/10000)⟩, ⟨areaIndex (2,5,9),true,(364651/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(382419/1000000)⟩, ⟨areaIndex (4,5,7),false,(585159/1000000)⟩, ⟨areaIndex (0,5,9),true,(17559/50000)⟩,
   ⟨areaIndex (0,3,9),true,(76813/250000)⟩, ⟨areaIndex (1,4,5),true,(701897/1000000)⟩, ⟨areaIndex (0,1,8),true,(141333/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(8259/50000)⟩, ⟨areaIndex (1,5,7),true,(101709/500000)⟩, ⟨areaIndex (0,1,7),true,(1737/12500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[213, 21, 210],⟨areaIndex (4,5,7),true,(3041/10000)⟩⟩, .regular ⟨.polynomial 41,[253, 229, 163, 40, 205],⟨areaIndex (1,2,5),true,(56423/500000)⟩⟩,
   .regular ⟨.polynomial 4,[254, 38, 250, 239, 205],⟨areaIndex (1,2,4),true,(122829/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 232, 240, 233, 196],⟨areaIndex (1,2,3),true,(104803/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 6, 233, 232, 165],⟨areaIndex (2,4,9),true,(119891/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 239, 233, 205],⟨areaIndex (2,4,7),true,(58197/500000)⟩⟩,
   .regular ⟨.polynomial 49,[234, 223, 1, 226, 29],⟨areaIndex (2,3,4),true,(1201/10000)⟩⟩, .regular ⟨.polynomial 13,[14, 217, 17, 220, 11],⟨areaIndex (1,5,8),true,(71941/500000)⟩⟩,
   .regular ⟨.polynomial 14,[236, 218, 39, 221, 12],⟨areaIndex (2,5,8),true,(134019/1000000)⟩⟩, .regular ⟨.polynomial 17,[219, 6, 231, 16, 0, 243, 24],⟨areaIndex (2,5,7),true,(142109/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 20, 230, 28, 240, 244, 32],⟨areaIndex (1,3,7),true,(111169/1000000)⟩⟩, .regular ⟨.polynomial 18,[258, 1, 163, 173, 257, 239, 172],⟨areaIndex (0,4,7),true,(60577/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(60577/500000)⟩, ⟨areaIndex (1,3,7),true,(111169/1000000)⟩, ⟨areaIndex (2,5,7),true,(142109/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(134019/1000000)⟩, ⟨areaIndex (1,5,8),true,(71941/500000)⟩, ⟨areaIndex (2,3,4),true,(1201/10000)⟩,
   ⟨areaIndex (2,4,7),true,(58197/500000)⟩, ⟨areaIndex (2,4,9),true,(119891/1000000)⟩, ⟨areaIndex (1,2,3),true,(104803/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(122829/1000000)⟩, ⟨areaIndex (1,2,5),true,(56423/500000)⟩, ⟨areaIndex (4,5,7),true,(3041/10000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[9, 222, 19, 234, 10, 33, 34],⟨areaIndex (1,7,8),true,(20443/200000)⟩⟩, .regular ⟨.polynomial 44,[6, 222, 233, 29, 241, 33, 174],⟨areaIndex (4,7,9),true,(119461/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 2, 248],⟨areaIndex (0,1,4),true,(176557/500000)⟩⟩, .regular ⟨.polynomial 46,[249, 2, 36],⟨areaIndex (1,4,8),true,(62663/200000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 32, 225],⟨areaIndex (2,5,9),true,(365209/1000000)⟩⟩, .regular ⟨.polynomial 48,[0],⟨areaIndex (4,5,9),false,(634791/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11],⟨areaIndex (2,4,5),false,(8799/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[226, 8, 265, 30, 262, 3, 237],⟨areaIndex (4,7,8),true,(118129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[224, 14, 8, 32, 26, 249, 237],⟨areaIndex (3,7,9),true,(121287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[223, 234, 263, 264, 267, 173, 21],⟨areaIndex (3,7,8),true,(119161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[223, 8, 262, 10, 274, 19, 259],⟨areaIndex (1,2,7),true,(96151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[223, 22, 33, 257, 19, 16, 253],⟨areaIndex (2,3,7),true,(21311/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(21311/125000)⟩, ⟨areaIndex (1,2,7),true,(96151/1000000)⟩, ⟨areaIndex (3,7,8),true,(119161/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(121287/1000000)⟩, ⟨areaIndex (4,7,8),true,(118129/1000000)⟩, ⟨areaIndex (2,4,5),false,(8799/10000)⟩,
   ⟨areaIndex (4,5,9),false,(634791/1000000)⟩, ⟨areaIndex (2,5,9),true,(365209/1000000)⟩, ⟨areaIndex (1,4,8),true,(62663/200000)⟩,
   ⟨areaIndex (0,1,4),true,(176557/500000)⟩, ⟨areaIndex (4,7,9),true,(119461/1000000)⟩, ⟨areaIndex (1,7,8),true,(20443/200000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[39, 4, 11, 258, 261, 19, 25],⟨areaIndex (2,7,9),true,(130449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[186, 240, 16, 28, 22, 261, 225],⟨areaIndex (1,4,8),false,(31341/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[187, 241, 17, 29, 19, 7],⟨areaIndex (2,4,8),false,(320959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[188, 242, 18, 30, 223, 220],⟨areaIndex (2,8,9),false,(571463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 27, 18, 22, 276, 190],⟨areaIndex (0,2,7),true,(30047/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 9, 251, 23, 281, 14, 37],⟨areaIndex (0,1,7),true,(17431/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 10, 252, 24, 28, 37, 22],⟨areaIndex (1,5,7),true,(101907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 239, 6, 253, 193, 273, 36],⟨areaIndex (0,5,7),true,(33057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[36, 242, 12, 245, 17, 283, 2],⟨areaIndex (0,1,8),true,(70861/500000)⟩⟩, .regular ⟨.polynomial 31,[20, 243],⟨areaIndex (1,4,5),true,(140413/200000)⟩⟩,
   .regular ⟨.polynomial 32,[280, 274, 13],⟨areaIndex (0,3,9),true,(307287/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 275, 244],⟨areaIndex (0,5,9),true,(70257/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(70257/200000)⟩, ⟨areaIndex (0,3,9),true,(307287/1000000)⟩, ⟨areaIndex (1,4,5),true,(140413/200000)⟩,
   ⟨areaIndex (0,1,8),true,(70861/500000)⟩, ⟨areaIndex (0,5,7),true,(33057/200000)⟩, ⟨areaIndex (1,5,7),true,(101907/500000)⟩,
   ⟨areaIndex (0,1,7),true,(17431/125000)⟩, ⟨areaIndex (0,2,7),true,(30047/200000)⟩, ⟨areaIndex (2,8,9),false,(571463/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(320959/500000)⟩, ⟨areaIndex (1,4,8),false,(31341/50000)⟩, ⟨areaIndex (2,7,9),true,(130449/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 34,[236, 270, 5],⟨areaIndex (4,5,7),false,(584763/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 259, 15],⟨areaIndex (2,3,8),true,(382649/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 13, 247],⟨areaIndex (2,5,9),true,(182779/500000)⟩⟩, .regular ⟨.polynomial 38,[261, 14, 247],⟨areaIndex (2,8,9),true,(316449/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[253, 20, 250],⟨areaIndex (4,5,7),true,(304129/1000000)⟩⟩, .regular ⟨.polynomial 41,[293, 269, 203, 38, 245],⟨areaIndex (1,2,5),true,(112897/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[294, 37, 290, 279, 245],⟨areaIndex (1,2,4),true,(122927/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 272, 280, 273, 236],⟨areaIndex (1,2,3),true,(10481/100000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 5, 273, 272, 205],⟨areaIndex (2,4,9),true,(60177/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 279, 273, 245],⟨areaIndex (2,4,7),true,(7277/62500)⟩⟩,
   .regular ⟨.polynomial 49,[274, 263, 1, 266, 28],⟨areaIndex (2,3,4),true,(24087/200000)⟩⟩, .regular ⟨.polynomial 13,[13, 257, 16, 260, 10],⟨areaIndex (1,5,8),true,(144069/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(144069/1000000)⟩, ⟨areaIndex (2,3,4),true,(24087/200000)⟩, ⟨areaIndex (2,4,7),true,(7277/62500)⟩,
   ⟨areaIndex (2,4,9),true,(60177/500000)⟩, ⟨areaIndex (1,2,3),true,(10481/100000)⟩, ⟨areaIndex (1,2,4),true,(122927/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(112897/1000000)⟩, ⟨areaIndex (4,5,7),true,(304129/1000000)⟩, ⟨areaIndex (2,8,9),true,(316449/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(182779/500000)⟩, ⟨areaIndex (2,3,8),true,(382649/1000000)⟩, ⟨areaIndex (4,5,7),false,(584763/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 14,[276, 258, 38, 261, 11],⟨areaIndex (2,5,8),true,(67099/500000)⟩⟩, .regular ⟨.polynomial 17,[259, 6, 271, 15, 0, 283, 23],⟨areaIndex (2,5,7),true,(142313/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 19, 270, 27, 280, 284, 31],⟨areaIndex (1,3,7),true,(11141/100000)⟩⟩, .regular ⟨.polynomial 18,[298, 1, 203, 213, 297, 279, 212],⟨areaIndex (0,4,7),true,(6059/50000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 262, 18, 274, 10, 32, 33],⟨areaIndex (1,7,8),true,(102353/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 262, 273, 28, 281, 32, 214],⟨areaIndex (4,7,9),true,(59779/500000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 2, 288],⟨areaIndex (0,1,4),true,(88407/250000)⟩⟩, .regular ⟨.polynomial 46,[289, 2, 35],⟨areaIndex (1,4,8),true,(156741/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 31, 265],⟨areaIndex (2,5,9),true,(182881/500000)⟩⟩, .regular ⟨.polynomial 48,[0],⟨areaIndex (4,5,9),false,(317119/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11],⟨areaIndex (2,4,5),false,(175913/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[266, 8, 305, 29, 302, 3, 277],⟨areaIndex (4,7,8),true,(29537/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(29537/250000)⟩, ⟨areaIndex (2,4,5),false,(175913/200000)⟩, ⟨areaIndex (4,5,9),false,(317119/500000)⟩,
   ⟨areaIndex (2,5,9),true,(182881/500000)⟩, ⟨areaIndex (1,4,8),true,(156741/500000)⟩, ⟨areaIndex (0,1,4),true,(88407/250000)⟩,
   ⟨areaIndex (4,7,9),true,(59779/500000)⟩, ⟨areaIndex (1,7,8),true,(102353/1000000)⟩, ⟨areaIndex (0,4,7),true,(6059/50000)⟩,
   ⟨areaIndex (1,3,7),true,(11141/100000)⟩, ⟨areaIndex (2,5,7),true,(142313/1000000)⟩, ⟨areaIndex (2,5,8),true,(67099/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[264, 14, 8, 31, 25, 289, 277],⟨areaIndex (3,7,9),true,(121301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[262, 7, 301, 9, 313, 18, 298],⟨areaIndex (1,2,7),true,(48081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[262, 21, 31, 296, 18, 15, 292],⟨areaIndex (2,3,7),true,(170577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[37, 3, 10, 297, 300, 18, 23],⟨areaIndex (2,7,9),true,(130619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[225, 279, 15, 26, 21, 300, 264],⟨areaIndex (1,4,8),false,(39163/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[226, 280, 16, 27, 18, 6],⟨areaIndex (2,4,8),false,(32071/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[227, 281, 17, 28, 262, 259],⟨areaIndex (2,8,9),false,(71421/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 26, 17, 21, 315, 229],⟨areaIndex (0,2,7),true,(150467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 8, 290, 22, 320, 13, 35],⟨areaIndex (0,1,7),true,(8727/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 9, 291, 23, 27, 35, 21],⟨areaIndex (1,5,7),true,(203979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 278, 6, 292, 232, 312, 34],⟨areaIndex (0,5,7),true,(33063/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 281, 11, 284, 16, 322, 2],⟨areaIndex (0,1,8),true,(70933/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(70933/500000)⟩, ⟨areaIndex (0,5,7),true,(33063/200000)⟩, ⟨areaIndex (1,5,7),true,(203979/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(8727/62500)⟩, ⟨areaIndex (0,2,7),true,(150467/1000000)⟩, ⟨areaIndex (2,8,9),false,(71421/125000)⟩,
   ⟨areaIndex (2,4,8),false,(32071/50000)⟩, ⟨areaIndex (1,4,8),false,(39163/62500)⟩, ⟨areaIndex (2,7,9),true,(130619/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(170577/1000000)⟩, ⟨areaIndex (1,2,7),true,(48081/500000)⟩, ⟨areaIndex (3,7,9),true,(121301/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[19, 282],⟨areaIndex (1,4,5),true,(702203/1000000)⟩⟩, .regular ⟨.polynomial 32,[319, 313, 12],⟨areaIndex (0,3,9),true,(307301/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 314, 283],⟨areaIndex (0,5,9),true,(70263/200000)⟩⟩, .regular ⟨.polynomial 34,[275, 309, 5],⟨areaIndex (4,5,7),false,(292299/500000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 298, 54],⟨areaIndex (2,3,8),true,(191369/500000)⟩⟩, .regular ⟨.polynomial 37,[27, 13, 286],⟨areaIndex (2,5,9),true,(91483/250000)⟩⟩,
   .regular ⟨.polynomial 38,[300, 14, 286],⟨areaIndex (2,8,9),true,(316619/1000000)⟩⟩, .regular ⟨.polynomial 40,[292, 19, 289],⟨areaIndex (4,5,7),true,(76037/250000)⟩⟩,
   .regular ⟨.polynomial 41,[332, 308, 242, 37, 284],⟨areaIndex (1,2,5),true,(3529/31250)⟩⟩, .regular ⟨.polynomial 4,[333, 36, 329, 318, 284],⟨areaIndex (1,2,4),true,(122997/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 311, 319, 312, 275],⟨areaIndex (1,2,3),true,(52407/500000)⟩⟩, .regular ⟨.polynomial 8,[36, 5, 312, 311, 244],⟨areaIndex (2,4,9),true,(120539/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(120539/1000000)⟩, ⟨areaIndex (1,2,3),true,(52407/500000)⟩, ⟨areaIndex (1,2,4),true,(122997/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(3529/31250)⟩, ⟨areaIndex (4,5,7),true,(76037/250000)⟩, ⟨areaIndex (2,8,9),true,(316619/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(91483/250000)⟩, ⟨areaIndex (2,3,8),true,(191369/500000)⟩, ⟨areaIndex (4,5,7),false,(292299/500000)⟩,
   ⟨areaIndex (0,5,9),true,(70263/200000)⟩, ⟨areaIndex (0,3,9),true,(307301/1000000)⟩, ⟨areaIndex (1,4,5),true,(702203/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 11,[2, 4, 318, 312, 284],⟨areaIndex (2,4,7),true,(116459/1000000)⟩⟩, .regular ⟨.polynomial 49,[313, 302, 1, 305, 27],⟨areaIndex (2,3,4),true,(120567/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[13, 296, 16, 299, 10],⟨areaIndex (1,5,8),true,(72079/500000)⟩⟩, .regular ⟨.polynomial 14,[315, 297, 37, 300, 11],⟨areaIndex (2,5,8),true,(134269/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[298, 6, 310, 15, 0, 322, 23],⟨areaIndex (2,5,7),true,(71201/500000)⟩⟩, .regular ⟨.polynomial 43,[3, 19, 309, 27, 319, 323, 30],⟨areaIndex (1,3,7),true,(111507/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[337, 1, 242, 252, 336, 318, 251],⟨areaIndex (0,4,7),true,(15149/125000)⟩⟩, .regular ⟨.polynomial 21,[9, 301, 18, 313, 10, 31, 32],⟨areaIndex (1,7,8),true,(5121/50000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 301, 312, 28, 320, 31, 253],⟨areaIndex (4,7,9),true,(299/2500)⟩⟩, .regular ⟨.polynomial 45,[24, 2, 327],⟨areaIndex (0,1,4),true,(11057/31250)⟩⟩,
   .regular ⟨.polynomial 46,[328, 2, 34],⟨areaIndex (1,4,8),true,(9799/31250)⟩⟩, .regular ⟨.polynomial 47,[6, 31, 304],⟨areaIndex (2,5,9),true,(366021/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(366021/1000000)⟩, ⟨areaIndex (1,4,8),true,(9799/31250)⟩, ⟨areaIndex (0,1,4),true,(11057/31250)⟩,
   ⟨areaIndex (4,7,9),true,(299/2500)⟩, ⟨areaIndex (1,7,8),true,(5121/50000)⟩, ⟨areaIndex (0,4,7),true,(15149/125000)⟩,
   ⟨areaIndex (1,3,7),true,(111507/1000000)⟩, ⟨areaIndex (2,5,7),true,(71201/500000)⟩, ⟨areaIndex (2,5,8),true,(134269/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(72079/500000)⟩, ⟨areaIndex (2,3,4),true,(120567/1000000)⟩, ⟨areaIndex (2,4,7),true,(116459/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 48,[0],⟨areaIndex (4,5,9),false,(633979/1000000)⟩⟩, .regular ⟨.polynomial 50,[11],⟨areaIndex (2,4,5),false,(879433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[305, 8, 344, 29, 341, 3, 316],⟨areaIndex (4,7,8),true,(59079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[303, 14, 8, 31, 25, 328, 316],⟨areaIndex (3,7,9),true,(121309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[301, 7, 340, 9, 352, 18, 337],⟨areaIndex (1,2,7),true,(96169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[301, 21, 31, 335, 18, 15, 331],⟨areaIndex (2,3,7),true,(170613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[37, 3, 10, 336, 339, 18, 23],⟨areaIndex (2,7,9),true,(13069/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[264, 318, 15, 26, 21, 339, 303],⟨areaIndex (1,4,8),false,(15663/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[265, 319, 16, 27, 18, 6],⟨areaIndex (2,4,8),false,(80153/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[266, 320, 17, 28, 301, 298],⟨areaIndex (2,8,9),false,(57133/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 26, 17, 21, 354, 268],⟨areaIndex (0,2,7),true,(150569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 8, 329, 22, 359, 13, 35],⟨areaIndex (0,1,7),true,(139703/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(139703/1000000)⟩, ⟨areaIndex (0,2,7),true,(150569/1000000)⟩, ⟨areaIndex (2,8,9),false,(57133/100000)⟩,
   ⟨areaIndex (2,4,8),false,(80153/125000)⟩, ⟨areaIndex (1,4,8),false,(15663/25000)⟩, ⟨areaIndex (2,7,9),true,(13069/100000)⟩,
   ⟨areaIndex (2,3,7),true,(170613/1000000)⟩, ⟨areaIndex (1,2,7),true,(96169/1000000)⟩, ⟨areaIndex (3,7,9),true,(121309/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59079/500000)⟩, ⟨areaIndex (2,4,5),false,(879433/1000000)⟩, ⟨areaIndex (4,5,9),false,(633979/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[3, 9, 330, 23, 27, 35, 21],⟨areaIndex (1,5,7),true,(40813/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 317, 6, 331, 271, 351, 34],⟨areaIndex (0,5,7),true,(41331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[34, 320, 11, 323, 16, 361, 2],⟨areaIndex (0,1,8),true,(70961/500000)⟩⟩, .regular ⟨.polynomial 31,[19, 321],⟨areaIndex (1,4,5),true,(70227/100000)⟩⟩,
   .regular ⟨.polynomial 32,[358, 352, 12],⟨areaIndex (0,3,9),true,(307309/1000000)⟩⟩, .regular ⟨.polynomial 33,[3, 353, 322],⟨areaIndex (0,5,9),true,(87831/250000)⟩⟩,
   .regular ⟨.polynomial 34,[314, 348, 5],⟨areaIndex (4,5,7),false,(9133/15625)⟩⟩, .regular ⟨.polynomial 36,[13, 337, 93],⟨areaIndex (2,3,8),true,(191387/500000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 13, 325],⟨areaIndex (2,5,9),true,(91523/250000)⟩⟩, .regular ⟨.polynomial 38,[339, 14, 325],⟨areaIndex (2,8,9),true,(31669/100000)⟩⟩,
   .regular ⟨.polynomial 40,[331, 19, 328],⟨areaIndex (4,5,7),true,(152079/500000)⟩⟩, .regular ⟨.polynomial 41,[371, 347, 281, 37, 323],⟨areaIndex (1,2,5),true,(2259/20000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(2259/20000)⟩, ⟨areaIndex (4,5,7),true,(152079/500000)⟩, ⟨areaIndex (2,8,9),true,(31669/100000)⟩,
   ⟨areaIndex (2,5,9),true,(91523/250000)⟩, ⟨areaIndex (2,3,8),true,(191387/500000)⟩, ⟨areaIndex (4,5,7),false,(9133/15625)⟩,
   ⟨areaIndex (0,5,9),true,(87831/250000)⟩, ⟨areaIndex (0,3,9),true,(307309/1000000)⟩, ⟨areaIndex (1,4,5),true,(70227/100000)⟩,
   ⟨areaIndex (0,1,8),true,(70961/500000)⟩, ⟨areaIndex (0,5,7),true,(41331/250000)⟩, ⟨areaIndex (1,5,7),true,(40813/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 4,[372, 36, 368, 357, 323],⟨areaIndex (1,2,4),true,(7689/62500)⟩⟩, .regular ⟨.polynomial 7,[1, 350, 358, 351, 314],⟨areaIndex (1,2,3),true,(104817/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 5, 351, 350, 283],⟨areaIndex (2,4,9),true,(60307/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 357, 351, 323],⟨areaIndex (2,4,7),true,(116469/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[352, 341, 1, 344, 27],⟨areaIndex (2,3,4),true,(120627/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 335, 16, 338, 10],⟨areaIndex (1,5,8),true,(36051/250000)⟩⟩,
   .regular ⟨.polynomial 14,[354, 336, 37, 339, 11],⟨areaIndex (2,5,8),true,(67151/500000)⟩⟩, .regular ⟨.polynomial 17,[337, 6, 349, 15, 0, 361, 23],⟨areaIndex (2,5,7),true,(142441/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3, 19, 348, 27, 358, 362, 30],⟨areaIndex (1,3,7),true,(2231/20000)⟩⟩, .regular ⟨.polynomial 18,[376, 1, 281, 291, 375, 357, 290],⟨areaIndex (0,4,7),true,(121197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 340, 18, 352, 10, 31, 32],⟨areaIndex (1,7,8),true,(2049/20000)⟩⟩, .regular ⟨.polynomial 44,[6, 340, 351, 28, 359, 31, 292],⟨areaIndex (4,7,9),true,(119619/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(119619/1000000)⟩, ⟨areaIndex (1,7,8),true,(2049/20000)⟩, ⟨areaIndex (0,4,7),true,(121197/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(2231/20000)⟩, ⟨areaIndex (2,5,7),true,(142441/1000000)⟩, ⟨areaIndex (2,5,8),true,(67151/500000)⟩,
   ⟨areaIndex (1,5,8),true,(36051/250000)⟩, ⟨areaIndex (2,3,4),true,(120627/1000000)⟩, ⟨areaIndex (2,4,7),true,(116469/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(60307/500000)⟩, ⟨areaIndex (1,2,3),true,(104817/1000000)⟩, ⟨areaIndex (1,2,4),true,(7689/62500)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[24, 2, 366],⟨areaIndex (0,1,4),true,(3539/10000)⟩⟩, .regular ⟨.polynomial 46,[367, 2, 34],⟨areaIndex (1,4,8),true,(39201/125000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 31, 343],⟨areaIndex (2,5,9),true,(366131/1000000)⟩⟩, .regular ⟨.polynomial 48,[0],⟨areaIndex (4,5,9),false,(633869/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11],⟨areaIndex (2,4,5),false,(879373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[344, 8, 383, 29, 380, 3, 355],⟨areaIndex (4,7,8),true,(118163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[342, 14, 8, 31, 25, 367, 355],⟨areaIndex (3,7,9),true,(121313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[340, 7, 379, 9, 391, 18, 376],⟨areaIndex (1,2,7),true,(24043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[340, 21, 31, 374, 18, 15, 370],⟨areaIndex (2,3,7),true,(170631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[37, 3, 10, 375, 378, 18, 23],⟨areaIndex (2,7,9),true,(130719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[303, 357, 15, 26, 21, 378, 342],⟨areaIndex (1,4,8),false,(7831/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[304, 358, 16, 27, 18, 6],⟨areaIndex (2,4,8),false,(641133/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(641133/1000000)⟩, ⟨areaIndex (1,4,8),false,(7831/12500)⟩, ⟨areaIndex (2,7,9),true,(130719/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(170631/1000000)⟩, ⟨areaIndex (1,2,7),true,(24043/250000)⟩, ⟨areaIndex (3,7,9),true,(121313/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(118163/1000000)⟩, ⟨areaIndex (2,4,5),false,(879373/1000000)⟩, ⟨areaIndex (4,5,9),false,(633869/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(366131/1000000)⟩, ⟨areaIndex (1,4,8),true,(39201/125000)⟩, ⟨areaIndex (0,1,4),true,(3539/10000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[305, 359, 17, 28, 340, 337],⟨areaIndex (2,8,9),false,(571313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[1, 7, 367, 21, 397, 12, 34],⟨areaIndex (0,1,7),true,(34933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 8, 368, 22, 26, 34, 20],⟨areaIndex (1,5,7),true,(204111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 355, 5, 369, 309, 389, 33],⟨areaIndex (0,5,7),true,(10333/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[33, 358, 10, 361, 15, 399, 2],⟨areaIndex (0,1,8),true,(70973/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 359],⟨areaIndex (1,4,5),true,(7023/10000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 390, 359],⟨areaIndex (0,5,9),true,(10979/31250)⟩⟩, .regular ⟨.polynomial 34,[351, 385, 4],⟨areaIndex (4,5,7),false,(292233/500000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 374, 130],⟨areaIndex (2,3,8),true,(47849/125000)⟩⟩, .regular ⟨.polynomial 37,[25, 11, 362],⟨areaIndex (2,5,9),true,(4577/12500)⟩⟩,
   .regular ⟨.polynomial 38,[376, 12, 362],⟨areaIndex (2,8,9),true,(316719/1000000)⟩⟩, .regular ⟨.polynomial 40,[368, 17, 365],⟨areaIndex (4,5,7),true,(304163/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(304163/1000000)⟩, ⟨areaIndex (2,8,9),true,(316719/1000000)⟩, ⟨areaIndex (2,5,9),true,(4577/12500)⟩,
   ⟨areaIndex (2,3,8),true,(47849/125000)⟩, ⟨areaIndex (4,5,7),false,(292233/500000)⟩, ⟨areaIndex (0,5,9),true,(10979/31250)⟩,
   ⟨areaIndex (1,4,5),true,(7023/10000)⟩, ⟨areaIndex (0,1,8),true,(70973/500000)⟩, ⟨areaIndex (0,5,7),true,(10333/62500)⟩,
   ⟨areaIndex (1,5,7),true,(204111/1000000)⟩, ⟨areaIndex (0,1,7),true,(34933/250000)⟩, ⟨areaIndex (2,8,9),false,(571313/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 41,[408, 384, 318, 35, 360],⟨areaIndex (1,2,5),true,(56479/500000)⟩⟩, .regular ⟨.polynomial 4,[409, 34, 405, 394, 360],⟨areaIndex (1,2,4),true,(30759/250000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 387, 395, 388, 351],⟨areaIndex (1,2,3),true,(52409/500000)⟩⟩, .regular ⟨.polynomial 8,[34, 5, 388, 387, 320],⟨areaIndex (2,4,9),true,(120647/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 4, 394, 388, 360],⟨areaIndex (2,4,7),true,(58237/500000)⟩⟩, .regular ⟨.polynomial 49,[389, 378, 1, 381, 25],⟨areaIndex (2,3,4),true,(120653/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 372, 15, 375, 10],⟨areaIndex (1,5,8),true,(144227/1000000)⟩⟩, .regular ⟨.polynomial 14,[391, 373, 35, 376, 11],⟨areaIndex (2,5,8),true,(134319/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[374, 6, 386, 14, 0, 398, 21],⟨areaIndex (2,5,7),true,(142459/1000000)⟩⟩, .regular ⟨.polynomial 43,[3, 18, 385, 25, 395, 399, 28],⟨areaIndex (1,3,7),true,(111571/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[413, 1, 318, 328, 412, 394, 327],⟨areaIndex (0,4,7),true,(303/2500)⟩⟩, .regular ⟨.polynomial 21,[9, 377, 17, 389, 10, 29, 30],⟨areaIndex (1,7,8),true,(102463/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(102463/1000000)⟩, ⟨areaIndex (0,4,7),true,(303/2500)⟩, ⟨areaIndex (1,3,7),true,(111571/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(142459/1000000)⟩, ⟨areaIndex (2,5,8),true,(134319/1000000)⟩, ⟨areaIndex (1,5,8),true,(144227/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(120653/1000000)⟩, ⟨areaIndex (2,4,7),true,(58237/500000)⟩, ⟨areaIndex (2,4,9),true,(120647/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52409/500000)⟩, ⟨areaIndex (1,2,4),true,(30759/250000)⟩, ⟨areaIndex (1,2,5),true,(56479/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[6, 377, 388, 26, 396, 29, 329],⟨areaIndex (4,7,9),true,(29907/250000)⟩⟩, .regular ⟨.polynomial 45,[23, 2, 403],⟨areaIndex (0,1,4),true,(88483/250000)⟩⟩,
   .regular ⟨.polynomial 46,[404, 2, 32],⟨areaIndex (1,4,8),true,(156813/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 29, 380],⟨areaIndex (2,5,9),true,(183089/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0],⟨areaIndex (4,5,9),false,(316911/500000)⟩⟩, .regular ⟨.polynomial 50,[11],⟨areaIndex (2,4,5),false,(879347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[381, 8, 420, 28, 417, 3, 392],⟨areaIndex (4,7,8),true,(23633/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[376, 6, 415, 8, 427, 17, 412],⟨areaIndex (1,2,7),true,(96173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[376, 20, 29, 410, 17, 14, 406],⟨areaIndex (2,3,7),true,(85319/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[34, 2, 9, 411, 414, 17, 22],⟨areaIndex (2,7,9),true,(32683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,4, true⟩,[339, 393, 14, 25, 20, 414, 378],⟨areaIndex (1,4,8),false,(626459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[340, 394, 15, 26, 17, 5],⟨areaIndex (2,4,8),false,(641091/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(641091/1000000)⟩, ⟨areaIndex (1,4,8),false,(626459/1000000)⟩, ⟨areaIndex (2,7,9),true,(32683/250000)⟩,
   ⟨areaIndex (2,3,7),true,(85319/500000)⟩, ⟨areaIndex (1,2,7),true,(96173/1000000)⟩, ⟨areaIndex (4,7,8),true,(23633/200000)⟩,
   ⟨areaIndex (2,4,5),false,(879347/1000000)⟩, ⟨areaIndex (4,5,9),false,(316911/500000)⟩, ⟨areaIndex (2,5,9),true,(183089/500000)⟩,
   ⟨areaIndex (1,4,8),true,(156813/500000)⟩, ⟨areaIndex (0,1,4),true,(88483/250000)⟩, ⟨areaIndex (4,7,9),true,(29907/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[341, 395, 16, 27, 376, 373],⟨areaIndex (2,8,9),false,(71413/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[1, 6, 403, 20, 433, 11, 32],⟨areaIndex (0,1,7),true,(4367/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[2, 7, 404, 21, 25, 32, 19],⟨areaIndex (1,5,7),true,(51033/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 391, 5, 405, 345, 425, 32],⟨areaIndex (0,5,7),true,(16533/100000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 394],⟨areaIndex (1,4,5),true,(702313/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 425, 394],⟨areaIndex (0,5,9),true,(35133/100000)⟩⟩,
   .regular ⟨.polynomial 34,[386, 420, 3],⟨areaIndex (4,5,7),false,(116889/200000)⟩⟩, .regular ⟨.polynomial 36,[10, 409, 165],⟨areaIndex (2,3,8),true,(382799/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[23, 10, 397],⟨areaIndex (2,5,9),true,(366191/1000000)⟩⟩, .regular ⟨.polynomial 38,[411, 11, 397],⟨areaIndex (2,8,9),true,(79183/250000)⟩⟩,
   .regular ⟨.polynomial 40,[403, 15, 400],⟨areaIndex (4,5,7),true,(60833/200000)⟩⟩, .regular ⟨.polynomial 41,[443, 419, 353, 33, 395],⟨areaIndex (1,2,5),true,(56481/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(56481/500000)⟩, ⟨areaIndex (4,5,7),true,(60833/200000)⟩, ⟨areaIndex (2,8,9),true,(79183/250000)⟩,
   ⟨areaIndex (2,5,9),true,(366191/1000000)⟩, ⟨areaIndex (2,3,8),true,(382799/1000000)⟩, ⟨areaIndex (4,5,7),false,(116889/200000)⟩,
   ⟨areaIndex (0,5,9),true,(35133/100000)⟩, ⟨areaIndex (1,4,5),true,(702313/1000000)⟩, ⟨areaIndex (0,5,7),true,(16533/100000)⟩,
   ⟨areaIndex (1,5,7),true,(51033/250000)⟩, ⟨areaIndex (0,1,7),true,(4367/31250)⟩, ⟨areaIndex (2,8,9),false,(71413/125000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 4,[444, 32, 440, 429, 395],⟨areaIndex (1,2,4),true,(123041/1000000)⟩⟩, .regular ⟨.polynomial 8,[31, 4, 422, 421, 354],⟨areaIndex (2,4,9),true,(120661/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[422, 411, 0, 414, 21],⟨areaIndex (2,3,4),true,(15083/125000)⟩⟩, .regular ⟨.polynomial 14,[423, 405, 30, 408, 8],⟨areaIndex (2,5,8),true,(134327/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[406, 3, 418, 11, 0, 430, 17],⟨areaIndex (2,5,7),true,(142467/1000000)⟩⟩, .regular ⟨.polynomial 43,[2, 14, 417, 21, 427, 431, 23],⟨areaIndex (1,3,7),true,(111579/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[446, 408, 442, 420, 360, 23, 24],⟨areaIndex (0,7,8),true,(14121/100000)⟩⟩, .regular ⟨.polynomial 21,[6, 409, 14, 421, 7, 24, 25],⟨areaIndex (1,7,8),true,(102469/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 440, 408],⟨areaIndex (0,8,9),true,(32721/100000)⟩⟩, .regular ⟨.polynomial 46,[435, 1, 26],⟨areaIndex (1,4,8),true,(156817/500000)⟩⟩,
   .regular ⟨.polynomial 50,[7],⟨areaIndex (2,4,5),false,(109917/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[410, 5, 449, 21, 446, 1, 421],⟨areaIndex (4,7,8),true,(59083/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(59083/500000)⟩, ⟨areaIndex (2,4,5),false,(109917/125000)⟩, ⟨areaIndex (1,4,8),true,(156817/500000)⟩,
   ⟨areaIndex (0,8,9),true,(32721/100000)⟩, ⟨areaIndex (1,7,8),true,(102469/1000000)⟩, ⟨areaIndex (0,7,8),true,(14121/100000)⟩,
   ⟨areaIndex (1,3,7),true,(111579/1000000)⟩, ⟨areaIndex (2,5,7),true,(142467/1000000)⟩, ⟨areaIndex (2,5,8),true,(134327/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15083/125000)⟩, ⟨areaIndex (2,4,9),true,(120661/1000000)⟩, ⟨areaIndex (1,2,4),true,(123041/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[25, 0, 4, 438, 441, 10, 14],⟨areaIndex (2,7,9),true,(65369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[366, 420, 9, 17, 10, 2],⟨areaIndex (2,4,8),false,(641073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[367, 421, 10, 18, 402, 399],⟨areaIndex (2,8,9),false,(571299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[0, 415, 2, 429, 1, 13],⟨areaIndex (2,4,7),false,(82543/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(82543/200000)⟩, ⟨areaIndex (2,8,9),false,(571299/1000000)⟩, ⟨areaIndex (2,4,8),false,(641073/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(65369/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(35133/100000)⟩, ⟨areaIndex (0,8,9),true,(32721/100000)⟩, ⟨areaIndex (1,4,5),true,(702313/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(156817/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(82543/200000)⟩, ⟨areaIndex (2,5,7),true,(142467/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (4,5,7),true,(60833/200000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppStage0
