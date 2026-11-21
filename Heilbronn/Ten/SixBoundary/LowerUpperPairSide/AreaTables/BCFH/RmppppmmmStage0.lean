module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(273473/500000)), ((21139/200000),(480997/1000000)), ((567463/1000000),(881577/1000000)), ((261817/500000),(907/1000)), ((567463/1000000),(881577/1000000)), ((572917/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((74247/250000),(70947/100000)), ((212863/1000000),(622099/1000000)), ((13197/62500),(663091/1000000)), ((478127/1000000),(887363/1000000)), ((18179/25000),(1)), ((119863/1000000),(582917/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(307431014957/500000000000)⟩, ⟨areaIndex (4,5,9),false,(413242493079/500000000000)⟩, ⟨areaIndex (3,5,9),false,(10156389/12500000)⟩,
   ⟨areaIndex (2,5,9),false,(763320829571/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(657104467789/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(947225941/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,8),false,(344244489583/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(756090424033/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(432180662579/500000000000)⟩, ⟨areaIndex (0,1,4),false,(17502315717/25000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(99342355441/500000000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(67819337421/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(567463/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (307431014957/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (413242493079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (10156389/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (763320829571/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (657104467789/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (947225941/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (344244489583/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (756090424033/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (432180662579/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (17502315717/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (99342355441/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (67819337421/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (567463/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 1 3 5 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 2 4 5 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 4 3 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 7 2 3 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 7 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 7 3 5 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 7 1 3 5 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 8 3 5 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 8 4 5 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 3 5 0 2 4 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 5 0 4 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 7 0 1 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 0 1 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 2 4 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 1 2 3 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 2 4 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 8 3 4 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 2 4 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 1 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,2,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (5,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,2,8) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,2,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,3,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,4,5) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,5,8) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (3,5,7) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (3,5,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (4,5,7) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 0 4 2 3 5 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 4 2 5 7 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 8 1 3 4 7

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 3 5 2 4 7 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 3 5 4 7 8 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 4 7 2 3 5 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 7 3 5 8 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 5 8 1 3 4 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 5 9 2 3 7 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 8 2 3 5 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 8 9 1 3 4 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (0,1,3,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,4,5,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,3,5,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (1,5,8,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (1,2,8) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (1,3,8) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨9,2,3,7,8⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .affine (4,5,7,9)

def clause103 : Clause := [(relation103.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hbox hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29],⟨areaIndex (7,8,9),false,(106331/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 50, 32],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 42, 33],⟨areaIndex (2,3,8),false,(287613/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 34, 25],⟨areaIndex (3,8,9),false,(6883/15625)⟩⟩,
   .regular ⟨.polynomial 4,[5, 31, 26],⟨areaIndex (4,8,9),false,(90897/200000)⟩⟩, .regular ⟨.polynomial 5,[75, 65, 73, 70, 25],⟨areaIndex (0,2,5),true,(112443/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[76, 48, 0, 62, 24],⟨areaIndex (1,2,5),true,(108797/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 50, 60, 51, 10],⟨areaIndex (1,2,3),true,(97809/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 51, 61, 52, 20],⟨areaIndex (2,5,9),true,(107579/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 40, 58, 53, 17],⟨areaIndex (2,3,8),true,(102367/500000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 40, 61, 53, 16],⟨areaIndex (1,3,9),true,(139799/1000000)⟩⟩, .regular ⟨.polynomial 10,[60, 41, 0, 42, 19],⟨areaIndex (3,8,9),true,(104339/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(104339/500000)⟩, ⟨areaIndex (1,3,9),true,(139799/1000000)⟩, ⟨areaIndex (2,3,8),true,(102367/500000)⟩,
   ⟨areaIndex (2,5,9),true,(107579/1000000)⟩, ⟨areaIndex (1,2,3),true,(97809/1000000)⟩, ⟨areaIndex (1,2,5),true,(108797/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(112443/1000000)⟩, ⟨areaIndex (4,8,9),false,(90897/200000)⟩, ⟨areaIndex (3,8,9),false,(6883/15625)⟩,
   ⟨areaIndex (2,3,8),false,(287613/500000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (7,8,9),false,(106331/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[77, 39, 71, 54, 26],⟨areaIndex (2,4,8),true,(75599/500000)⟩⟩, .regular ⟨.polynomial 12,[78, 39, 73, 54, 18],⟨areaIndex (0,4,9),true,(476153/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 40, 0, 41, 28],⟨areaIndex (4,8,9),true,(140253/1000000)⟩⟩, .regular ⟨.polynomial 14,[66, 37, 62, 46, 17],⟨areaIndex (1,5,8),true,(261047/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[60, 39, 7, 48, 18],⟨areaIndex (2,5,7),true,(931/8000)⟩⟩, .regular ⟨.polynomial 16,[53, 39, 48, 43, 19],⟨areaIndex (4,5,8),true,(111369/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[77, 40, 75, 0, 13],⟨areaIndex (0,5,8),true,(62729/500000)⟩⟩, .regular ⟨.polynomial 18,[72, 49, 66, 62, 26],⟨areaIndex (2,5,9),true,(23587/200000)⟩⟩,
   .regular ⟨.polynomial 19,[46, 41, 5, 43, 20],⟨areaIndex (4,7,9),true,(126183/1000000)⟩⟩, .regular ⟨.polynomial 20,[52, 87, 43, 90, 9, 89, 23],⟨areaIndex (0,1,8),true,(130333/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[50, 85, 45, 87, 1, 16, 23],⟨areaIndex (0,2,7),true,(22483/200000)⟩⟩, .regular ⟨.polynomial 22,[54, 9, 45, 85, 53, 82, 19],⟨areaIndex (0,4,5),true,(332947/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(332947/1000000)⟩, ⟨areaIndex (0,2,7),true,(22483/200000)⟩, ⟨areaIndex (0,1,8),true,(130333/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(126183/1000000)⟩, ⟨areaIndex (2,5,9),true,(23587/200000)⟩, ⟨areaIndex (0,5,8),true,(62729/500000)⟩,
   ⟨areaIndex (4,5,8),true,(111369/1000000)⟩, ⟨areaIndex (2,5,7),true,(931/8000)⟩, ⟨areaIndex (1,5,8),true,(261047/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(140253/1000000)⟩, ⟨areaIndex (0,4,9),true,(476153/1000000)⟩, ⟨areaIndex (2,4,8),true,(75599/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[68, 70, 55, 79, 64, 74, 21],⟨areaIndex (1,5,7),true,(86173/500000)⟩⟩, .regular ⟨.polynomial 24,[55, 80, 5, 75, 68, 0, 31],⟨areaIndex (1,7,9),true,(48319/500000)⟩⟩,
   .regular ⟨.polynomial 25,[57, 0, 48, 76, 56, 72, 22],⟨areaIndex (1,5,7),true,(225819/1000000)⟩⟩, .regular ⟨.polynomial 26,[78, 66, 58, 82, 76, 10, 25],⟨areaIndex (2,3,7),true,(85461/500000)⟩⟩,
   .regular ⟨.polynomial 27,[60, 65, 51, 18, 58, 67, 32],⟨areaIndex (3,7,9),true,(41671/250000)⟩⟩, .regular ⟨.polynomial 28,[57, 66, 52, 16, 55, 68, 33],⟨areaIndex (4,7,9),true,(159107/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[95, 61, 89, 74, 94, 66, 46],⟨areaIndex (2,4,8),true,(162773/1000000)⟩⟩, .regular ⟨.polynomial 30,[90, 61, 88, 67, 17, 62, 26],⟨areaIndex (0,3,5),true,(37067/125000)⟩⟩,
   .regular ⟨.polynomial 31,[101, 60, 0, 80, 100, 67, 40],⟨areaIndex (0,4,7),true,(72/625)⟩⟩, .regular ⟨.polynomial 32,[102, 15, 84, 92, 101, 67, 49],⟨areaIndex (1,4,8),true,(59231/500000)⟩⟩,
   .regular ⟨.polynomial 33,[59, 14, 73, 60, 3, 57, 34],⟨areaIndex (2,4,7),true,(147427/1000000)⟩⟩, .regular ⟨.polynomial 34,[78, 81, 24, 74, 88, 64, 34],⟨areaIndex (1,2,3),true,(35619/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(35619/250000)⟩, ⟨areaIndex (2,4,7),true,(147427/1000000)⟩, ⟨areaIndex (1,4,8),true,(59231/500000)⟩,
   ⟨areaIndex (0,4,7),true,(72/625)⟩, ⟨areaIndex (0,3,5),true,(37067/125000)⟩, ⟨areaIndex (2,4,8),true,(162773/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(159107/1000000)⟩, ⟨areaIndex (3,7,9),true,(41671/250000)⟩, ⟨areaIndex (2,3,7),true,(85461/500000)⟩,
   ⟨areaIndex (1,5,7),true,(225819/1000000)⟩, ⟨areaIndex (1,7,9),true,(48319/500000)⟩, ⟨areaIndex (1,5,7),true,(86173/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[62, 75, 16, 61, 77, 60, 41],⟨areaIndex (7,8,9),true,(11933/125000)⟩⟩, .regular ⟨.polynomial 36,[73, 0, 67, 62, 70, 61, 38],⟨areaIndex (3,7,8),true,(99299/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[103, 61, 14, 76, 32, 8, 43],⟨areaIndex (0,7,9),true,(1441/12500)⟩⟩, .regular ⟨.polynomial 38,[3, 62, 90, 77, 32, 10, 45],⟨areaIndex (1,7,9),true,(101271/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 98, 79],⟨areaIndex (0,2,8),true,(59683/200000)⟩⟩, .regular ⟨.polynomial 40,[96, 89, 6],⟨areaIndex (1,2,4),true,(333427/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[90, 2, 12],⟨areaIndex (1,4,9),true,(176689/500000)⟩⟩, .regular ⟨.polynomial 42,[26, 82, 67],⟨areaIndex (2,5,8),true,(2419/8000)⟩⟩,
   .regular ⟨.polynomial 43,[75, 6, 68],⟨areaIndex (3,5,7),true,(285299/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 70, 69],⟨areaIndex (4,5,7),true,(297369/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[70, 69, 9],⟨areaIndex (5,8,9),true,(35183/125000)⟩⟩, .regular ⟨.polynomial 46,[73],⟨areaIndex (2,5,9),false,(153/500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (5,8,9),true,(35183/125000)⟩, ⟨areaIndex (4,5,7),true,(297369/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(285299/1000000)⟩, ⟨areaIndex (2,5,8),true,(2419/8000)⟩, ⟨areaIndex (1,4,9),true,(176689/500000)⟩,
   ⟨areaIndex (1,2,4),true,(333427/1000000)⟩, ⟨areaIndex (0,2,8),true,(59683/200000)⟩, ⟨areaIndex (1,7,9),true,(101271/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(1441/12500)⟩, ⟨areaIndex (3,7,8),true,(99299/1000000)⟩, ⟨areaIndex (7,8,9),true,(11933/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[74],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 47,[82],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[86],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 48,[81],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16],⟨areaIndex (1,2,5),true,(35619/250000)⟩⟩, .regular ⟨.polynomial 50,[29],⟨areaIndex (0,2,5),true,(332947/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[90],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[74, 27, 116, 32, 114, 24, 89],⟨areaIndex (4,7,8),true,(100507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[73, 95, 114, 33, 118, 101, 90],⟨areaIndex (3,4,7),true,(101371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[71, 39, 38, 116, 126, 109, 108],⟨areaIndex (1,3,8),true,(328741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[72, 40, 39, 117, 125, 106, 31],⟨areaIndex (1,7,8),true,(108919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[73, 41, 40, 118, 124, 101],⟨areaIndex (2,4,8),true,(20579/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(20579/125000)⟩, ⟨areaIndex (1,7,8),true,(108919/1000000)⟩, ⟨areaIndex (1,3,8),true,(328741/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(101371/1000000)⟩, ⟨areaIndex (4,7,8),true,(100507/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(332947/1000000)⟩, ⟨areaIndex (1,2,5),true,(35619/250000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(186137/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[74, 42, 41, 119, 121, 3, 15],⟨areaIndex (3,7,8),true,(58701/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[74, 31, 22, 28, 131, 19, 114],⟨areaIndex (1,2,7),true,(124491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[73, 27, 110, 0, 40, 21, 121],⟨areaIndex (0,7,8),true,(24943/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[72, 102, 4, 1, 115, 108, 97],⟨areaIndex (3,4,7),true,(61073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[72, 19, 37, 114, 117, 107, 44],⟨areaIndex (2,7,9),true,(95341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[73, 96, 49, 7, 29, 109],⟨areaIndex (2,3,8),true,(15237/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[74, 97, 50, 8, 13, 11],⟨areaIndex (2,5,8),false,(253651/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[75, 98, 51, 9, 120, 110, 47],⟨areaIndex (2,8,9),true,(50639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[76, 99, 52, 10, 57, 98],⟨areaIndex (3,8,9),true,(243541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,4,9, true⟩,[77, 100, 53, 11, 26, 20, 95],⟨areaIndex (4,8,9),true,(31349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[78, 101, 54, 12, 117, 19],⟨areaIndex (5,8,9),false,(433213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[16, 102, 27, 5, 83, 81],⟨areaIndex (1,2,8),false,(669029/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(669029/1000000)⟩, ⟨areaIndex (5,8,9),false,(433213/1000000)⟩, ⟨areaIndex (4,8,9),true,(31349/200000)⟩,
   ⟨areaIndex (3,8,9),true,(243541/1000000)⟩, ⟨areaIndex (2,8,9),true,(50639/500000)⟩, ⟨areaIndex (2,5,8),false,(253651/500000)⟩,
   ⟨areaIndex (2,3,8),true,(15237/62500)⟩, ⟨areaIndex (2,7,9),true,(95341/1000000)⟩, ⟨areaIndex (3,4,7),true,(61073/500000)⟩,
   ⟨areaIndex (0,7,8),true,(24943/200000)⟩, ⟨areaIndex (1,2,7),true,(124491/1000000)⟩, ⟨areaIndex (3,7,8),true,(58701/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[77, 54, 28, 12, 18, 48],⟨areaIndex (0,5,8),true,(156259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 97, 112, 56, 117, 7],⟨areaIndex (2,3,7),true,(183151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 98, 113, 57, 116, 14],⟨areaIndex (2,4,7),true,(2578/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 99, 114, 58, 118, 105, 6],⟨areaIndex (3,7,9),true,(237711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 100, 115, 59, 117, 102, 6],⟨areaIndex (4,7,9),true,(1089/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[26, 100, 1, 32, 25, 28],⟨areaIndex (3,4,7),false,(32829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[27, 101, 2, 33, 27],⟨areaIndex (3,5,7),false,(228213/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[28, 102, 3, 34, 27, 29],⟨areaIndex (4,5,7),false,(478419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[29, 33, 11, 111, 131, 127],⟨areaIndex (1,5,8),true,(135817/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[30, 34, 12, 112, 126, 86, 122],⟨areaIndex (2,4,8),false,(102213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[31, 35, 13, 113, 31],⟨areaIndex (3,8,9),false,(412673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[32, 36, 14, 114, 119, 109],⟨areaIndex (4,5,8),true,(461/4000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(461/4000)⟩, ⟨areaIndex (3,8,9),false,(412673/1000000)⟩, ⟨areaIndex (2,4,8),false,(102213/250000)⟩,
   ⟨areaIndex (1,5,8),true,(135817/500000)⟩, ⟨areaIndex (4,5,7),false,(478419/1000000)⟩, ⟨areaIndex (3,5,7),false,(228213/500000)⟩,
   ⟨areaIndex (3,4,7),false,(32829/200000)⟩, ⟨areaIndex (4,7,9),true,(1089/5000)⟩, ⟨areaIndex (3,7,9),true,(237711/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(2578/15625)⟩, ⟨areaIndex (2,3,7),true,(183151/1000000)⟩, ⟨areaIndex (0,5,8),true,(156259/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 108, 28, 0, 129, 128, 10],⟨areaIndex (2,3,8),true,(254933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[5, 109, 29, 1, 127, 10],⟨areaIndex (2,4,8),true,(92771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[36, 109, 9, 40, 151, 32, 149],⟨areaIndex (0,2,7),true,(4309/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[37, 110, 10, 41, 129, 67],⟨areaIndex (2,5,7),true,(2531/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[38, 111, 11, 42, 38],⟨areaIndex (4,5,7),false,(476337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[18, 52, 112, 113, 36, 143, 142],⟨areaIndex (1,2,7),true,(17979/125000)⟩⟩,
   .regular ⟨.polynomial 52,[31, 114],⟨areaIndex (1,3,5),true,(708769/1000000)⟩⟩, .regular ⟨.polynomial 53,[130, 30],⟨areaIndex (2,3,5),true,(179313/250000)⟩⟩,
   .regular ⟨.polynomial 54,[131, 36],⟨areaIndex (2,4,5),true,(700357/1000000)⟩⟩, .regular ⟨.polynomial 0,[32, 56],⟨areaIndex (3,5,9),true,(179929/250000)⟩⟩,
   .regular ⟨.polynomial 0,[43, 57],⟨areaIndex (3,7,8),false,(184823/1000000)⟩⟩, .regular ⟨.polynomial 0,[44, 34],⟨areaIndex (7,8,9),false,(32577/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(32577/200000)⟩, ⟨areaIndex (3,7,8),false,(184823/1000000)⟩, ⟨areaIndex (3,5,9),true,(179929/250000)⟩,
   ⟨areaIndex (2,4,5),true,(700357/1000000)⟩, ⟨areaIndex (2,3,5),true,(179313/250000)⟩, ⟨areaIndex (1,3,5),true,(708769/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(17979/125000)⟩, ⟨areaIndex (4,5,7),false,(476337/1000000)⟩, ⟨areaIndex (2,5,7),true,(2531/20000)⟩,
   ⟨areaIndex (0,2,7),true,(4309/20000)⟩, ⟨areaIndex (2,4,8),true,(92771/500000)⟩, ⟨areaIndex (2,3,8),true,(254933/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 55,[40, 59],⟨areaIndex (4,5,9),true,(702821/1000000)⟩⟩, .regular ⟨.polynomial 56,[10, 34, 136],⟨areaIndex (0,2,8),true,(86633/200000)⟩⟩,
   .regular ⟨.polynomial 57,[157, 25, 14],⟨areaIndex (0,4,5),true,(364509/1000000)⟩⟩, .regular ⟨.polynomial 58,[9, 147, 24],⟨areaIndex (1,2,4),true,(12557/31250)⟩⟩,
   .regular ⟨.polynomial 59,[150, 148, 36],⟨areaIndex (1,3,4),true,(154073/500000)⟩⟩, .regular ⟨.polynomial 60,[67, 20, 17],⟨areaIndex (1,4,5),true,(252673/500000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 141, 126],⟨areaIndex (2,5,8),true,(6251/20000)⟩⟩, .regular ⟨.polynomial 62,[134, 42, 127],⟨areaIndex (3,5,7),true,(151701/500000)⟩⟩,
   .regular ⟨.polynomial 63,[53, 0, 127],⟨areaIndex (3,7,9),false,(78147/200000)⟩⟩, .regular ⟨.polynomial 64,[21, 49, 129],⟨areaIndex (4,5,7),true,(308757/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[176, 13, 52, 6, 124],⟨areaIndex (1,2,5),true,(5641/25000)⟩⟩, .regular ⟨.polynomial 7,[0, 150, 160, 15, 59],⟨areaIndex (1,2,3),true,(57313/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(57313/200000)⟩, ⟨areaIndex (1,2,5),true,(5641/25000)⟩, ⟨areaIndex (4,5,7),true,(308757/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(78147/200000)⟩, ⟨areaIndex (3,5,7),true,(151701/500000)⟩, ⟨areaIndex (2,5,8),true,(6251/20000)⟩,
   ⟨areaIndex (1,4,5),true,(252673/500000)⟩, ⟨areaIndex (1,3,4),true,(154073/500000)⟩, ⟨areaIndex (1,2,4),true,(12557/31250)⟩,
   ⟨areaIndex (0,4,5),true,(364509/1000000)⟩, ⟨areaIndex (0,2,8),true,(86633/200000)⟩, ⟨areaIndex (4,5,9),true,(702821/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[1, 151, 161, 16, 120],⟨areaIndex (2,5,9),true,(7897/62500)⟩⟩, .regular ⟨.polynomial 65,[17, 148, 24, 21, 42],⟨areaIndex (2,3,7),true,(195083/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 149, 24, 22, 43],⟨areaIndex (2,4,7),true,(43669/250000)⟩⟩, .regular ⟨.polynomial 8,[3, 142, 53, 19, 119],⟨areaIndex (2,3,8),true,(53009/200000)⟩⟩,
   .regular ⟨.polynomial 67,[177, 146, 171, 157, 30],⟨areaIndex (0,3,4),true,(31203/200000)⟩⟩, .regular ⟨.polynomial 68,[6, 19, 22, 4, 58],⟨areaIndex (1,5,9),true,(55557/200000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 137, 5, 10, 63],⟨areaIndex (2,5,7),true,(26689/200000)⟩⟩, .regular ⟨.polynomial 16,[151, 68, 146, 18, 64],⟨areaIndex (4,5,8),true,(29073/250000)⟩⟩,
   .regular ⟨.polynomial 69,[177, 164, 83, 166, 38],⟨areaIndex (0,1,7),true,(2949/25000)⟩⟩, .regular ⟨.polynomial 70,[167, 6, 165, 7, 39],⟨areaIndex (1,2,7),true,(41899/200000)⟩⟩,
   .regular ⟨.polynomial 71,[168, 12, 166, 14, 40],⟨areaIndex (1,5,7),true,(21677/62500)⟩⟩, .regular ⟨.polynomial 72,[169, 63, 167, 58, 41],⟨areaIndex (1,7,8),true,(123461/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(123461/1000000)⟩, ⟨areaIndex (1,5,7),true,(21677/62500)⟩, ⟨areaIndex (1,2,7),true,(41899/200000)⟩,
   ⟨areaIndex (0,1,7),true,(2949/25000)⟩, ⟨areaIndex (4,5,8),true,(29073/250000)⟩, ⟨areaIndex (2,5,7),true,(26689/200000)⟩,
   ⟨areaIndex (1,5,9),true,(55557/200000)⟩, ⟨areaIndex (0,3,4),true,(31203/200000)⟩, ⟨areaIndex (2,3,8),true,(53009/200000)⟩,
   ⟨areaIndex (2,4,7),true,(43669/250000)⟩, ⟨areaIndex (2,3,7),true,(195083/1000000)⟩, ⟨areaIndex (2,5,9),true,(7897/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 73,[159, 43, 55, 64, 24],⟨areaIndex (2,4,7),true,(183183/1000000)⟩⟩, .regular ⟨.polynomial 74,[23, 5, 180, 18, 39],⟨areaIndex (0,5,8),true,(97151/500000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 66, 161, 156, 27],⟨areaIndex (2,4,8),true,(190927/1000000)⟩⟩, .regular ⟨.polynomial 18,[176, 29, 9, 166, 75],⟨areaIndex (1,3,9),true,(151581/500000)⟩⟩,
   .regular ⟨.polynomial 18,[177, 30, 10, 167, 131],⟨areaIndex (2,5,9),true,(131783/1000000)⟩⟩, .regular ⟨.polynomial 76,[31, 190, 0, 12, 168, 26, 70],⟨areaIndex (0,4,9),true,(127583/250000)⟩⟩,
   .regular ⟨.polynomial 22,[157, 0, 79, 13, 32, 185, 43],⟨areaIndex (0,4,5),true,(383613/1000000)⟩⟩, .regular ⟨.polynomial 77,[12, 93, 166, 25, 24, 175, 138],⟨areaIndex (5,7,8),true,(11841/100000)⟩⟩,
   .regular ⟨.polynomial 78,[27, 167, 176, 16, 178, 5, 50],⟨areaIndex (1,2,8),true,(13529/31250)⟩⟩, .regular ⟨.polynomial 27,[25, 61, 152, 17, 35, 168, 62],⟨areaIndex (3,7,9),true,(2411/10000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 62, 153, 18, 36, 169, 25],⟨areaIndex (2,5,8),true,(313027/1000000)⟩⟩, .regular ⟨.polynomial 28,[25, 63, 154, 8, 34, 170, 64],⟨areaIndex (4,7,9),true,(56371/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(56371/250000)⟩, ⟨areaIndex (2,5,8),true,(313027/1000000)⟩, ⟨areaIndex (3,7,9),true,(2411/10000)⟩,
   ⟨areaIndex (1,2,8),true,(13529/31250)⟩, ⟨areaIndex (5,7,8),true,(11841/100000)⟩, ⟨areaIndex (0,4,5),true,(383613/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(127583/250000)⟩, ⟨areaIndex (2,5,9),true,(131783/1000000)⟩, ⟨areaIndex (1,3,9),true,(151581/500000)⟩,
   ⟨areaIndex (2,4,8),true,(190927/1000000)⟩, ⟨areaIndex (0,5,8),true,(97151/500000)⟩, ⟨areaIndex (2,4,7),true,(183183/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 79,[11, 163, 76, 40, 171, 168, 53],⟨areaIndex (2,4,8),true,(26777/125000)⟩⟩, .regular ⟨.polynomial 80,[77, 39, 96, 169, 1, 164, 54],⟨areaIndex (4,8,9),true,(5597/25000)⟩⟩,
   .regular ⟨.polynomial 81,[42, 78, 165, 13, 3, 70, 45],⟨areaIndex (2,3,8),true,(267373/1000000)⟩⟩, .regular ⟨.polynomial 82,[166, 3, 88, 71, 41, 79, 46],⟨areaIndex (3,8,9),true,(134029/500000)⟩⟩,
   .regular ⟨.polynomial 83,[35, 8, 184, 167, 186, 20, 58],⟨areaIndex (1,5,8),true,(340867/1000000)⟩⟩, .regular ⟨.polynomial 84,[76, 12, 176, 43, 2, 160, 66],⟨areaIndex (2,3,7),true,(3869/15625)⟩⟩,
   .regular ⟨.polynomial 33,[82, 13, 177, 41, 5, 161, 67],⟨areaIndex (2,4,7),true,(227439/1000000)⟩⟩, .regular ⟨.polynomial 34,[182, 19, 15, 178, 192, 78, 43],⟨areaIndex (1,2,3),true,(310613/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[46, 179, 15, 79, 183, 12, 85],⟨areaIndex (7,8,9),true,(20599/200000)⟩⟩, .regular ⟨.polynomial 36,[177, 0, 47, 85, 174, 13, 91],⟨areaIndex (3,7,8),true,(118057/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[207, 165, 15, 77, 88, 10, 147],⟨areaIndex (0,7,9),true,(186509/1000000)⟩⟩, .regular ⟨.polynomial 86,[42, 2, 191, 7, 193, 9, 65],⟨areaIndex (1,8,9),true,(118017/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(118017/250000)⟩, ⟨areaIndex (0,7,9),true,(186509/1000000)⟩, ⟨areaIndex (3,7,8),true,(118057/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(20599/200000)⟩, ⟨areaIndex (1,2,3),true,(310613/1000000)⟩, ⟨areaIndex (2,4,7),true,(227439/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3869/15625)⟩, ⟨areaIndex (1,5,8),true,(340867/1000000)⟩, ⟨areaIndex (3,8,9),true,(134029/500000)⟩,
   ⟨areaIndex (2,3,8),true,(267373/1000000)⟩, ⟨areaIndex (4,8,9),true,(5597/25000)⟩, ⟨areaIndex (2,4,8),true,(26777/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 87,[27, 205, 194],⟨areaIndex (0,1,3),true,(7599/25000)⟩⟩, .regular ⟨.polynomial 88,[204, 23, 29],⟨areaIndex (0,4,5),true,(201797/500000)⟩⟩,
   .regular ⟨.polynomial 89,[88, 9, 177],⟨areaIndex (1,3,5),true,(47663/62500)⟩⟩, .regular ⟨.polynomial 90,[10, 3, 76],⟨areaIndex (1,5,9),true,(189861/500000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 187, 20],⟨areaIndex (2,5,8),true,(68971/200000)⟩⟩, .regular ⟨.polynomial 43,[180, 7, 21],⟨areaIndex (3,5,7),true,(329467/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 173, 9],⟨areaIndex (5,8,9),true,(62881/200000)⟩⟩, .regular ⟨.polynomial 47,[54],⟨areaIndex (3,4,9),false,(44329/250000)⟩⟩,
   .regular ⟨.polynomial 48,[58],⟨areaIndex (3,4,5),false,(160421/1000000)⟩⟩, .regular ⟨.polynomial 49,[13],⟨areaIndex (1,2,5),true,(310613/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[8],⟨areaIndex (0,2,5),true,(201797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[170, 25, 12, 216, 214, 189, 21],⟨areaIndex (4,7,8),true,(108463/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(108463/1000000)⟩, ⟨areaIndex (0,2,5),true,(201797/500000)⟩, ⟨areaIndex (1,2,5),true,(310613/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(160421/1000000)⟩, ⟨areaIndex (3,4,9),false,(44329/250000)⟩, ⟨areaIndex (5,8,9),true,(62881/200000)⟩,
   ⟨areaIndex (3,5,7),true,(329467/1000000)⟩, ⟨areaIndex (2,5,8),true,(68971/200000)⟩, ⟨areaIndex (1,5,9),true,(189861/500000)⟩,
   ⟨areaIndex (1,3,5),true,(47663/62500)⟩, ⟨areaIndex (0,4,5),true,(201797/500000)⟩, ⟨areaIndex (0,1,3),true,(7599/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[170, 40, 34, 215, 11, 55, 9],⟨areaIndex (1,3,8),true,(359981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[171, 41, 35, 216, 40, 205, 38],⟨areaIndex (1,7,8),true,(25433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[172, 42, 36, 217, 219, 94, 8],⟨areaIndex (3,7,8),true,(128641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[87, 198, 1, 41, 58, 204, 193],⟨areaIndex (3,4,7),true,(127739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[168, 10, 41, 210, 213, 203, 35],⟨areaIndex (2,7,9),true,(48321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[169, 192, 24, 4, 169],⟨areaIndex (1,5,8),false,(53719/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[170, 193, 25, 5, 8, 107],⟨areaIndex (2,5,8),false,(231447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[171, 194, 26, 6, 39, 69],⟨areaIndex (3,8,9),true,(29013/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[172, 195, 27, 7, 16, 113],⟨areaIndex (5,8,9),false,(3131/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 37, 204, 50, 208, 71, 1],⟨areaIndex (3,7,9),true,(137871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,5, true⟩,[115, 189, 0, 16, 74, 41],⟨areaIndex (2,5,7),true,(69951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[116, 190, 1, 17, 14, 15],⟨areaIndex (3,4,7),false,(9403/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(9403/62500)⟩, ⟨areaIndex (2,5,7),true,(69951/500000)⟩, ⟨areaIndex (3,7,9),true,(137871/500000)⟩,
   ⟨areaIndex (5,8,9),false,(3131/8000)⟩, ⟨areaIndex (3,8,9),true,(29013/100000)⟩, ⟨areaIndex (2,5,8),false,(231447/500000)⟩,
   ⟨areaIndex (1,5,8),false,(53719/100000)⟩, ⟨areaIndex (2,7,9),true,(48321/500000)⟩, ⟨areaIndex (3,4,7),true,(127739/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(128641/1000000)⟩, ⟨areaIndex (1,7,8),true,(25433/200000)⟩, ⟨areaIndex (1,3,8),true,(359981/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[117, 191, 2, 18, 15, 118],⟨areaIndex (4,5,7),false,(437349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[118, 18, 5, 200, 177, 45],⟨areaIndex (1,3,8),false,(220931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[119, 19, 6, 201, 119],⟨areaIndex (3,8,9),false,(94933/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[120, 20, 7, 202, 207, 74],⟨areaIndex (4,5,8),true,(15023/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 44, 16, 0, 217, 80, 34],⟨areaIndex (2,3,8),true,(60487/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[8, 32, 196, 45, 19, 44, 226],⟨areaIndex (1,2,7),true,(115521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,8, true⟩,[9, 33, 197, 46, 205, 3],⟨areaIndex (3,7,8),false,(82547/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,5,8, false⟩,[10, 34, 198, 47, 10],⟨areaIndex (5,7,8),false,(9769/50000)⟩⟩,
   .regular ⟨.polynomial 54,[215, 20],⟨areaIndex (2,4,5),true,(708313/1000000)⟩⟩, .regular ⟨.polynomial 0,[18, 36],⟨areaIndex (3,5,9),true,(369243/500000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 37],⟨areaIndex (4,5,9),true,(179577/250000)⟩⟩, .regular ⟨.polynomial 58,[5, 227, 40],⟨areaIndex (1,2,4),true,(551481/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(551481/1000000)⟩, ⟨areaIndex (4,5,9),true,(179577/250000)⟩, ⟨areaIndex (3,5,9),true,(369243/500000)⟩,
   ⟨areaIndex (2,4,5),true,(708313/1000000)⟩, ⟨areaIndex (5,7,8),false,(9769/50000)⟩, ⟨areaIndex (3,7,8),false,(82547/500000)⟩,
   ⟨areaIndex (1,2,7),true,(115521/500000)⟩, ⟨areaIndex (2,3,8),true,(60487/200000)⟩, ⟨areaIndex (4,5,8),true,(15023/125000)⟩,
   ⟨areaIndex (3,8,9),false,(94933/250000)⟩, ⟨areaIndex (1,3,8),false,(220931/500000)⟩, ⟨areaIndex (4,5,7),false,(437349/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 91,[6, 22, 219],⟨areaIndex (1,2,8),true,(451207/1000000)⟩⟩, .regular ⟨.polynomial 59,[231, 229, 21],⟨areaIndex (1,3,4),true,(313739/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[12, 24, 23],⟨areaIndex (1,3,7),false,(23257/125000)⟩⟩, .regular ⟨.polynomial 2,[10, 34, 214],⟨areaIndex (2,3,5),true,(74029/100000)⟩⟩,
   .regular ⟨.polynomial 61,[17, 223, 56],⟨areaIndex (2,5,8),true,(21957/62500)⟩⟩, .regular ⟨.polynomial 62,[216, 26, 57],⟨areaIndex (3,5,7),true,(340051/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[135, 0, 209],⟨areaIndex (3,7,9),false,(177043/500000)⟩⟩, .regular ⟨.polynomial 64,[15, 31, 59],⟨areaIndex (4,5,7),true,(347057/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[258, 11, 33, 8, 206],⟨areaIndex (1,2,5),true,(163597/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 232, 242, 5, 201],⟨areaIndex (2,5,9),true,(143049/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[8, 12, 197, 37, 198],⟨areaIndex (3,4,9),true,(14993/125000)⟩⟩, .regular ⟨.polynomial 94,[9, 25, 8, 39, 23],⟨areaIndex (1,3,9),true,(355739/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(355739/1000000)⟩, ⟨areaIndex (3,4,9),true,(14993/125000)⟩, ⟨areaIndex (2,5,9),true,(143049/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(163597/500000)⟩, ⟨areaIndex (4,5,7),true,(347057/1000000)⟩, ⟨areaIndex (3,7,9),false,(177043/500000)⟩,
   ⟨areaIndex (3,5,7),true,(340051/1000000)⟩, ⟨areaIndex (2,5,8),true,(21957/62500)⟩, ⟨areaIndex (2,3,5),true,(74029/100000)⟩,
   ⟨areaIndex (1,3,7),false,(23257/125000)⟩, ⟨areaIndex (1,3,4),true,(313739/1000000)⟩, ⟨areaIndex (1,2,8),true,(451207/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[35, 14, 0, 223, 200],⟨areaIndex (3,8,9),true,(75473/250000)⟩⟩, .regular ⟨.polynomial 95,[9, 2, 236, 229, 142],⟨areaIndex (2,3,4),true,(123793/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[205, 26, 242, 0, 12],⟨areaIndex (2,4,7),false,(167683/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 218, 5, 9, 144],⟨areaIndex (2,5,7),true,(149263/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[0, 37, 235, 10, 20],⟨areaIndex (2,3,7),true,(260139/1000000)⟩⟩, .regular ⟨.polynomial 98,[0, 220, 36, 11, 10],⟨areaIndex (2,5,7),true,(10071/62500)⟩⟩,
   .regular ⟨.polynomial 99,[0, 42, 237, 10, 3],⟨areaIndex (5,7,8),true,(37089/250000)⟩⟩, .regular ⟨.polynomial 100,[18, 230, 42, 14, 37],⟨areaIndex (2,3,8),true,(62707/200000)⟩⟩,
   .regular ⟨.polynomial 75,[0, 44, 239, 234, 25],⟨areaIndex (2,4,8),true,(258373/1000000)⟩⟩, .regular ⟨.polynomial 101,[235, 2, 232, 45, 26],⟨areaIndex (4,5,8),true,(14467/100000)⟩⟩,
   .regular ⟨.polynomial 102,[245, 61, 41, 9, 15],⟨areaIndex (2,8,9),true,(109447/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 0, 226, 2, 24, 242, 40],⟨areaIndex (4,7,9),true,(278283/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(278283/1000000)⟩, ⟨areaIndex (2,8,9),true,(109447/1000000)⟩, ⟨areaIndex (4,5,8),true,(14467/100000)⟩,
   ⟨areaIndex (2,4,8),true,(258373/1000000)⟩, ⟨areaIndex (2,3,8),true,(62707/200000)⟩, ⟨areaIndex (5,7,8),true,(37089/250000)⟩,
   ⟨areaIndex (2,5,7),true,(10071/62500)⟩, ⟨areaIndex (2,3,7),true,(260139/1000000)⟩, ⟨areaIndex (2,5,7),true,(149263/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(167683/500000)⟩, ⟨areaIndex (2,3,4),true,(123793/1000000)⟩, ⟨areaIndex (3,8,9),true,(75473/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[2, 48, 5],⟨areaIndex (4,5,7),true,(401489/1000000)⟩⟩, .regular ⟨.polynomial 103,[0, 1, 228],⟨areaIndex (4,5,9),true,(193193/250000)⟩⟩,
   .regular ⟨.polynomial 47,[0],⟨areaIndex (3,4,9),false,(21473/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(21473/200000)⟩, ⟨areaIndex (4,5,9),true,(193193/250000)⟩, ⟨areaIndex (4,5,7),true,(401489/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 16) (u := 0)
    (index := areaIndex (3,4,9)) (low := (14993/125000))
    (high := (21473/200000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmmStage0
