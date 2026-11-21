module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmpStage0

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
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(763320829571/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(657104467789/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(947225941/1000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(40781723443/62500000000)⟩,
   ⟨areaIndex (1,2,8),false,(344244489583/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(307/400)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(756090424033/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(432180662579/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(17502315717/25000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(236679170429/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(67819337421/500000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(567463/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (40781723443/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (307/400) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (236679170429/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (67819337421/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (567463/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 1 2 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 7 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 0 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 7 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (0,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,4) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (4,5,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 4 2 5 7 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 8 0 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (4,5,7,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,2,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 43, 27],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 35, 28],⟨areaIndex (2,3,8),false,(287613/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 36, 27],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 57, 65, 63, 21],⟨areaIndex (0,2,5),true,(112443/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 41, 0, 54, 20],⟨areaIndex (1,2,5),true,(108797/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 43, 52, 44, 5],⟨areaIndex (1,2,3),true,(97809/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 39, 44, 43, 9],⟨areaIndex (2,4,9),true,(51509/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 39, 43, 42, 8],⟨areaIndex (2,4,7),true,(13923/125000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 35, 51, 47, 12],⟨areaIndex (2,3,8),true,(102367/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 36, 54, 43, 12],⟨areaIndex (1,5,8),true,(43019/200000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 37, 44, 41, 13],⟨areaIndex (4,5,8),true,(9553/100000)⟩⟩, .regular ⟨.polynomial 11,[69, 0, 64, 45, 8],⟨areaIndex (0,5,8),true,(51611/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(51611/500000)⟩, ⟨areaIndex (4,5,8),true,(9553/100000)⟩, ⟨areaIndex (1,5,8),true,(43019/200000)⟩,
   ⟨areaIndex (2,3,8),true,(102367/500000)⟩, ⟨areaIndex (2,4,7),true,(13923/125000)⟩, ⟨areaIndex (2,4,9),true,(51509/500000)⟩,
   ⟨areaIndex (1,2,3),true,(97809/1000000)⟩, ⟨areaIndex (1,2,5),true,(108797/1000000)⟩, ⟨areaIndex (0,2,5),true,(112443/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(287613/500000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 76, 46, 75, 3, 74, 15],⟨areaIndex (0,1,8),true,(111409/1000000)⟩⟩, .regular ⟨.polynomial 13,[52, 54, 40, 62, 47, 57, 11],⟨areaIndex (1,5,7),true,(86173/500000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 48, 43, 10, 67, 53, 16],⟨areaIndex (0,3,8),true,(16/125)⟩⟩, .regular ⟨.polynomial 15,[60, 47, 42, 64, 58, 50, 14],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 43, 69, 55, 74, 47, 29],⟨areaIndex (2,4,8),true,(162773/1000000)⟩⟩, .regular ⟨.polynomial 16,[77, 44, 70, 56, 75, 48, 14],⟨areaIndex (0,3,5),true,(281141/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[81, 44, 0, 60, 80, 48, 22],⟨areaIndex (0,4,7),true,(56877/500000)⟩⟩, .regular ⟨.polynomial 18,[82, 8, 64, 72, 81, 48, 32],⟨areaIndex (1,4,8),true,(113441/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 41, 51, 52, 59, 43, 22],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 20,[6, 9, 48],⟨areaIndex (0,3,5),true,(162111/500000)⟩⟩,
   .regular ⟨.polynomial 21,[75, 10, 11],⟨areaIndex (0,4,5),true,(36469/125000)⟩⟩, .regular ⟨.polynomial 22,[72, 65, 15],⟨areaIndex (1,2,4),true,(37173/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(37173/125000)⟩, ⟨areaIndex (0,4,5),true,(36469/125000)⟩, ⟨areaIndex (0,3,5),true,(162111/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (1,4,8),true,(113441/1000000)⟩, ⟨areaIndex (0,4,7),true,(56877/500000)⟩,
   ⟨areaIndex (0,3,5),true,(281141/1000000)⟩, ⟨areaIndex (2,4,8),true,(162773/1000000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(16/125)⟩, ⟨areaIndex (1,5,7),true,(86173/500000)⟩, ⟨areaIndex (0,1,8),true,(111409/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[26, 7, 13],⟨areaIndex (2,5,8),false,(311637/500000)⟩⟩, .regular ⟨.polynomial 24,[52, 4, 46],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 25,[63],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .support 26 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [75, 2] ⟨areaIndex (1,2,5),true,(13627/125000)⟩,
   .support 27 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [4, 33] ⟨areaIndex (1,2,3),true,(107701/1000000)⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(36469/125000)⟩⟩,
   .regular ⟨.polynomial 29,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[68],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[49, 16, 88, 91, 85, 15, 61],⟨areaIndex (4,7,8),true,(100507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[49, 25, 14, 92, 88, 71, 61],⟨areaIndex (3,7,9),true,(233/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[48, 66, 86, 93, 91, 74, 63],⟨areaIndex (3,4,7),true,(101371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[47, 24, 23, 88, 98, 81, 80],⟨areaIndex (1,3,8),true,(328741/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(328741/1000000)⟩, ⟨areaIndex (3,4,7),true,(101371/1000000)⟩, ⟨areaIndex (3,7,9),true,(233/2000)⟩,
   ⟨areaIndex (4,7,8),true,(100507/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(36469/125000)⟩, ⟨areaIndex (1,2,3),true,(107701/1000000)⟩, ⟨areaIndex (1,2,5),true,(13627/125000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (2,5,8),false,(311637/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[48, 25, 24, 89, 97, 78, 22],⟨areaIndex (1,7,8),true,(10251/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[49, 26, 25, 90, 93, 2, 11],⟨areaIndex (3,7,8),true,(29177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[48, 57, 89, 90, 102, 86, 85],⟨areaIndex (1,2,7),true,(57769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[47, 31, 81, 0, 26, 97, 92],⟨areaIndex (0,7,8),true,(117937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[46, 72, 3, 1, 86, 80, 69],⟨areaIndex (3,4,7),true,(121909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[46, 0, 83, 85, 103, 19, 18],⟨areaIndex (0,5,7),true,(77141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 16, 28, 86, 89, 80, 75],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,0,2, true⟩,[47, 70, 33, 7, 107, 60, 58],⟨areaIndex (0,2,8),false,(745077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[48, 71, 34, 8, 48],⟨areaIndex (1,5,8),false,(56843/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[49, 72, 35, 9, 16, 84],⟨areaIndex (2,3,8),true,(120263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[50, 73, 36, 10, 18, 15],⟨areaIndex (2,5,8),false,(102089/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 21, 82, 31, 111, 110, 109],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (2,5,8),false,(102089/200000)⟩, ⟨areaIndex (2,3,8),true,(120263/500000)⟩,
   ⟨areaIndex (1,5,8),false,(56843/100000)⟩, ⟨areaIndex (0,2,8),false,(745077/1000000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(77141/500000)⟩, ⟨areaIndex (3,4,7),true,(121909/1000000)⟩, ⟨areaIndex (0,7,8),true,(117937/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57769/500000)⟩, ⟨areaIndex (3,7,8),true,(29177/250000)⟩, ⟨areaIndex (1,7,8),true,(10251/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 75, 82, 2, 112, 111, 110],⟨areaIndex (0,1,8),true,(75107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[18, 76, 83, 3, 19, 27],⟨areaIndex (0,5,8),true,(8103/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[19, 77, 84, 4, 59, 57],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[20, 78, 85, 5, 23, 96],⟨areaIndex (1,5,8),true,(224657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[21, 79, 86, 6, 21],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[22, 80, 87, 7, 90, 84],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 75, 86, 89, 24, 112],⟨areaIndex (0,2,7),true,(103987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 76, 87, 90, 92, 38],⟨areaIndex (2,4,7),true,(78049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 77, 88, 91, 49, 80, 78],⟨areaIndex (4,7,9),true,(60501/500000)⟩⟩, .regular ⟨.polynomial 31,[20, 78],⟨areaIndex (1,3,5),true,(17559/25000)⟩⟩,
   .regular ⟨.polynomial 32,[90, 20],⟨areaIndex (2,3,5),true,(358279/500000)⟩⟩, .regular ⟨.polynomial 33,[91, 26],⟨areaIndex (2,4,5),true,(700357/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(700357/1000000)⟩, ⟨areaIndex (2,3,5),true,(358279/500000)⟩, ⟨areaIndex (1,3,5),true,(17559/25000)⟩,
   ⟨areaIndex (4,7,9),true,(60501/500000)⟩, ⟨areaIndex (2,4,7),true,(78049/500000)⟩, ⟨areaIndex (0,2,7),true,(103987/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,5,8),true,(224657/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(671139/1000000)⟩, ⟨areaIndex (0,5,8),true,(8103/62500)⟩, ⟨areaIndex (0,1,8),true,(75107/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[12, 116, 104],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 21, 93],⟨areaIndex (0,2,8),true,(78731/250000)⟩⟩,
   .regular ⟨.polynomial 36,[47, 12, 89],⟨areaIndex (0,3,5),true,(43831/125000)⟩⟩, .regular ⟨.polynomial 37,[119, 114, 29],⟨areaIndex (0,3,9),true,(121/400)⟩⟩,
   .regular ⟨.polynomial 38,[22, 115, 84],⟨areaIndex (0,5,9),true,(170141/500000)⟩⟩, .regular ⟨.polynomial 39,[26, 107, 9],⟨areaIndex (1,2,4),true,(91159/250000)⟩⟩,
   .regular ⟨.polynomial 40,[110, 108, 25],⟨areaIndex (1,3,4),true,(307909/1000000)⟩⟩, .regular ⟨.polynomial 41,[47, 15, 13],⟨areaIndex (1,4,5),true,(87573/200000)⟩⟩,
   .regular ⟨.polynomial 42,[103, 25, 88],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 36, 90],⟨areaIndex (4,5,7),true,(146637/500000)⟩⟩,
   .regular ⟨.polynomial 4,[134, 10, 40, 4, 86],⟨areaIndex (1,2,5),true,(48639/250000)⟩⟩, .regular ⟨.polynomial 44,[131, 106, 41, 15, 73],⟨areaIndex (0,2,7),true,(55761/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(55761/500000)⟩, ⟨areaIndex (1,2,5),true,(48639/250000)⟩, ⟨areaIndex (4,5,7),true,(146637/500000)⟩,
   ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (1,4,5),true,(87573/200000)⟩, ⟨areaIndex (1,3,4),true,(307909/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(91159/250000)⟩, ⟨areaIndex (0,5,9),true,(170141/500000)⟩, ⟨areaIndex (0,3,9),true,(121/400)⟩,
   ⟨areaIndex (0,3,5),true,(43831/125000)⟩, ⟨areaIndex (0,2,8),true,(78731/250000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[6, 110, 119, 112, 45],⟨areaIndex (1,2,3),true,(36703/250000)⟩⟩, .regular ⟨.polynomial 6,[113, 4, 111, 13, 42],⟨areaIndex (2,4,9),true,(2763/25000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 106, 57, 109, 27],⟨areaIndex (2,4,7),true,(157257/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 106, 12, 8, 79],⟨areaIndex (0,3,4),true,(27407/200000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 104, 114, 107, 44],⟨areaIndex (3,5,9),true,(123021/500000)⟩⟩, .regular ⟨.polynomial 48,[47, 104, 14, 111, 46],⟨areaIndex (0,5,8),true,(8611/62500)⟩⟩,
   .regular ⟨.polynomial 9,[7, 105, 20, 112, 47],⟨areaIndex (1,5,8),true,(59/250)⟩⟩, .regular ⟨.polynomial 10,[19, 106, 113, 110, 48],⟨areaIndex (4,5,8),true,(100419/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[115, 60, 112, 12, 114, 122, 88],⟨areaIndex (5,7,8),true,(99523/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 44, 108, 42, 115, 125, 28],⟨areaIndex (1,5,7),true,(205881/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 116, 111, 52, 135, 23, 84],⟨areaIndex (0,3,8),true,(74869/500000)⟩⟩, .regular ⟨.polynomial 15,[25, 115, 110, 44, 47, 118, 38],⟨areaIndex (2,3,7),true,(187599/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(187599/1000000)⟩, ⟨areaIndex (0,3,8),true,(74869/500000)⟩, ⟨areaIndex (1,5,7),true,(205881/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(99523/1000000)⟩, ⟨areaIndex (4,5,8),true,(100419/1000000)⟩, ⟨areaIndex (1,5,8),true,(59/250)⟩,
   ⟨areaIndex (0,5,8),true,(8611/62500)⟩, ⟨areaIndex (3,5,9),true,(123021/500000)⟩, ⟨areaIndex (0,3,4),true,(27407/200000)⟩,
   ⟨areaIndex (2,4,7),true,(157257/1000000)⟩, ⟨areaIndex (2,4,9),true,(2763/25000)⟩, ⟨areaIndex (1,2,3),true,(36703/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[144, 111, 137, 25, 22, 115, 97],⟨areaIndex (2,4,8),true,(168953/1000000)⟩⟩, .regular ⟨.polynomial 17,[24, 15, 22, 127, 147, 44, 89],⟨areaIndex (0,4,7),true,(33167/250000)⟩⟩,
   .regular ⟨.polynomial 18,[25, 6, 28, 139, 148, 115, 99],⟨areaIndex (1,4,8),true,(2361/20000)⟩⟩, .regular ⟨.polynomial 50,[10, 140, 22, 116, 23, 7, 100],⟨areaIndex (4,8,9),true,(96467/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 48, 120],⟨areaIndex (0,2,8),true,(322459/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 11, 116],⟨areaIndex (0,3,5),true,(190257/500000)⟩⟩,
   .regular ⟨.polynomial 21,[143, 12, 10],⟨areaIndex (0,4,5),true,(66239/200000)⟩⟩, .regular ⟨.polynomial 52,[5, 142, 34],⟨areaIndex (0,4,9),true,(34667/100000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 134, 17],⟨areaIndex (1,2,4),true,(73159/200000)⟩⟩, .regular ⟨.polynomial 53,[128, 125, 12],⟨areaIndex (2,5,8),true,(285523/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[121, 56, 13],⟨areaIndex (3,5,7),true,(309231/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 62, 14],⟨areaIndex (4,5,7),true,(300449/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(300449/1000000)⟩, ⟨areaIndex (3,5,7),true,(309231/1000000)⟩, ⟨areaIndex (2,5,8),true,(285523/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(73159/200000)⟩, ⟨areaIndex (0,4,9),true,(34667/100000)⟩, ⟨areaIndex (0,4,5),true,(66239/200000)⟩,
   ⟨areaIndex (0,3,5),true,(190257/500000)⟩, ⟨areaIndex (0,2,8),true,(322459/1000000)⟩, ⟨areaIndex (4,8,9),true,(96467/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(2361/20000)⟩, ⟨areaIndex (0,4,7),true,(33167/250000)⟩, ⟨areaIndex (2,4,8),true,(168953/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[36],⟨areaIndex (2,4,9),false,(299643/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,2,5),true,(66239/200000)⟩⟩,
   .regular ⟨.polynomial 29,[39],⟨areaIndex (3,4,5),false,(141721/500000)⟩⟩, .regular ⟨.polynomial 30,[39],⟨areaIndex (2,3,4),false,(299643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[117, 16, 156, 28, 153, 15, 129],⟨areaIndex (4,7,8),true,(25293/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[57, 133, 61, 29, 9, 27, 13],⟨areaIndex (4,7,9),true,(129921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[114, 22, 24, 155, 41, 35, 44],⟨areaIndex (1,3,8),true,(13931/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[115, 23, 25, 156, 55, 145, 21],⟨areaIndex (1,7,8),true,(54499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[116, 24, 26, 157, 160, 63, 9],⟨areaIndex (3,7,8),true,(2481/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[117, 25, 27, 158, 41, 133, 28],⟨areaIndex (3,8,9),true,(138457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[117, 4, 157, 20, 170, 13, 153],⟨areaIndex (1,2,7),true,(3807/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[115, 32, 149, 0, 58, 18, 160],⟨areaIndex (0,7,8),true,(1321/10000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(1321/10000)⟩, ⟨areaIndex (1,2,7),true,(3807/31250)⟩, ⟨areaIndex (3,8,9),true,(138457/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(2481/20000)⟩, ⟨areaIndex (1,7,8),true,(54499/500000)⟩, ⟨areaIndex (1,3,8),true,(13931/40000)⟩,
   ⟨areaIndex (4,7,9),true,(129921/1000000)⟩, ⟨areaIndex (4,7,8),true,(25293/250000)⟩, ⟨areaIndex (2,3,4),false,(299643/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(141721/500000)⟩, ⟨areaIndex (0,2,5),true,(66239/200000)⟩, ⟨areaIndex (2,4,9),false,(299643/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[57, 140, 4, 1, 41, 148, 137],⟨areaIndex (3,4,7),true,(31727/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[113, 136, 30, 6, 113],⟨areaIndex (1,5,8),false,(17153/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[114, 137, 31, 7, 37, 51],⟨areaIndex (2,3,8),true,(10633/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[115, 138, 32, 8, 40, 80],⟨areaIndex (2,5,8),false,(242259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[81, 17, 147, 28, 176, 51, 174],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[82, 140, 19, 2, 177, 52, 175],⟨areaIndex (0,1,8),true,(39389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[83, 141, 20, 3, 16, 24],⟨areaIndex (0,5,8),true,(9609/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[84, 142, 21, 4, 124, 122],⟨areaIndex (1,2,8),false,(13411/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[85, 143, 22, 5, 45, 58],⟨areaIndex (1,5,8),true,(241051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[86, 144, 23, 6, 86],⟨areaIndex (2,3,8),false,(528477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[87, 145, 24, 7, 58, 149],⟨areaIndex (4,5,8),true,(3159/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[121, 23, 154, 44, 19, 20],⟨areaIndex (3,4,7),false,(265143/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(265143/1000000)⟩, ⟨areaIndex (4,5,8),true,(3159/31250)⟩, ⟨areaIndex (2,3,8),false,(528477/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(241051/1000000)⟩, ⟨areaIndex (1,2,8),false,(13411/20000)⟩, ⟨areaIndex (0,5,8),true,(9609/62500)⟩,
   ⟨areaIndex (0,1,8),true,(39389/250000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩, ⟨areaIndex (2,5,8),false,(242259/500000)⟩,
   ⟨areaIndex (2,3,8),true,(10633/40000)⟩, ⟨areaIndex (1,5,8),false,(17153/31250)⟩, ⟨areaIndex (3,4,7),true,(31727/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 39, 152, 155, 22, 31],⟨areaIndex (0,2,7),true,(15683/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 40, 153, 156, 61, 36],⟨areaIndex (2,4,7),true,(83429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 41, 154, 157, 160, 45, 16],⟨areaIndex (3,7,9),true,(1311/10000)⟩⟩, .regular ⟨.polynomial 31,[19, 42],⟨areaIndex (1,3,5),true,(715371/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[156, 19],⟨areaIndex (2,3,5),true,(7239/10000)⟩⟩, .regular ⟨.polynomial 33,[157, 24],⟨areaIndex (2,4,5),true,(350511/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 182, 170],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 19, 159],⟨areaIndex (0,2,8),true,(87641/250000)⟩⟩,
   .regular ⟨.polynomial 36,[45, 13, 155],⟨areaIndex (0,3,5),true,(198241/500000)⟩⟩, .regular ⟨.polynomial 37,[185, 180, 6],⟨areaIndex (0,3,9),true,(3171/10000)⟩⟩,
   .regular ⟨.polynomial 39,[23, 172, 8],⟨areaIndex (1,2,4),true,(190841/500000)⟩⟩, .regular ⟨.polynomial 40,[175, 173, 22],⟨areaIndex (1,3,4),true,(78227/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(78227/250000)⟩, ⟨areaIndex (1,2,4),true,(190841/500000)⟩, ⟨areaIndex (0,3,9),true,(3171/10000)⟩,
   ⟨areaIndex (0,3,5),true,(198241/500000)⟩, ⟨areaIndex (0,2,8),true,(87641/250000)⟩, ⟨areaIndex (0,1,3),true,(300027/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(350511/500000)⟩, ⟨areaIndex (2,3,5),true,(7239/10000)⟩, ⟨areaIndex (1,3,5),true,(715371/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1311/10000)⟩, ⟨areaIndex (2,4,7),true,(83429/500000)⟩, ⟨areaIndex (0,2,7),true,(15683/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[45, 15, 13],⟨areaIndex (1,4,5),true,(460189/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 32, 52],⟨areaIndex (4,5,7),true,(301783/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[198, 8, 36, 3, 150],⟨areaIndex (1,2,5),true,(3396/15625)⟩⟩, .regular ⟨.polynomial 55,[37, 167, 7, 170, 23],⟨areaIndex (0,2,7),true,(130859/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 174, 183, 176, 39],⟨areaIndex (1,2,3),true,(155217/1000000)⟩⟩, .regular ⟨.polynomial 56,[12, 169, 26, 172, 25],⟨areaIndex (2,3,7),true,(189971/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 170, 53, 173, 26],⟨areaIndex (2,4,7),true,(33397/200000)⟩⟩, .regular ⟨.polynomial 46,[12, 170, 10, 7, 143],⟨areaIndex (0,3,4),true,(153473/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[42, 167, 11, 46, 109],⟨areaIndex (0,5,8),true,(158771/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 168, 17, 47, 110],⟨areaIndex (1,5,8),true,(247483/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 169, 48, 173, 111],⟨areaIndex (4,5,8),true,(25289/250000)⟩⟩, .regular ⟨.polynomial 57,[187, 4, 185, 5, 23],⟨areaIndex (1,2,7),true,(125203/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(125203/1000000)⟩, ⟨areaIndex (4,5,8),true,(25289/250000)⟩, ⟨areaIndex (1,5,8),true,(247483/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(158771/1000000)⟩, ⟨areaIndex (0,3,4),true,(153473/1000000)⟩, ⟨areaIndex (2,4,7),true,(33397/200000)⟩,
   ⟨areaIndex (2,3,7),true,(189971/1000000)⟩, ⟨areaIndex (1,2,3),true,(155217/1000000)⟩, ⟨areaIndex (0,2,7),true,(130859/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(3396/15625)⟩, ⟨areaIndex (4,5,7),true,(301783/1000000)⟩, ⟨areaIndex (1,4,5),true,(460189/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[179, 57, 176, 11, 50, 186, 152],⟨areaIndex (5,7,8),true,(103533/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 41, 172, 1, 51, 189, 27],⟨areaIndex (1,5,7),true,(110791/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 52, 175, 48, 199, 21, 148],⟨areaIndex (0,3,8),true,(161011/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 179, 174, 3, 44, 182, 37],⟨areaIndex (2,3,7),true,(201427/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[208, 175, 201, 23, 20, 179, 161],⟨areaIndex (2,4,8),true,(86747/500000)⟩⟩, .regular ⟨.polynomial 17,[22, 15, 20, 191, 211, 40, 153],⟨areaIndex (0,4,7),true,(703/5000)⟩⟩,
   .regular ⟨.polynomial 18,[23, 7, 26, 203, 212, 179, 163],⟨areaIndex (1,4,8),true,(119899/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 43, 183],⟨areaIndex (0,2,8),true,(355959/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 11, 179],⟨areaIndex (0,3,5),true,(206391/500000)⟩⟩, .regular ⟨.polynomial 21,[206, 12, 10],⟨areaIndex (0,4,5),true,(352927/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[189, 186, 9],⟨areaIndex (2,5,8),true,(289533/1000000)⟩⟩, .regular ⟨.polynomial 24,[182, 50, 10],⟨areaIndex (3,5,7),true,(320583/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(320583/1000000)⟩, ⟨areaIndex (2,5,8),true,(289533/1000000)⟩, ⟨areaIndex (0,4,5),true,(352927/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(206391/500000)⟩, ⟨areaIndex (0,2,8),true,(355959/1000000)⟩, ⟨areaIndex (1,4,8),true,(119899/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(703/5000)⟩, ⟨areaIndex (2,4,8),true,(86747/500000)⟩, ⟨areaIndex (2,3,7),true,(201427/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(161011/1000000)⟩, ⟨areaIndex (1,5,7),true,(110791/500000)⟩, ⟨areaIndex (5,7,8),true,(103533/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[13, 55, 11],⟨areaIndex (4,5,7),true,(305861/1000000)⟩⟩, .regular ⟨.polynomial 25,[31],⟨areaIndex (2,4,9),false,(149489/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(352927/1000000)⟩⟩, .regular ⟨.polynomial 29,[34],⟨areaIndex (3,4,5),false,(2761/10000)⟩⟩,
   .regular ⟨.polynomial 30,[34],⟨areaIndex (2,3,4),false,(149489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[178, 13, 217, 25, 214, 12, 190],⟨areaIndex (4,7,8),true,(5083/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[178, 23, 12, 26, 32, 200, 190],⟨areaIndex (3,7,9),true,(16931/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[175, 20, 22, 216, 36, 31, 39],⟨areaIndex (1,3,8),true,(70489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[176, 21, 23, 217, 51, 206, 18],⟨areaIndex (1,7,8),true,(111153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[177, 22, 24, 218, 221, 56, 9],⟨areaIndex (3,7,8),true,(7951/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[174, 27, 208, 22, 52, 14, 219],⟨areaIndex (0,7,8),true,(34603/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[51, 199, 2, 23, 35, 207, 196],⟨areaIndex (3,4,7),true,(127713/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(127713/1000000)⟩, ⟨areaIndex (0,7,8),true,(34603/250000)⟩, ⟨areaIndex (3,7,8),true,(7951/62500)⟩,
   ⟨areaIndex (1,7,8),true,(111153/1000000)⟩, ⟨areaIndex (1,3,8),true,(70489/200000)⟩, ⟨areaIndex (3,7,9),true,(16931/125000)⟩,
   ⟨areaIndex (4,7,8),true,(5083/50000)⟩, ⟨areaIndex (2,3,4),false,(149489/500000)⟩, ⟨areaIndex (3,4,5),false,(2761/10000)⟩,
   ⟨areaIndex (0,2,5),true,(352927/1000000)⟩, ⟨areaIndex (2,4,9),false,(149489/500000)⟩, ⟨areaIndex (4,5,7),true,(305861/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[172, 195, 26, 4, 172],⟨areaIndex (1,5,8),false,(272363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[173, 196, 27, 5, 32, 44],⟨areaIndex (2,3,8),true,(136123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[174, 197, 28, 6, 35, 139],⟨areaIndex (2,5,8),false,(478557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[140, 15, 206, 23, 235, 44, 233],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[141, 199, 17, 2, 236, 45, 234],⟨areaIndex (0,1,8),true,(159087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[142, 200, 18, 3, 14, 20],⟨areaIndex (0,5,8),true,(41989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[143, 201, 19, 4, 183, 181],⟨areaIndex (1,2,8),false,(167547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[144, 202, 20, 5, 40, 51],⟨areaIndex (1,5,8),true,(125323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[145, 203, 21, 6, 145],⟨areaIndex (2,3,8),false,(524467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[146, 204, 22, 7, 51, 208],⟨areaIndex (4,5,8),true,(101567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[180, 21, 213, 39, 17, 18],⟨areaIndex (3,4,7),false,(52621/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 34, 211, 214, 20, 27],⟨areaIndex (0,2,7),true,(861/6250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(861/6250)⟩, ⟨areaIndex (3,4,7),false,(52621/200000)⟩, ⟨areaIndex (4,5,8),true,(101567/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(524467/1000000)⟩, ⟨areaIndex (1,5,8),true,(125323/500000)⟩, ⟨areaIndex (1,2,8),false,(167547/250000)⟩,
   ⟨areaIndex (0,5,8),true,(41989/250000)⟩, ⟨areaIndex (0,1,8),true,(159087/1000000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(478557/1000000)⟩, ⟨areaIndex (2,3,8),true,(136123/500000)⟩, ⟨areaIndex (1,5,8),false,(272363/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 35, 212, 215, 54, 31],⟨areaIndex (2,4,7),true,(42487/250000)⟩⟩, .regular ⟨.polynomial 31,[16, 36],⟨areaIndex (1,3,5),true,(11274/15625)⟩⟩,
   .regular ⟨.polynomial 32,[214, 16],⟨areaIndex (2,3,5),true,(363533/500000)⟩⟩, .regular ⟨.polynomial 33,[215, 21],⟨areaIndex (2,4,5),true,(70151/100000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 240, 228],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 18, 217],⟨areaIndex (0,2,8),true,(92293/250000)⟩⟩,
   .regular ⟨.polynomial 36,[39, 12, 213],⟨areaIndex (0,3,5),true,(421967/1000000)⟩⟩, .regular ⟨.polynomial 37,[243, 238, 24],⟨areaIndex (0,3,9),true,(40181/125000)⟩⟩,
   .regular ⟨.polynomial 39,[44, 230, 7],⟨areaIndex (1,2,4),true,(388151/1000000)⟩⟩, .regular ⟨.polynomial 40,[233, 231, 21],⟨areaIndex (1,3,4),true,(313713/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 14, 12],⟨areaIndex (1,4,5),true,(29507/62500)⟩⟩, .regular ⟨.polynomial 43,[13, 29, 46],⟨areaIndex (4,5,7),true,(7669/25000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(7669/25000)⟩, ⟨areaIndex (1,4,5),true,(29507/62500)⟩, ⟨areaIndex (1,3,4),true,(313713/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(388151/1000000)⟩, ⟨areaIndex (0,3,9),true,(40181/125000)⟩, ⟨areaIndex (0,3,5),true,(421967/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(92293/250000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (2,4,5),true,(70151/100000)⟩,
   ⟨areaIndex (2,3,5),true,(363533/500000)⟩, ⟨areaIndex (1,3,5),true,(11274/15625)⟩, ⟨areaIndex (2,4,7),true,(42487/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 4,[256, 8, 33, 3, 208],⟨areaIndex (1,2,5),true,(45879/200000)⟩⟩, .regular ⟨.polynomial 55,[34, 225, 7, 228, 22],⟨areaIndex (0,2,7),true,(17541/125000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 232, 241, 234, 36],⟨areaIndex (1,2,3),true,(78787/500000)⟩⟩, .regular ⟨.polynomial 7,[11, 227, 46, 230, 24],⟨areaIndex (2,4,7),true,(170043/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 227, 9, 6, 200],⟨areaIndex (0,3,4),true,(5059/31250)⟩⟩, .regular ⟨.polynomial 48,[38, 224, 10, 42, 166],⟨areaIndex (0,5,8),true,(21361/125000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 225, 16, 43, 167],⟨areaIndex (1,5,8),true,(5077/20000)⟩⟩, .regular ⟨.polynomial 10,[15, 226, 44, 230, 168],⟨areaIndex (4,5,8),true,(101617/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[244, 4, 242, 52, 21],⟨areaIndex (1,2,7),true,(131303/1000000)⟩⟩, .regular ⟨.polynomial 49,[236, 50, 233, 10, 46, 243, 209],⟨areaIndex (5,7,8),true,(21133/200000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 37, 229, 1, 47, 246, 25],⟨areaIndex (1,5,7),true,(114357/500000)⟩⟩, .regular ⟨.polynomial 14,[6, 48, 232, 44, 256, 20, 205],⟨areaIndex (0,3,8),true,(167099/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(167099/1000000)⟩, ⟨areaIndex (1,5,7),true,(114357/500000)⟩, ⟨areaIndex (5,7,8),true,(21133/200000)⟩,
   ⟨areaIndex (1,2,7),true,(131303/1000000)⟩, ⟨areaIndex (4,5,8),true,(101617/1000000)⟩, ⟨areaIndex (1,5,8),true,(5077/20000)⟩,
   ⟨areaIndex (0,5,8),true,(21361/125000)⟩, ⟨areaIndex (0,3,4),true,(5059/31250)⟩, ⟨areaIndex (2,4,7),true,(170043/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(78787/500000)⟩, ⟨areaIndex (0,2,7),true,(17541/125000)⟩, ⟨areaIndex (1,2,5),true,(45879/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[22, 236, 231, 3, 40, 239, 35],⟨areaIndex (2,3,7),true,(8231/40000)⟩⟩, .regular ⟨.polynomial 16,[265, 232, 258, 22, 19, 236, 218],⟨areaIndex (2,4,8),true,(35159/200000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 14, 19, 248, 268, 38, 210],⟨areaIndex (0,4,7),true,(144639/1000000)⟩⟩, .regular ⟨.polynomial 18,[22, 7, 25, 260, 269, 236, 220],⟨areaIndex (1,4,8),true,(120731/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 41, 240],⟨areaIndex (0,2,8),true,(18587/50000)⟩⟩, .regular ⟨.polynomial 20,[5, 11, 236],⟨areaIndex (0,3,5),true,(430987/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[263, 12, 10],⟨areaIndex (0,4,5),true,(73101/200000)⟩⟩, .regular ⟨.polynomial 53,[246, 243, 9],⟨areaIndex (2,5,8),true,(58333/200000)⟩⟩,
   .regular ⟨.polynomial 24,[239, 46, 10],⟨areaIndex (3,5,7),true,(325881/1000000)⟩⟩, .regular ⟨.polynomial 54,[13, 51, 11],⟨areaIndex (4,5,7),true,(154471/500000)⟩⟩,
   .regular ⟨.polynomial 25,[30],⟨areaIndex (2,4,9),false,(29849/100000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(73101/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(73101/200000)⟩, ⟨areaIndex (2,4,9),false,(29849/100000)⟩, ⟨areaIndex (4,5,7),true,(154471/500000)⟩,
   ⟨areaIndex (3,5,7),true,(325881/1000000)⟩, ⟨areaIndex (2,5,8),true,(58333/200000)⟩, ⟨areaIndex (0,4,5),true,(73101/200000)⟩,
   ⟨areaIndex (0,3,5),true,(430987/1000000)⟩, ⟨areaIndex (0,2,8),true,(18587/50000)⟩, ⟨areaIndex (1,4,8),true,(120731/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(144639/1000000)⟩, ⟨areaIndex (2,4,8),true,(35159/200000)⟩, ⟨areaIndex (2,3,7),true,(8231/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 29,[33],⟨areaIndex (3,4,5),false,(136467/500000)⟩⟩, .regular ⟨.polynomial 30,[33],⟨areaIndex (2,3,4),false,(29849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[235, 13, 274, 24, 271, 12, 247],⟨areaIndex (4,7,8),true,(25477/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[235, 23, 12, 25, 31, 257, 247],⟨areaIndex (3,7,9),true,(17133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[232, 20, 22, 273, 35, 30, 38],⟨areaIndex (1,3,8),true,(70739/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[233, 21, 23, 274, 49, 263, 18],⟨areaIndex (1,7,8),true,(56023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[234, 22, 24, 275, 278, 54, 9],⟨areaIndex (3,7,8),true,(64279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[231, 27, 265, 22, 50, 14, 276],⟨areaIndex (0,7,8),true,(70447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[49, 256, 2, 23, 34, 264, 253],⟨areaIndex (3,4,7),true,(63939/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[229, 252, 26, 4, 229],⟨areaIndex (1,5,8),false,(135869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[230, 253, 27, 5, 31, 43],⟨areaIndex (2,3,8),true,(17157/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[231, 254, 28, 6, 34, 196],⟨areaIndex (2,5,8),false,(476281/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(476281/1000000)⟩, ⟨areaIndex (2,3,8),true,(17157/62500)⟩, ⟨areaIndex (1,5,8),false,(135869/250000)⟩,
   ⟨areaIndex (3,4,7),true,(63939/500000)⟩, ⟨areaIndex (0,7,8),true,(70447/500000)⟩, ⟨areaIndex (3,7,8),true,(64279/500000)⟩,
   ⟨areaIndex (1,7,8),true,(56023/500000)⟩, ⟨areaIndex (1,3,8),true,(70739/200000)⟩, ⟨areaIndex (3,7,9),true,(17133/125000)⟩,
   ⟨areaIndex (4,7,8),true,(25477/250000)⟩, ⟨areaIndex (2,3,4),false,(29849/100000)⟩, ⟨areaIndex (3,4,5),false,(136467/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[197, 15, 263, 23, 292, 43, 290],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[198, 256, 17, 2, 293, 44, 291],⟨areaIndex (0,1,8),true,(79819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[199, 257, 18, 3, 14, 20],⟨areaIndex (0,5,8),true,(17607/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[200, 258, 19, 4, 240, 238],⟨areaIndex (1,2,8),false,(167499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[201, 259, 20, 5, 39, 50],⟨areaIndex (1,5,8),true,(127773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[202, 260, 21, 6, 202],⟨areaIndex (2,3,8),false,(104467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[203, 261, 22, 7, 50, 265],⟨areaIndex (4,5,8),true,(25459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[237, 21, 270, 39, 17, 18],⟨areaIndex (3,4,7),false,(262073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 34, 268, 271, 20, 27],⟨areaIndex (0,2,7),true,(35989/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 35, 269, 272, 53, 31],⟨areaIndex (2,4,7),true,(34261/200000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 36],⟨areaIndex (1,3,5),true,(724561/1000000)⟩⟩, .regular ⟨.polynomial 32,[271, 16],⟨areaIndex (2,3,5),true,(91051/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(91051/125000)⟩, ⟨areaIndex (1,3,5),true,(724561/1000000)⟩, ⟨areaIndex (2,4,7),true,(34261/200000)⟩,
   ⟨areaIndex (0,2,7),true,(35989/250000)⟩, ⟨areaIndex (3,4,7),false,(262073/1000000)⟩, ⟨areaIndex (4,5,8),true,(25459/250000)⟩,
   ⟨areaIndex (2,3,8),false,(104467/200000)⟩, ⟨areaIndex (1,5,8),true,(127773/500000)⟩, ⟨areaIndex (1,2,8),false,(167499/250000)⟩,
   ⟨areaIndex (0,5,8),true,(17607/100000)⟩, ⟨areaIndex (0,1,8),true,(79819/500000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[272, 21],⟨areaIndex (2,4,5),true,(350879/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 297, 285],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 18, 274],⟨areaIndex (0,2,8),true,(7557/20000)⟩⟩, .regular ⟨.polynomial 36,[39, 12, 270],⟨areaIndex (0,3,5),true,(436169/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[300, 295, 24],⟨areaIndex (0,3,9),true,(40383/125000)⟩⟩, .regular ⟨.polynomial 39,[44, 287, 7],⟨areaIndex (1,2,4),true,(49451/125000)⟩⟩,
   .regular ⟨.polynomial 40,[290, 288, 21],⟨areaIndex (1,3,4),true,(156939/500000)⟩⟩, .regular ⟨.polynomial 41,[39, 14, 12],⟨areaIndex (1,4,5),true,(478113/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 29, 46],⟨areaIndex (4,5,7),true,(309409/1000000)⟩⟩, .regular ⟨.polynomial 4,[313, 8, 33, 3, 265],⟨areaIndex (1,2,5),true,(4761/20000)⟩⟩,
   .regular ⟨.polynomial 55,[34, 282, 7, 285, 22],⟨areaIndex (0,2,7),true,(145149/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 289, 298, 291, 36],⟨areaIndex (1,2,3),true,(32031/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(32031/200000)⟩, ⟨areaIndex (0,2,7),true,(145149/1000000)⟩, ⟨areaIndex (1,2,5),true,(4761/20000)⟩,
   ⟨areaIndex (4,5,7),true,(309409/1000000)⟩, ⟨areaIndex (1,4,5),true,(478113/1000000)⟩, ⟨areaIndex (1,3,4),true,(156939/500000)⟩,
   ⟨areaIndex (1,2,4),true,(49451/125000)⟩, ⟨areaIndex (0,3,9),true,(40383/125000)⟩, ⟨areaIndex (0,3,5),true,(436169/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(7557/20000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (2,4,5),true,(350879/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[11, 284, 46, 287, 24],⟨areaIndex (2,4,7),true,(171353/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 284, 9, 6, 257],⟨areaIndex (0,3,4),true,(166463/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[38, 281, 10, 42, 223],⟨areaIndex (0,5,8),true,(22217/125000)⟩⟩, .regular ⟨.polynomial 9,[5, 282, 16, 43, 224],⟨areaIndex (1,5,8),true,(128703/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 283, 44, 287, 225],⟨areaIndex (4,5,8),true,(101861/1000000)⟩⟩, .regular ⟨.polynomial 57,[301, 4, 299, 52, 21],⟨areaIndex (1,2,7),true,(33457/250000)⟩⟩,
   .regular ⟨.polynomial 49,[293, 50, 290, 10, 46, 300, 266],⟨areaIndex (5,7,8),true,(106739/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 37, 286, 1, 47, 303, 25],⟨areaIndex (1,5,7),true,(29001/125000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 48, 289, 44, 313, 20, 262],⟨areaIndex (0,3,8),true,(170473/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 293, 288, 3, 40, 296, 35],⟨areaIndex (2,3,7),true,(51853/250000)⟩⟩,
   .regular ⟨.polynomial 16,[322, 289, 315, 22, 19, 293, 275],⟨areaIndex (2,4,8),true,(88427/500000)⟩⟩, .regular ⟨.polynomial 17,[21, 14, 19, 305, 325, 38, 267],⟨areaIndex (0,4,7),true,(73399/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(73399/500000)⟩, ⟨areaIndex (2,4,8),true,(88427/500000)⟩, ⟨areaIndex (2,3,7),true,(51853/250000)⟩,
   ⟨areaIndex (0,3,8),true,(170473/1000000)⟩, ⟨areaIndex (1,5,7),true,(29001/125000)⟩, ⟨areaIndex (5,7,8),true,(106739/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(33457/250000)⟩, ⟨areaIndex (4,5,8),true,(101861/1000000)⟩, ⟨areaIndex (1,5,8),true,(128703/500000)⟩,
   ⟨areaIndex (0,5,8),true,(22217/125000)⟩, ⟨areaIndex (0,3,4),true,(166463/1000000)⟩, ⟨areaIndex (2,4,7),true,(171353/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[22, 7, 25, 317, 326, 293, 277],⟨areaIndex (1,4,8),true,(7571/62500)⟩⟩, .regular ⟨.polynomial 51,[14, 41, 297],⟨areaIndex (0,2,8),true,(379043/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 11, 293],⟨areaIndex (0,3,5),true,(441209/1000000)⟩⟩, .regular ⟨.polynomial 21,[320, 12, 10],⟨areaIndex (0,4,5),true,(372597/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[303, 300, 9],⟨areaIndex (2,5,8),true,(292739/1000000)⟩⟩, .regular ⟨.polynomial 24,[296, 46, 10],⟨areaIndex (3,5,7),true,(328297/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (2,4,9),false,(149121/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(372597/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (3,4,5),false,(33949/125000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(149121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[291, 12, 330, 23, 327, 11, 303],⟨areaIndex (4,7,8),true,(51011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[291, 22, 11, 24, 30, 313, 303],⟨areaIndex (3,7,9),true,(137717/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(137717/1000000)⟩, ⟨areaIndex (4,7,8),true,(51011/500000)⟩, ⟨areaIndex (2,3,4),false,(149121/500000)⟩,
   ⟨areaIndex (3,4,5),false,(33949/125000)⟩, ⟨areaIndex (0,2,5),true,(372597/1000000)⟩, ⟨areaIndex (2,4,9),false,(149121/500000)⟩,
   ⟨areaIndex (3,5,7),true,(328297/1000000)⟩, ⟨areaIndex (2,5,8),true,(292739/1000000)⟩, ⟨areaIndex (0,4,5),true,(372597/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(441209/1000000)⟩, ⟨areaIndex (0,2,8),true,(379043/1000000)⟩, ⟨areaIndex (1,4,8),true,(7571/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[288, 19, 21, 329, 34, 29, 37],⟨areaIndex (1,3,8),true,(88557/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[289, 20, 22, 330, 48, 319, 17],⟨areaIndex (1,7,8),true,(2249/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[290, 21, 23, 331, 334, 53, 8],⟨areaIndex (3,7,8),true,(16149/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[287, 26, 321, 21, 49, 13, 332],⟨areaIndex (0,7,8),true,(142003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[48, 312, 2, 22, 33, 320, 309],⟨areaIndex (3,4,7),true,(63963/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[285, 308, 25, 4, 285],⟨areaIndex (1,5,8),false,(542943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[286, 309, 26, 5, 30, 42],⟨areaIndex (2,3,8),true,(137813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[287, 310, 27, 6, 33, 252],⟨areaIndex (2,5,8),false,(474979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[253, 14, 319, 22, 348, 42, 346],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[254, 15, 320, 23, 11, 12],⟨areaIndex (3,4,7),false,(4087/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[255, 313, 17, 3, 350, 44, 348],⟨areaIndex (0,1,8),true,(15989/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[256, 314, 18, 4, 15, 20],⟨areaIndex (0,5,8),true,(180607/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(180607/1000000)⟩, ⟨areaIndex (0,1,8),true,(15989/100000)⟩, ⟨areaIndex (3,4,7),false,(4087/15625)⟩,
   ⟨areaIndex (0,1,7),true,(457/4000)⟩, ⟨areaIndex (2,5,8),false,(474979/1000000)⟩, ⟨areaIndex (2,3,8),true,(137813/500000)⟩,
   ⟨areaIndex (1,5,8),false,(542943/1000000)⟩, ⟨areaIndex (3,4,7),true,(63963/500000)⟩, ⟨areaIndex (0,7,8),true,(142003/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(16149/125000)⟩, ⟨areaIndex (1,7,8),true,(2249/20000)⟩, ⟨areaIndex (1,3,8),true,(88557/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[257, 315, 19, 5, 297, 295],⟨areaIndex (1,2,8),false,(669899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[258, 316, 20, 6, 39, 50],⟨areaIndex (1,5,8),true,(32283/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[259, 317, 21, 7, 259],⟨areaIndex (2,3,8),false,(521261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[260, 318, 22, 8, 50, 322],⟨areaIndex (4,5,8),true,(101971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 33, 324, 327, 20, 26],⟨areaIndex (0,2,7),true,(147169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 34, 325, 328, 52, 30],⟨areaIndex (2,4,7),true,(17203/100000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 35],⟨areaIndex (1,3,5),true,(726039/1000000)⟩⟩, .regular ⟨.polynomial 32,[327, 16],⟨areaIndex (2,3,5),true,(364521/500000)⟩⟩,
   .regular ⟨.polynomial 33,[328, 21],⟨areaIndex (2,4,5),true,(43867/62500)⟩⟩, .regular ⟨.polynomial 34,[12, 353, 341],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 18, 330],⟨areaIndex (0,2,8),true,(95543/250000)⟩⟩, .regular ⟨.polynomial 36,[38, 11, 326],⟨areaIndex (0,3,5),true,(5551/12500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(5551/12500)⟩, ⟨areaIndex (0,2,8),true,(95543/250000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩,
   ⟨areaIndex (2,4,5),true,(43867/62500)⟩, ⟨areaIndex (2,3,5),true,(364521/500000)⟩, ⟨areaIndex (1,3,5),true,(726039/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(17203/100000)⟩, ⟨areaIndex (0,2,7),true,(147169/1000000)⟩, ⟨areaIndex (4,5,8),true,(101971/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(521261/1000000)⟩, ⟨areaIndex (1,5,8),true,(32283/125000)⟩, ⟨areaIndex (1,2,8),false,(669899/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[356, 351, 24],⟨areaIndex (0,3,9),true,(323717/1000000)⟩⟩, .regular ⟨.polynomial 39,[43, 343, 7],⟨areaIndex (1,2,4),true,(199429/500000)⟩⟩,
   .regular ⟨.polynomial 58,[44, 24, 334],⟨areaIndex (1,2,8),true,(169639/500000)⟩⟩, .regular ⟨.polynomial 40,[347, 345, 22],⟨areaIndex (1,3,4),true,(156963/500000)⟩⟩,
   .regular ⟨.polynomial 41,[39, 14, 12],⟨areaIndex (1,4,5),true,(481371/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 30, 46],⟨areaIndex (4,5,7),true,(77683/250000)⟩⟩,
   .regular ⟨.polynomial 4,[370, 9, 34, 4, 322],⟨areaIndex (1,2,5),true,(242619/1000000)⟩⟩, .regular ⟨.polynomial 55,[35, 339, 8, 342, 23],⟨areaIndex (0,2,7),true,(73891/500000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 346, 355, 348, 37],⟨areaIndex (1,2,3),true,(80651/500000)⟩⟩, .regular ⟨.polynomial 7,[12, 341, 46, 344, 25],⟨areaIndex (2,4,7),true,(43013/250000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 341, 10, 6, 314],⟨areaIndex (0,3,4),true,(5281/31250)⟩⟩, .regular ⟨.polynomial 48,[39, 338, 11, 42, 280],⟨areaIndex (0,5,8),true,(181533/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(181533/1000000)⟩, ⟨areaIndex (0,3,4),true,(5281/31250)⟩, ⟨areaIndex (2,4,7),true,(43013/250000)⟩,
   ⟨areaIndex (1,2,3),true,(80651/500000)⟩, ⟨areaIndex (0,2,7),true,(73891/500000)⟩, ⟨areaIndex (1,2,5),true,(242619/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(77683/250000)⟩, ⟨areaIndex (1,4,5),true,(481371/1000000)⟩, ⟨areaIndex (1,3,4),true,(156963/500000)⟩,
   ⟨areaIndex (1,2,8),true,(169639/500000)⟩, ⟨areaIndex (1,2,4),true,(199429/500000)⟩, ⟨areaIndex (0,3,9),true,(323717/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 10,[15, 339, 43, 343, 281],⟨areaIndex (4,5,8),true,(101983/1000000)⟩⟩, .regular ⟨.polynomial 57,[357, 3, 355, 51, 27],⟨areaIndex (1,2,7),true,(134917/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 341, 37, 45, 23],⟨areaIndex (1,5,8),true,(51893/200000)⟩⟩, .regular ⟨.polynomial 49,[350, 50, 347, 10, 46, 357, 323],⟨areaIndex (5,7,8),true,(107307/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 38, 343, 2, 47, 360, 25],⟨areaIndex (1,5,7),true,(233573/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 48, 346, 45, 370, 21, 319],⟨areaIndex (0,3,8),true,(17233/100000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 350, 345, 4, 41, 353, 36],⟨areaIndex (2,3,7),true,(208147/1000000)⟩⟩, .regular ⟨.polynomial 16,[379, 346, 372, 23, 20, 350, 332],⟨areaIndex (2,4,8),true,(88689/500000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 14, 20, 362, 382, 39, 324],⟨areaIndex (0,4,7),true,(36987/250000)⟩⟩, .regular ⟨.polynomial 18,[23, 8, 26, 374, 383, 350, 334],⟨areaIndex (1,4,8),true,(60667/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 42, 354],⟨areaIndex (0,2,8),true,(76557/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 11, 350],⟨areaIndex (0,3,5),true,(446863/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(446863/1000000)⟩, ⟨areaIndex (0,2,8),true,(76557/200000)⟩, ⟨areaIndex (1,4,8),true,(60667/500000)⟩,
   ⟨areaIndex (0,4,7),true,(36987/250000)⟩, ⟨areaIndex (2,4,8),true,(88689/500000)⟩, ⟨areaIndex (2,3,7),true,(208147/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(17233/100000)⟩, ⟨areaIndex (1,5,7),true,(233573/1000000)⟩, ⟨areaIndex (5,7,8),true,(107307/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(51893/200000)⟩, ⟨areaIndex (1,2,7),true,(134917/1000000)⟩, ⟨areaIndex (4,5,8),true,(101983/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 21,[377, 12, 11],⟨areaIndex (0,4,5),true,(94129/250000)⟩⟩, .regular ⟨.polynomial 53,[360, 357, 9],⟨areaIndex (2,5,8),true,(293307/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[353, 47, 10],⟨areaIndex (3,5,7),true,(329499/1000000)⟩⟩, .regular ⟨.polynomial 25,[30],⟨areaIndex (2,4,9),false,(18633/62500)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(94129/250000)⟩⟩, .regular ⟨.polynomial 29,[33],⟨areaIndex (3,4,5),false,(135479/500000)⟩⟩,
   .regular ⟨.polynomial 30,[33],⟨areaIndex (2,3,4),false,(18633/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[348, 12, 387, 23, 384, 11, 360],⟨areaIndex (4,7,8),true,(51039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[348, 22, 11, 24, 31, 370, 360],⟨areaIndex (3,7,9),true,(138027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[345, 20, 21, 386, 35, 29, 38],⟨areaIndex (1,3,8),true,(88621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[346, 21, 22, 387, 49, 376, 17],⟨areaIndex (1,7,8),true,(56321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[347, 22, 23, 388, 391, 54, 8],⟨areaIndex (3,7,8),true,(64759/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(64759/500000)⟩, ⟨areaIndex (1,7,8),true,(56321/500000)⟩, ⟨areaIndex (1,3,8),true,(88621/250000)⟩,
   ⟨areaIndex (3,7,9),true,(138027/1000000)⟩, ⟨areaIndex (4,7,8),true,(51039/500000)⟩, ⟨areaIndex (2,3,4),false,(18633/62500)⟩,
   ⟨areaIndex (3,4,5),false,(135479/500000)⟩, ⟨areaIndex (0,2,5),true,(94129/250000)⟩, ⟨areaIndex (2,4,9),false,(18633/62500)⟩,
   ⟨areaIndex (3,5,7),true,(329499/1000000)⟩, ⟨areaIndex (2,5,8),true,(293307/1000000)⟩, ⟨areaIndex (0,4,5),true,(94129/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[344, 26, 378, 22, 49, 13, 389],⟨areaIndex (0,7,8),true,(142567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[48, 369, 2, 23, 33, 377, 366],⟨areaIndex (3,4,7),true,(25589/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[342, 365, 23, 4, 342],⟨areaIndex (1,5,8),false,(542687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[343, 366, 24, 5, 30, 43],⟨areaIndex (2,3,8),true,(276149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[344, 367, 25, 6, 33, 309],⟨areaIndex (2,5,8),false,(118579/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[310, 14, 376, 22, 10, 11],⟨areaIndex (3,4,7),false,(65331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[311, 369, 16, 2, 406, 44, 404],⟨areaIndex (0,1,8),true,(8001/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[312, 370, 17, 3, 14, 19],⟨areaIndex (0,5,8),true,(183113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[313, 371, 18, 4, 353, 351],⟨areaIndex (1,2,8),false,(83731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[314, 372, 19, 5, 38, 50],⟨areaIndex (1,5,8),true,(16229/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[315, 373, 20, 6, 315],⟨areaIndex (2,3,8),false,(520693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[316, 374, 21, 7, 50, 378],⟨areaIndex (4,5,8),true,(102041/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(102041/1000000)⟩, ⟨areaIndex (2,3,8),false,(520693/1000000)⟩, ⟨areaIndex (1,5,8),true,(16229/62500)⟩,
   ⟨areaIndex (1,2,8),false,(83731/125000)⟩, ⟨areaIndex (0,5,8),true,(183113/1000000)⟩, ⟨areaIndex (0,1,8),true,(8001/50000)⟩,
   ⟨areaIndex (3,4,7),false,(65331/250000)⟩, ⟨areaIndex (2,5,8),false,(118579/250000)⟩, ⟨areaIndex (2,3,8),true,(276149/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(542687/1000000)⟩, ⟨areaIndex (3,4,7),true,(25589/200000)⟩, ⟨areaIndex (0,7,8),true,(142567/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 32, 380, 383, 19, 25],⟨areaIndex (0,2,7),true,(148877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 33, 381, 384, 52, 29],⟨areaIndex (2,4,7),true,(43099/250000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 34],⟨areaIndex (1,3,5),true,(726799/1000000)⟩⟩, .regular ⟨.polynomial 32,[383, 15],⟨areaIndex (2,3,5),true,(91171/125000)⟩⟩,
   .regular ⟨.polynomial 33,[384, 20],⟨areaIndex (2,4,5),true,(87741/125000)⟩⟩, .regular ⟨.polynomial 35,[4, 16, 385],⟨areaIndex (0,2,8),true,(96111/250000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 10, 381],⟨areaIndex (0,3,5),true,(448443/1000000)⟩⟩, .regular ⟨.polynomial 37,[411, 406, 22],⟨areaIndex (0,3,9),true,(324027/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[42, 398, 6],⟨areaIndex (1,2,4),true,(400313/1000000)⟩⟩, .regular ⟨.polynomial 58,[43, 22, 389],⟨areaIndex (1,2,8),true,(340559/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[402, 400, 20],⟨areaIndex (1,3,4),true,(62789/200000)⟩⟩, .regular ⟨.polynomial 41,[37, 13, 11],⟨areaIndex (1,4,5),true,(483039/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(483039/1000000)⟩, ⟨areaIndex (1,3,4),true,(62789/200000)⟩, ⟨areaIndex (1,2,8),true,(340559/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(400313/1000000)⟩, ⟨areaIndex (0,3,9),true,(324027/1000000)⟩, ⟨areaIndex (0,3,5),true,(448443/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(96111/250000)⟩, ⟨areaIndex (2,4,5),true,(87741/125000)⟩, ⟨areaIndex (2,3,5),true,(91171/125000)⟩,
   ⟨areaIndex (1,3,5),true,(726799/1000000)⟩, ⟨areaIndex (2,4,7),true,(43099/250000)⟩, ⟨areaIndex (0,2,7),true,(148877/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[12, 28, 44],⟨areaIndex (4,5,7),true,(155713/500000)⟩⟩, .regular ⟨.polynomial 4,[425, 8, 32, 4, 377],⟨areaIndex (1,2,5),true,(245019/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[33, 394, 8, 397, 21],⟨areaIndex (0,2,7),true,(74601/500000)⟩⟩, .regular ⟨.polynomial 45,[6, 401, 410, 403, 35],⟨areaIndex (1,2,3),true,(161817/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 396, 44, 399, 23],⟨areaIndex (2,4,7),true,(172407/1000000)⟩⟩, .regular ⟨.polynomial 46,[67, 396, 10, 6, 369],⟨areaIndex (0,3,4),true,(10649/62500)⟩⟩,
   .regular ⟨.polynomial 48,[37, 393, 11, 40, 335],⟨areaIndex (0,5,8),true,(22953/125000)⟩⟩, .regular ⟨.polynomial 10,[14, 394, 41, 398, 336],⟨areaIndex (4,5,8),true,(102047/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[412, 3, 410, 49, 26],⟨areaIndex (1,2,7),true,(135431/1000000)⟩⟩, .regular ⟨.polynomial 59,[11, 396, 35, 43, 22],⟨areaIndex (1,5,8),true,(260507/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[405, 48, 402, 10, 44, 412, 378],⟨areaIndex (5,7,8),true,(107599/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 36, 398, 2, 45, 415, 24],⟨areaIndex (1,5,7),true,(5859/25000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(5859/25000)⟩, ⟨areaIndex (5,7,8),true,(107599/1000000)⟩, ⟨areaIndex (1,5,8),true,(260507/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(135431/1000000)⟩, ⟨areaIndex (4,5,8),true,(102047/1000000)⟩, ⟨areaIndex (0,5,8),true,(22953/125000)⟩,
   ⟨areaIndex (0,3,4),true,(10649/62500)⟩, ⟨areaIndex (2,4,7),true,(172407/1000000)⟩, ⟨areaIndex (1,2,3),true,(161817/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(74601/500000)⟩, ⟨areaIndex (1,2,5),true,(245019/1000000)⟩, ⟨areaIndex (4,5,7),true,(155713/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 14,[6, 46, 401, 43, 425, 20, 374],⟨areaIndex (0,3,8),true,(3467/20000)⟩⟩, .regular ⟨.polynomial 15,[22, 405, 400, 4, 39, 408, 34],⟨areaIndex (2,3,7),true,(208507/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[434, 401, 427, 22, 20, 405, 387],⟨areaIndex (2,4,8),true,(44413/250000)⟩⟩, .regular ⟨.polynomial 17,[77, 14, 20, 417, 437, 37, 379],⟨areaIndex (0,4,7),true,(14857/100000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 8, 25, 429, 438, 405, 389],⟨areaIndex (1,4,8),true,(30359/250000)⟩⟩, .regular ⟨.polynomial 51,[14, 40, 409],⟨areaIndex (0,2,8),true,(384769/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 11, 405],⟨areaIndex (0,3,5),true,(224987/500000)⟩⟩, .regular ⟨.polynomial 21,[432, 12, 11],⟨areaIndex (0,4,5),true,(378671/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[415, 412, 9],⟨areaIndex (2,5,8),true,(293599/1000000)⟩⟩, .regular ⟨.polynomial 24,[408, 45, 10],⟨areaIndex (3,5,7),true,(330117/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (2,4,9),false,(37259/125000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(378671/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(378671/1000000)⟩, ⟨areaIndex (2,4,9),false,(37259/125000)⟩, ⟨areaIndex (3,5,7),true,(330117/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(293599/1000000)⟩, ⟨areaIndex (0,4,5),true,(378671/1000000)⟩, ⟨areaIndex (0,3,5),true,(224987/500000)⟩,
   ⟨areaIndex (0,2,8),true,(384769/1000000)⟩, ⟨areaIndex (1,4,8),true,(30359/250000)⟩, ⟨areaIndex (0,4,7),true,(14857/100000)⟩,
   ⟨areaIndex (2,4,8),true,(44413/250000)⟩, ⟨areaIndex (2,3,7),true,(208507/1000000)⟩, ⟨areaIndex (0,3,8),true,(3467/20000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 29,[32],⟨areaIndex (3,4,5),false,(33829/125000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(37259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[403, 12, 442, 23, 439, 11, 415],⟨areaIndex (4,7,8),true,(25527/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[403, 22, 11, 24, 31, 425, 415],⟨areaIndex (3,7,9),true,(138181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[400, 20, 21, 441, 90, 29, 37],⟨areaIndex (1,3,8),true,(44327/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[401, 21, 22, 442, 104, 431, 17],⟨areaIndex (1,7,8),true,(56369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[402, 22, 23, 443, 446, 52, 8],⟨areaIndex (3,7,8),true,(12969/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[399, 26, 433, 22, 48, 13, 444],⟨areaIndex (0,7,8),true,(8929/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[47, 424, 2, 23, 33, 432, 421],⟨areaIndex (3,4,7),true,(63977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[397, 420, 23, 4, 397],⟨areaIndex (1,5,8),false,(108511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[398, 421, 24, 5, 30, 42],⟨areaIndex (2,3,8),true,(276411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[399, 422, 25, 6, 33, 364],⟨areaIndex (2,5,8),false,(473969/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(473969/1000000)⟩, ⟨areaIndex (2,3,8),true,(276411/1000000)⟩, ⟨areaIndex (1,5,8),false,(108511/200000)⟩,
   ⟨areaIndex (3,4,7),true,(63977/500000)⟩, ⟨areaIndex (0,7,8),true,(8929/62500)⟩, ⟨areaIndex (3,7,8),true,(12969/100000)⟩,
   ⟨areaIndex (1,7,8),true,(56369/500000)⟩, ⟨areaIndex (1,3,8),true,(44327/125000)⟩, ⟨areaIndex (3,7,9),true,(138181/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25527/250000)⟩, ⟨areaIndex (2,3,4),false,(37259/125000)⟩, ⟨areaIndex (3,4,5),false,(33829/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[365, 14, 431, 22, 10, 11],⟨areaIndex (3,4,7),false,(261201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[366, 424, 16, 2, 461, 99, 459],⟨areaIndex (0,1,8),true,(160087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[367, 425, 17, 3, 14, 19],⟨areaIndex (0,5,8),true,(36897/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[368, 426, 18, 4, 408, 406],⟨areaIndex (1,2,8),false,(669821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[369, 427, 19, 5, 369],⟨areaIndex (2,3,8),false,(520401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[370, 428, 20, 6, 48, 432],⟨areaIndex (4,5,8),true,(102077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 31, 434, 437, 18, 24],⟨areaIndex (0,2,7),true,(74899/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 32, 435, 438, 50, 28],⟨areaIndex (2,4,7),true,(172587/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 33],⟨areaIndex (1,3,5),true,(727187/1000000)⟩⟩, .regular ⟨.polynomial 32,[437, 14],⟨areaIndex (2,3,5),true,(36477/50000)⟩⟩,
   .regular ⟨.polynomial 33,[438, 19],⟨areaIndex (2,4,5),true,(350979/500000)⟩⟩, .regular ⟨.polynomial 35,[4, 15, 439],⟨areaIndex (0,2,8),true,(192831/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(192831/500000)⟩, ⟨areaIndex (2,4,5),true,(350979/500000)⟩, ⟨areaIndex (2,3,5),true,(36477/50000)⟩,
   ⟨areaIndex (1,3,5),true,(727187/1000000)⟩, ⟨areaIndex (2,4,7),true,(172587/1000000)⟩, ⟨areaIndex (0,2,7),true,(74899/500000)⟩,
   ⟨areaIndex (4,5,8),true,(102077/1000000)⟩, ⟨areaIndex (2,3,8),false,(520401/1000000)⟩, ⟨areaIndex (1,2,8),false,(669821/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(36897/200000)⟩, ⟨areaIndex (0,1,8),true,(160087/1000000)⟩, ⟨areaIndex (3,4,7),false,(261201/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 36,[35, 9, 435],⟨areaIndex (0,3,5),true,(90167/200000)⟩⟩, .regular ⟨.polynomial 37,[465, 460, 21],⟨areaIndex (0,3,9),true,(324181/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[41, 452, 6],⟨areaIndex (1,2,4),true,(200509/500000)⟩⟩, .regular ⟨.polynomial 58,[42, 21, 443],⟨areaIndex (1,2,8),true,(341169/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[456, 454, 19],⟨areaIndex (1,3,4),true,(156977/500000)⟩⟩, .regular ⟨.polynomial 41,[36, 43, 11],⟨areaIndex (1,4,5),true,(24201/50000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 27, 43],⟨areaIndex (4,5,7),true,(38973/125000)⟩⟩, .regular ⟨.polynomial 4,[479, 8, 31, 4, 431],⟨areaIndex (1,2,5),true,(7697/31250)⟩⟩,
   .regular ⟨.polynomial 55,[32, 448, 8, 451, 20],⟨areaIndex (0,2,7),true,(149973/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 455, 464, 457, 34],⟨areaIndex (1,2,3),true,(40517/250000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 450, 43, 453, 22],⟨areaIndex (2,4,7),true,(10787/62500)⟩⟩, .regular ⟨.polynomial 46,[121, 450, 10, 6, 423],⟨areaIndex (0,3,4),true,(171147/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(171147/1000000)⟩, ⟨areaIndex (2,4,7),true,(10787/62500)⟩, ⟨areaIndex (1,2,3),true,(40517/250000)⟩,
   ⟨areaIndex (0,2,7),true,(149973/1000000)⟩, ⟨areaIndex (1,2,5),true,(7697/31250)⟩, ⟨areaIndex (4,5,7),true,(38973/125000)⟩,
   ⟨areaIndex (1,4,5),true,(24201/50000)⟩, ⟨areaIndex (1,3,4),true,(156977/500000)⟩, ⟨areaIndex (1,2,8),true,(341169/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(200509/500000)⟩, ⟨areaIndex (0,3,9),true,(324181/1000000)⟩, ⟨areaIndex (0,3,5),true,(90167/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 48,[36, 447, 11, 39, 389],⟨areaIndex (0,5,8),true,(46191/250000)⟩⟩, .regular ⟨.polynomial 10,[14, 448, 40, 452, 390],⟨areaIndex (4,5,8),true,(319/3125)⟩⟩,
   .regular ⟨.polynomial 57,[466, 3, 464, 48, 25],⟨areaIndex (1,2,7),true,(135689/1000000)⟩⟩, .regular ⟨.polynomial 59,[11, 450, 34, 42, 22],⟨areaIndex (1,5,8),true,(65259/250000)⟩⟩,
   .regular ⟨.polynomial 49,[459, 47, 456, 10, 43, 466, 432],⟨areaIndex (5,7,8),true,(107763/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 35, 452, 2, 44, 469, 24],⟨areaIndex (1,5,7),true,(117381/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 45, 455, 42, 479, 20, 428],⟨areaIndex (0,3,8),true,(86953/500000)⟩⟩, .regular ⟨.polynomial 15,[22, 459, 454, 4, 38, 462, 33],⟨areaIndex (2,3,7),true,(208691/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[488, 455, 481, 22, 20, 459, 441],⟨areaIndex (2,4,8),true,(177799/1000000)⟩⟩, .regular ⟨.polynomial 17,[131, 14, 20, 471, 491, 36, 433],⟨areaIndex (0,4,7),true,(18613/125000)⟩⟩,
   .regular ⟨.polynomial 18,[132, 8, 25, 483, 492, 459, 443],⟨areaIndex (1,4,8),true,(7593/62500)⟩⟩, .regular ⟨.polynomial 51,[14, 39, 463],⟨areaIndex (0,2,8),true,(385837/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(385837/1000000)⟩, ⟨areaIndex (1,4,8),true,(7593/62500)⟩, ⟨areaIndex (0,4,7),true,(18613/125000)⟩,
   ⟨areaIndex (2,4,8),true,(177799/1000000)⟩, ⟨areaIndex (2,3,7),true,(208691/1000000)⟩, ⟨areaIndex (0,3,8),true,(86953/500000)⟩,
   ⟨areaIndex (1,5,7),true,(117381/500000)⟩, ⟨areaIndex (5,7,8),true,(107763/1000000)⟩, ⟨areaIndex (1,5,8),true,(65259/250000)⟩,
   ⟨areaIndex (1,2,7),true,(135689/1000000)⟩, ⟨areaIndex (4,5,8),true,(319/3125)⟩, ⟨areaIndex (0,5,8),true,(46191/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 20,[5, 11, 459],⟨areaIndex (0,3,5),true,(45167/100000)⟩⟩, .regular ⟨.polynomial 21,[486, 12, 11],⟨areaIndex (0,4,5),true,(94961/250000)⟩⟩,
   .regular ⟨.polynomial 53,[469, 466, 9],⟨areaIndex (2,5,8),true,(293763/1000000)⟩⟩, .regular ⟨.polynomial 24,[462, 44, 10],⟨areaIndex (3,5,7),true,(330453/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (2,4,9),false,(149021/500000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(94961/250000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (3,4,5),false,(13523/50000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(149021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[457, 12, 496, 23, 493, 11, 469],⟨areaIndex (4,7,8),true,(102123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[457, 22, 11, 24, 31, 479, 469],⟨areaIndex (3,7,9),true,(138259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[454, 20, 21, 495, 144, 29, 37],⟨areaIndex (1,3,8),true,(70937/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[455, 21, 22, 496, 158, 485, 17],⟨areaIndex (1,7,8),true,(112787/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(112787/1000000)⟩, ⟨areaIndex (1,3,8),true,(70937/200000)⟩, ⟨areaIndex (3,7,9),true,(138259/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(102123/1000000)⟩, ⟨areaIndex (2,3,4),false,(149021/500000)⟩, ⟨areaIndex (3,4,5),false,(13523/50000)⟩,
   ⟨areaIndex (0,2,5),true,(94961/250000)⟩, ⟨areaIndex (2,4,9),false,(149021/500000)⟩, ⟨areaIndex (3,5,7),true,(330453/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(293763/1000000)⟩, ⟨areaIndex (0,4,5),true,(94961/250000)⟩, ⟨areaIndex (0,3,5),true,(45167/100000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[456, 22, 23, 497, 500, 51, 8],⟨areaIndex (3,7,8),true,(16223/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[453, 26, 487, 22, 47, 13, 498],⟨areaIndex (0,7,8),true,(143023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[46, 478, 2, 23, 33, 486, 475],⟨areaIndex (3,4,7),true,(63979/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[451, 474, 23, 4, 451],⟨areaIndex (1,5,8),false,(271243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[452, 475, 24, 5, 30, 42],⟨areaIndex (2,3,8),true,(276547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[453, 476, 25, 6, 33, 418],⟨areaIndex (2,5,8),false,(236893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[419, 14, 485, 22, 10, 11],⟨areaIndex (3,4,7),false,(16321/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[420, 478, 16, 2, 515, 153, 513],⟨areaIndex (0,1,8),true,(1281/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[421, 479, 17, 3, 14, 19],⟨areaIndex (0,5,8),true,(46309/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[422, 480, 18, 4, 462, 460],⟨areaIndex (1,2,8),false,(669807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[423, 481, 19, 5, 423],⟨areaIndex (2,3,8),false,(520237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[424, 482, 20, 6, 48, 486],⟨areaIndex (4,5,8),true,(102097/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(102097/1000000)⟩, ⟨areaIndex (2,3,8),false,(520237/1000000)⟩, ⟨areaIndex (1,2,8),false,(669807/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(46309/250000)⟩, ⟨areaIndex (0,1,8),true,(1281/8000)⟩, ⟨areaIndex (3,4,7),false,(16321/62500)⟩,
   ⟨areaIndex (2,5,8),false,(236893/500000)⟩, ⟨areaIndex (2,3,8),true,(276547/1000000)⟩, ⟨areaIndex (1,5,8),false,(271243/500000)⟩,
   ⟨areaIndex (3,4,7),true,(63979/500000)⟩, ⟨areaIndex (0,7,8),true,(143023/1000000)⟩, ⟨areaIndex (3,7,8),true,(16223/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 31, 488, 491, 18, 24],⟨areaIndex (0,2,7),true,(18787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 32, 489, 492, 50, 28],⟨areaIndex (2,4,7),true,(10793/62500)⟩⟩,
   .regular ⟨.polynomial 31,[14, 33],⟨areaIndex (1,3,5),true,(3637/5000)⟩⟩, .regular ⟨.polynomial 32,[491, 14],⟨areaIndex (2,3,5),true,(364817/500000)⟩⟩,
   .regular ⟨.polynomial 33,[492, 19],⟨areaIndex (2,4,5),true,(701973/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 15, 493],⟨areaIndex (0,2,8),true,(386319/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[35, 9, 489],⟨areaIndex (0,3,5),true,(226071/500000)⟩⟩, .regular ⟨.polynomial 37,[519, 514, 21],⟨areaIndex (0,3,9),true,(324259/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[41, 506, 6],⟨areaIndex (1,2,4),true,(401377/1000000)⟩⟩, .regular ⟨.polynomial 58,[42, 21, 497],⟨areaIndex (1,2,8),true,(85369/250000)⟩⟩,
   .regular ⟨.polynomial 40,[510, 508, 19],⟨areaIndex (1,3,4),true,(156979/500000)⟩⟩, .regular ⟨.polynomial 41,[36, 43, 11],⟨areaIndex (1,4,5),true,(484621/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(484621/1000000)⟩, ⟨areaIndex (1,3,4),true,(156979/500000)⟩, ⟨areaIndex (1,2,8),true,(85369/250000)⟩,
   ⟨areaIndex (1,2,4),true,(401377/1000000)⟩, ⟨areaIndex (0,3,9),true,(324259/1000000)⟩, ⟨areaIndex (0,3,5),true,(226071/500000)⟩,
   ⟨areaIndex (0,2,8),true,(386319/1000000)⟩, ⟨areaIndex (2,4,5),true,(701973/1000000)⟩, ⟨areaIndex (2,3,5),true,(364817/500000)⟩,
   ⟨areaIndex (1,3,5),true,(3637/5000)⟩, ⟨areaIndex (2,4,7),true,(10793/62500)⟩, ⟨areaIndex (0,2,7),true,(18787/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 43,[12, 27, 43],⟨areaIndex (4,5,7),true,(311983/1000000)⟩⟩, .regular ⟨.polynomial 4,[533, 8, 31, 4, 485],⟨areaIndex (1,2,5),true,(246993/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[32, 502, 8, 505, 20],⟨areaIndex (0,2,7),true,(150391/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 509, 518, 511, 34],⟨areaIndex (1,2,3),true,(40549/250000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 504, 43, 507, 22],⟨areaIndex (2,4,7),true,(172691/1000000)⟩⟩, .regular ⟨.polynomial 46,[175, 504, 10, 6, 477],⟨areaIndex (0,3,4),true,(171563/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 501, 11, 39, 443],⟨areaIndex (0,5,8),true,(185389/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 502, 40, 506, 444],⟨areaIndex (4,5,8),true,(51049/500000)⟩⟩,
   .regular ⟨.polynomial 57,[520, 3, 518, 48, 25],⟨areaIndex (1,2,7),true,(135823/1000000)⟩⟩, .regular ⟨.polynomial 59,[11, 504, 34, 42, 22],⟨areaIndex (1,5,8),true,(65331/250000)⟩⟩,
   .regular ⟨.polynomial 49,[513, 47, 510, 10, 43, 520, 486],⟨areaIndex (5,7,8),true,(107861/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 35, 506, 2, 44, 523, 24],⟨areaIndex (1,5,7),true,(117489/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(117489/500000)⟩, ⟨areaIndex (5,7,8),true,(107861/1000000)⟩, ⟨areaIndex (1,5,8),true,(65331/250000)⟩,
   ⟨areaIndex (1,2,7),true,(135823/1000000)⟩, ⟨areaIndex (4,5,8),true,(51049/500000)⟩, ⟨areaIndex (0,5,8),true,(185389/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(171563/1000000)⟩, ⟨areaIndex (2,4,7),true,(172691/1000000)⟩, ⟨areaIndex (1,2,3),true,(40549/250000)⟩,
   ⟨areaIndex (0,2,7),true,(150391/1000000)⟩, ⟨areaIndex (1,2,5),true,(246993/1000000)⟩, ⟨areaIndex (4,5,7),true,(311983/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 14,[6, 45, 509, 42, 533, 20, 482],⟨areaIndex (0,3,8),true,(17421/100000)⟩⟩, .regular ⟨.polynomial 15,[22, 513, 508, 4, 38, 516, 33],⟨areaIndex (2,3,7),true,(208789/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[542, 509, 535, 22, 20, 513, 495],⟨areaIndex (2,4,8),true,(88939/500000)⟩⟩, .regular ⟨.polynomial 17,[185, 14, 20, 525, 545, 36, 487],⟨areaIndex (0,4,7),true,(149087/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[186, 8, 25, 537, 546, 513, 497],⟨areaIndex (1,4,8),true,(121517/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 39, 517],⟨areaIndex (0,2,8),true,(193207/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 11, 513],⟨areaIndex (0,3,5),true,(452599/1000000)⟩⟩, .regular ⟨.polynomial 21,[540, 12, 11],⟨areaIndex (0,4,5),true,(380487/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[523, 520, 9],⟨areaIndex (2,5,8),true,(293861/1000000)⟩⟩, .regular ⟨.polynomial 24,[516, 44, 10],⟨areaIndex (3,5,7),true,(66129/200000)⟩⟩,
   .regular ⟨.polynomial 25,[29],⟨areaIndex (2,4,9),false,(298027/1000000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (0,2,5),true,(380487/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(380487/1000000)⟩, ⟨areaIndex (2,4,9),false,(298027/1000000)⟩, ⟨areaIndex (3,5,7),true,(66129/200000)⟩,
   ⟨areaIndex (2,5,8),true,(293861/1000000)⟩, ⟨areaIndex (0,4,5),true,(380487/1000000)⟩, ⟨areaIndex (0,3,5),true,(452599/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(193207/500000)⟩, ⟨areaIndex (1,4,8),true,(121517/1000000)⟩, ⟨areaIndex (0,4,7),true,(149087/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(88939/500000)⟩, ⟨areaIndex (2,3,7),true,(208789/1000000)⟩, ⟨areaIndex (0,3,8),true,(17421/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[32],⟨areaIndex (3,4,5),false,(135183/500000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,3,4),false,(298027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[511, 12, 550, 23, 547, 11, 523],⟨areaIndex (4,7,8),true,(25533/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[511, 22, 11, 24, 31, 533, 523],⟨areaIndex (3,7,9),true,(138301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[508, 20, 21, 549, 198, 29, 37],⟨areaIndex (1,3,8),true,(354723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[509, 21, 22, 550, 212, 539, 17],⟨areaIndex (1,7,8),true,(112813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[510, 22, 23, 551, 554, 51, 8],⟨areaIndex (3,7,8),true,(32459/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[507, 26, 541, 22, 47, 13, 552],⟨areaIndex (0,7,8),true,(143109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[46, 532, 2, 23, 33, 540, 529],⟨areaIndex (3,4,7),true,(127961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[505, 528, 23, 4, 29, 41],⟨areaIndex (2,3,8),true,(276621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[506, 529, 24, 5, 32, 471],⟨areaIndex (2,5,8),false,(236843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[472, 13, 538, 21, 9, 10],⟨areaIndex (3,4,7),false,(130551/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(130551/500000)⟩, ⟨areaIndex (2,5,8),false,(236843/500000)⟩, ⟨areaIndex (2,3,8),true,(276621/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(127961/1000000)⟩, ⟨areaIndex (0,7,8),true,(143109/1000000)⟩, ⟨areaIndex (3,7,8),true,(32459/250000)⟩,
   ⟨areaIndex (1,7,8),true,(112813/1000000)⟩, ⟨areaIndex (1,3,8),true,(354723/1000000)⟩, ⟨areaIndex (3,7,9),true,(138301/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25533/250000)⟩, ⟨areaIndex (2,3,4),false,(298027/1000000)⟩, ⟨areaIndex (3,4,5),false,(135183/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[473, 531, 15, 2, 12, 17],⟨areaIndex (0,5,8),true,(46413/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[474, 532, 16, 3, 474],⟨areaIndex (2,3,8),false,(520139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[475, 533, 17, 4, 45, 537],⟨areaIndex (4,5,8),true,(25527/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[4, 28, 539, 542, 15, 21],⟨areaIndex (0,2,7),true,(150567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 29, 540, 543, 47, 25],⟨areaIndex (2,4,7),true,(172743/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 30],⟨areaIndex (1,3,5),true,(181881/250000)⟩⟩,
   .regular ⟨.polynomial 32,[542, 11],⟨areaIndex (2,3,5),true,(364843/500000)⟩⟩, .regular ⟨.polynomial 33,[543, 16],⟨areaIndex (2,4,5),true,(350991/500000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 12, 544],⟨areaIndex (0,2,8),true,(96669/250000)⟩⟩, .regular ⟨.polynomial 36,[32, 8, 540],⟨areaIndex (0,3,5),true,(226431/500000)⟩⟩,
   .regular ⟨.polynomial 37,[570, 565, 18],⟨areaIndex (0,3,9),true,(324301/1000000)⟩⟩, .regular ⟨.polynomial 39,[38, 557, 6],⟨areaIndex (1,2,4),true,(200783/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(200783/500000)⟩, ⟨areaIndex (0,3,9),true,(324301/1000000)⟩, ⟨areaIndex (0,3,5),true,(226431/500000)⟩,
   ⟨areaIndex (0,2,8),true,(96669/250000)⟩, ⟨areaIndex (2,4,5),true,(350991/500000)⟩, ⟨areaIndex (2,3,5),true,(364843/500000)⟩,
   ⟨areaIndex (1,3,5),true,(181881/250000)⟩, ⟨areaIndex (2,4,7),true,(172743/1000000)⟩, ⟨areaIndex (0,2,7),true,(150567/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25527/250000)⟩, ⟨areaIndex (2,3,8),false,(520139/1000000)⟩, ⟨areaIndex (0,5,8),true,(46413/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 58,[39, 18, 548],⟨areaIndex (1,2,8),true,(85409/250000)⟩⟩, .regular ⟨.polynomial 40,[561, 559, 16],⟨areaIndex (1,3,4),true,(313961/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 40, 11],⟨areaIndex (1,4,5),true,(484949/1000000)⟩⟩, .regular ⟨.polynomial 4,[583, 7, 27, 3, 535],⟨areaIndex (1,2,5),true,(247369/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 558, 567, 560, 29],⟨areaIndex (1,2,3),true,(162263/1000000)⟩⟩, .regular ⟨.polynomial 7,[9, 553, 38, 556, 18],⟨areaIndex (2,4,7),true,(34549/200000)⟩⟩,
   .regular ⟨.polynomial 46,[224, 553, 8, 4, 526],⟨areaIndex (0,3,4),true,(10737/62500)⟩⟩, .regular ⟨.polynomial 48,[31, 550, 9, 34, 492],⟨areaIndex (0,5,8),true,(185737/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 551, 35, 555, 493],⟨areaIndex (4,5,8),true,(102109/1000000)⟩⟩, .regular ⟨.polynomial 57,[569, 3, 567, 43, 21],⟨areaIndex (1,2,7),true,(27179/200000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 553, 29, 37, 20],⟨areaIndex (1,5,8),true,(26149/100000)⟩⟩, .regular ⟨.polynomial 49,[562, 42, 559, 8, 38, 569, 535],⟨areaIndex (5,7,8),true,(26979/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(26979/250000)⟩, ⟨areaIndex (1,5,8),true,(26149/100000)⟩, ⟨areaIndex (1,2,7),true,(27179/200000)⟩,
   ⟨areaIndex (4,5,8),true,(102109/1000000)⟩, ⟨areaIndex (0,5,8),true,(185737/1000000)⟩, ⟨areaIndex (0,3,4),true,(10737/62500)⟩,
   ⟨areaIndex (2,4,7),true,(34549/200000)⟩, ⟨areaIndex (1,2,3),true,(162263/1000000)⟩, ⟨areaIndex (1,2,5),true,(247369/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(484949/1000000)⟩, ⟨areaIndex (1,3,4),true,(313961/1000000)⟩, ⟨areaIndex (1,2,8),true,(85409/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 13,[17, 30, 555, 2, 39, 572, 22],⟨areaIndex (1,5,7),true,(235101/1000000)⟩⟩, .regular ⟨.polynomial 14,[6, 40, 558, 37, 582, 18, 531],⟨areaIndex (0,3,8),true,(174379/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[590, 557, 583, 19, 17, 561, 543],⟨areaIndex (2,4,8),true,(177921/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 7, 558],⟨areaIndex (0,3,5),true,(113279/250000)⟩⟩,
   .regular ⟨.polynomial 21,[585, 8, 7],⟨areaIndex (0,4,5),true,(190423/500000)⟩⟩, .regular ⟨.polynomial 22,[7, 575, 11],⟨areaIndex (1,2,4),true,(10041/25000)⟩⟩,
   .regular ⟨.polynomial 53,[569, 566, 6],⟨areaIndex (2,5,8),true,(73479/250000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (0,2,5),true,(190423/500000)⟩⟩,
   .regular ⟨.polynomial 29,[25],⟨areaIndex (3,4,5),false,(135157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[549, 12, 13, 590, 239, 19, 27],⟨areaIndex (1,3,8),true,(44343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[550, 13, 14, 591, 253, 580, 9],⟨areaIndex (1,7,8),true,(28207/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[543, 566, 12, 1, 18, 28],⟨areaIndex (2,3,8),true,(276661/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(276661/1000000)⟩, ⟨areaIndex (1,7,8),true,(28207/250000)⟩, ⟨areaIndex (1,3,8),true,(44343/125000)⟩,
   ⟨areaIndex (3,4,5),false,(135157/500000)⟩, ⟨areaIndex (0,2,5),true,(190423/500000)⟩, ⟨areaIndex (2,5,8),true,(73479/250000)⟩,
   ⟨areaIndex (1,2,4),true,(10041/25000)⟩, ⟨areaIndex (0,4,5),true,(190423/500000)⟩, ⟨areaIndex (0,3,5),true,(113279/250000)⟩,
   ⟨areaIndex (2,4,8),true,(177921/1000000)⟩, ⟨areaIndex (0,3,8),true,(174379/1000000)⟩, ⟨areaIndex (1,5,7),true,(235101/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[544, 567, 13, 2, 20, 509],⟨areaIndex (2,5,8),false,(14801/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[510, 568, 6, 1, 5, 9],⟨areaIndex (0,5,8),true,(185883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 14, 574, 577, 30, 11],⟨areaIndex (2,4,7),true,(172773/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(172773/1000000)⟩, ⟨areaIndex (0,5,8),true,(185883/1000000)⟩, ⟨areaIndex (2,5,8),false,(14801/31250)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(113279/250000)⟩, ⟨areaIndex (0,3,9),true,(324301/1000000)⟩, ⟨areaIndex (0,5,8),true,(185883/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(10041/25000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(28207/250000)⟩, ⟨areaIndex (2,3,5),true,(364843/500000)⟩, ⟨areaIndex (2,4,5),true,(350991/500000)⟩,
   ⟨areaIndex (2,4,7),true,(172773/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(135157/500000)⟩]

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
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmmpStage0
