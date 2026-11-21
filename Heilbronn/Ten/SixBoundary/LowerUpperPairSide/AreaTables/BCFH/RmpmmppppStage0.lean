module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(337403/500000)), ((21139/200000),(201211/500000)), ((145207/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((145207/250000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((338053/1000000),(749083/1000000)), ((65833/500000),(54853/100000)), ((61063/250000),(146627/200000)), ((51533/125000),(884291/1000000)), ((738759/1000000),(1)), ((119863/1000000),(135207/200000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(40591602849/50000000000)⟩, ⟨areaIndex (2,5,8),false,(137921139989/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(236495749/250000000)⟩, ⟨areaIndex (2,3,4),false,(104793/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(52452338787/100000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(74717448507/125000000000)⟩, ⟨areaIndex (0,2,9),false,(675889458133/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(439751444969/500000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(72575866893/100000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(54062459383/500000000000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(50282551493/125000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (40591602849/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (137921139989/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236495749/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (104793/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (52452338787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (74717448507/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (675889458133/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (439751444969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72575866893/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (54062459383/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (50282551493/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 1 2 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 2 1 3 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 8 2 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 0 2 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 8 0 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 8 0 2 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 9 0 2 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 7 1 3 5 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 1 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,5) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 0 1 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 1 3 4 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 1 3 4 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 1 3 7 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 5 1 3 7 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 5 2 4 7 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 7 0 1 2 4

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,3,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,2,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,2,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,4,5,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,5,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 0 4 1 2 5 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 8 1 2 3 5

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 4 8 2 3 5 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 9 0 1 2 4

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 7 9 0 2 3 4

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,2,4,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,3,5,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (3,5,7,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (0,2,4) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,3,5) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 0 7 2 3 4 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 1 7 0 2 3 4

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 1 7 2 3 4 9

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .six 4 8 0 1 2 3

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (1,3,5,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def terms90 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation91 : Relation := .fan (1,2,9) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (2,5,8) 7

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,1,2,3,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 4 8 1 2 3 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (0,2,4,7)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (0,4,5,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hbox hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   clause90_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 35, 18],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 46, 56, 53, 16],⟨areaIndex (0,2,5),true,(100847/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 45, 58, 51, 14],⟨areaIndex (0,1,9),true,(117729/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 31, 55, 42, 14],⟨areaIndex (1,2,4),true,(37409/125000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 35, 53, 37, 17],⟨areaIndex (2,4,9),true,(110951/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 30, 34, 32, 6],⟨areaIndex (2,4,7),true,(53067/500000)⟩⟩,
   .regular ⟨.polynomial 6,[59, 27, 54, 37, 10],⟨areaIndex (0,3,9),true,(37787/250000)⟩⟩, .regular ⟨.polynomial 7,[39, 28, 38, 30, 11],⟨areaIndex (3,5,9),true,(10913/62500)⟩⟩,
   .regular ⟨.polynomial 8,[60, 43, 52, 4, 23],⟨areaIndex (2,4,8),true,(127279/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 29, 46, 35, 12],⟨areaIndex (1,5,8),true,(2959/15625)⟩⟩,
   .regular ⟨.polynomial 10,[40, 30, 36, 33, 13],⟨areaIndex (4,5,8),true,(11957/125000)⟩⟩, .regular ⟨.polynomial 11,[0, 69, 37, 67, 2, 66, 13],⟨areaIndex (0,1,8),true,(22363/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(22363/200000)⟩, ⟨areaIndex (4,5,8),true,(11957/125000)⟩, ⟨areaIndex (1,5,8),true,(2959/15625)⟩,
   ⟨areaIndex (2,4,8),true,(127279/1000000)⟩, ⟨areaIndex (3,5,9),true,(10913/62500)⟩, ⟨areaIndex (0,3,9),true,(37787/250000)⟩,
   ⟨areaIndex (2,4,7),true,(53067/500000)⟩, ⟨areaIndex (2,4,9),true,(110951/1000000)⟩, ⟨areaIndex (1,2,4),true,(37409/125000)⟩,
   ⟨areaIndex (0,1,9),true,(117729/1000000)⟩, ⟨areaIndex (0,2,5),true,(100847/1000000)⟩, ⟨areaIndex (1,5,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 62, 34, 70, 47, 65, 24],⟨areaIndex (1,3,8),true,(103827/1000000)⟩⟩, .regular ⟨.polynomial 13,[34, 63, 8, 59, 44, 57, 17],⟨areaIndex (0,8,9),true,(2143/20000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 1, 39, 51, 40, 50, 23],⟨areaIndex (5,7,8),true,(33129/250000)⟩⟩, .regular ⟨.polynomial 15,[47, 69, 62, 56, 13, 51, 28],⟨areaIndex (1,5,7),true,(2271/20000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 50, 11, 70, 59, 57, 27],⟨areaIndex (1,4,7),true,(149147/1000000)⟩⟩, .regular ⟨.polynomial 17,[49, 51, 9, 58, 48, 1, 17],⟨areaIndex (1,3,7),true,(112511/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 53, 51, 6, 66, 58, 30],⟨areaIndex (1,3,8),true,(145753/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 7, 62, 59, 68, 54, 31],⟨areaIndex (1,8,9),true,(65901/500000)⟩⟩,
   .regular ⟨.polynomial 20,[71, 0, 45, 17, 70, 54, 27],⟨areaIndex (0,7,8),true,(9371/100000)⟩⟩, .regular ⟨.polynomial 21,[58, 46, 41, 62, 2, 48, 20],⟨areaIndex (2,3,7),true,(112953/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 56, 59, 46, 64, 41, 31],⟨areaIndex (5,7,9),true,(37741/200000)⟩⟩, .regular ⟨.polynomial 23,[11, 67, 58],⟨areaIndex (0,1,4),true,(59563/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(59563/200000)⟩, ⟨areaIndex (5,7,9),true,(37741/200000)⟩, ⟨areaIndex (2,3,7),true,(112953/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(9371/100000)⟩, ⟨areaIndex (1,8,9),true,(65901/500000)⟩, ⟨areaIndex (1,3,8),true,(145753/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(112511/1000000)⟩, ⟨areaIndex (1,4,7),true,(149147/1000000)⟩, ⟨areaIndex (1,5,7),true,(2271/20000)⟩,
   ⟨areaIndex (5,7,8),true,(33129/250000)⟩, ⟨areaIndex (0,8,9),true,(2143/20000)⟩, ⟨areaIndex (1,3,8),true,(103827/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[75, 3, 49],⟨areaIndex (0,2,8),true,(27971/100000)⟩⟩, .regular ⟨.polynomial 25,[66, 7, 3],⟨areaIndex (1,2,3),true,(4976/15625)⟩⟩,
   .regular ⟨.polynomial 26,[67, 9, 20],⟨areaIndex (1,2,4),true,(348281/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 52, 12],⟨areaIndex (2,5,8),true,(79629/250000)⟩⟩,
   .regular ⟨.polynomial 28,[55, 52, 5],⟨areaIndex (2,5,9),true,(74941/200000)⟩⟩, .regular ⟨.polynomial 29,[18, 46, 14],⟨areaIndex (4,5,7),true,(80293/250000)⟩⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (4,5,9),false,(125059/200000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(4976/15625)⟩⟩,
   .regular ⟨.polynomial 32,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[63],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[49, 69, 78, 22, 92, 46],⟨areaIndex (0,2,8),false,(643727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[50, 70, 79, 23, 87, 8],⟨areaIndex (2,4,8),true,(133559/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(133559/1000000)⟩, ⟨areaIndex (0,2,8),false,(643727/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(4976/15625)⟩, ⟨areaIndex (4,5,9),false,(125059/200000)⟩,
   ⟨areaIndex (4,5,7),true,(80293/250000)⟩, ⟨areaIndex (2,5,9),true,(74941/200000)⟩, ⟨areaIndex (2,5,8),true,(79629/250000)⟩,
   ⟨areaIndex (1,2,4),true,(348281/1000000)⟩, ⟨areaIndex (1,2,3),true,(4976/15625)⟩, ⟨areaIndex (0,2,8),true,(27971/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[51, 71, 80, 24, 34, 4, 38],⟨areaIndex (2,5,8),false,(601913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[2, 62, 16, 88, 89, 1],⟨areaIndex (2,4,7),true,(59779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[3, 63, 17, 89, 86, 71, 60],⟨areaIndex (3,4,7),true,(30893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[49, 61, 83, 85, 93, 21, 22],⟨areaIndex (1,7,8),true,(104771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[47, 64, 74, 81, 97, 93, 33],⟨areaIndex (0,3,7),true,(39847/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[48, 65, 75, 82, 29, 16, 27],⟨areaIndex (0,7,8),true,(34643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[49, 66, 76, 83, 79, 74, 34],⟨areaIndex (3,5,7),true,(85799/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[50, 67, 77, 84, 78, 7, 59],⟨areaIndex (4,7,8),true,(100191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[49, 33, 34, 79, 18, 77, 76],⟨areaIndex (2,3,8),true,(200847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[50, 34, 35, 80, 27, 6, 2],⟨areaIndex (3,7,8),true,(69611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[13, 66, 18, 1, 44, 93],⟨areaIndex (0,5,8),true,(54159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 67, 19, 2, 15, 84],⟨areaIndex (1,5,8),true,(245487/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(245487/1000000)⟩, ⟨areaIndex (0,5,8),true,(54159/500000)⟩, ⟨areaIndex (3,7,8),true,(69611/500000)⟩,
   ⟨areaIndex (2,3,8),true,(200847/1000000)⟩, ⟨areaIndex (4,7,8),true,(100191/1000000)⟩, ⟨areaIndex (3,5,7),true,(85799/250000)⟩,
   ⟨areaIndex (0,7,8),true,(34643/250000)⟩, ⟨areaIndex (0,3,7),true,(39847/200000)⟩, ⟨areaIndex (1,7,8),true,(104771/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(30893/250000)⟩, ⟨areaIndex (2,4,7),true,(59779/500000)⟩, ⟨areaIndex (2,5,8),false,(601913/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 68, 20, 3, 15],⟨areaIndex (2,3,8),false,(123871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 69, 21, 4, 79, 72],⟨areaIndex (4,5,8),true,(103819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[52, 20, 77, 12, 108, 26, 105],⟨areaIndex (0,1,7),true,(57303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[53, 21, 78, 13, 53],⟨areaIndex (4,5,7),false,(669019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[54, 2, 24, 16, 110, 28, 107],⟨areaIndex (0,1,8),true,(167/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[55, 3, 25, 17, 84, 74, 45],⟨areaIndex (3,8,9),true,(105363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[17, 39, 79, 81, 86, 9],⟨areaIndex (2,3,7),true,(6913/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[18, 40, 80, 82, 85, 19],⟨areaIndex (2,4,7),true,(127863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[19, 41, 81, 83, 87, 48, 2],⟨areaIndex (3,7,9),true,(107519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[5, 42, 13, 7, 90, 89, 2],⟨areaIndex (2,3,8),true,(103849/500000)⟩⟩,
   .regular ⟨.polynomial 34,[83, 14],⟨areaIndex (0,2,4),true,(700041/1000000)⟩⟩, .regular ⟨.polynomial 35,[84, 13],⟨areaIndex (2,3,5),true,(11548/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(11548/15625)⟩, ⟨areaIndex (0,2,4),true,(700041/1000000)⟩, ⟨areaIndex (2,3,8),true,(103849/500000)⟩,
   ⟨areaIndex (3,7,9),true,(107519/1000000)⟩, ⟨areaIndex (2,4,7),true,(127863/1000000)⟩, ⟨areaIndex (2,3,7),true,(6913/50000)⟩,
   ⟨areaIndex (3,8,9),true,(105363/1000000)⟩, ⟨areaIndex (0,1,8),true,(167/1000)⟩, ⟨areaIndex (4,5,7),false,(669019/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(57303/500000)⟩, ⟨areaIndex (4,5,8),true,(103819/1000000)⟩, ⟨areaIndex (2,3,8),false,(123871/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[85, 16],⟨areaIndex (2,4,5),true,(700041/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 105, 96],⟨areaIndex (0,1,4),true,(353/1000)⟩⟩,
   .regular ⟨.polynomial 38,[113, 21, 7],⟨areaIndex (0,2,3),true,(86099/200000)⟩⟩, .regular ⟨.polynomial 39,[114, 21, 88],⟨areaIndex (0,2,8),true,(81143/250000)⟩⟩,
   .regular ⟨.polynomial 40,[110, 17, 84],⟨areaIndex (0,3,5),true,(147159/500000)⟩⟩, .regular ⟨.polynomial 41,[106, 47, 10],⟨areaIndex (1,2,3),true,(343771/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[107, 49, 10],⟨areaIndex (1,2,4),true,(37001/100000)⟩⟩, .regular ⟨.polynomial 43,[108, 27, 92],⟨areaIndex (1,2,8),true,(290771/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[35, 13, 95],⟨areaIndex (3,5,7),false,(33787/50000)⟩⟩, .regular ⟨.polynomial 45,[89, 23, 54],⟨areaIndex (3,5,7),true,(182369/500000)⟩⟩,
   .regular ⟨.polynomial 46,[128, 118, 8, 7, 82],⟨areaIndex (0,1,3),true,(20181/100000)⟩⟩, .regular ⟨.polynomial 47,[39, 96, 3, 98, 34],⟨areaIndex (1,2,7),true,(94131/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94131/1000000)⟩, ⟨areaIndex (0,1,3),true,(20181/100000)⟩, ⟨areaIndex (3,5,7),true,(182369/500000)⟩,
   ⟨areaIndex (3,5,7),false,(33787/50000)⟩, ⟨areaIndex (1,2,8),true,(290771/1000000)⟩, ⟨areaIndex (1,2,4),true,(37001/100000)⟩,
   ⟨areaIndex (1,2,3),true,(343771/1000000)⟩, ⟨areaIndex (0,3,5),true,(147159/500000)⟩, ⟨areaIndex (0,2,8),true,(81143/250000)⟩,
   ⟨areaIndex (0,2,3),true,(86099/200000)⟩, ⟨areaIndex (0,1,4),true,(353/1000)⟩, ⟨areaIndex (2,4,5),true,(700041/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[105, 43, 103, 11, 39],⟨areaIndex (2,4,9),true,(60351/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 98, 15, 100, 36],⟨areaIndex (2,3,7),true,(73141/500000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 99, 38, 101, 37],⟨areaIndex (2,4,7),true,(128797/1000000)⟩⟩, .regular ⟨.polynomial 6,[12, 96, 123, 106, 41],⟨areaIndex (0,3,9),true,(21563/100000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 97, 114, 107, 42],⟨areaIndex (1,3,9),true,(154013/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 98, 108, 100, 43],⟨areaIndex (3,5,9),true,(63221/250000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 111, 126, 11, 90],⟨areaIndex (1,3,4),true,(82259/500000)⟩⟩, .regular ⟨.polynomial 52,[18, 100, 6, 102, 48],⟨areaIndex (2,3,4),true,(30517/250000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 101, 7, 103, 46],⟨areaIndex (4,5,9),true,(249441/1000000)⟩⟩, .regular ⟨.polynomial 53,[136, 21, 16, 49, 87],⟨areaIndex (0,2,5),true,(41019/250000)⟩⟩,
   .regular ⟨.polynomial 54,[50, 12, 119, 109, 49],⟨areaIndex (1,5,7),true,(190209/1000000)⟩⟩, .regular ⟨.polynomial 10,[22, 103, 55, 106, 50],⟨areaIndex (4,5,8),true,(52219/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(52219/500000)⟩, ⟨areaIndex (1,5,7),true,(190209/1000000)⟩, ⟨areaIndex (0,2,5),true,(41019/250000)⟩,
   ⟨areaIndex (4,5,9),true,(249441/1000000)⟩, ⟨areaIndex (2,3,4),true,(30517/250000)⟩, ⟨areaIndex (1,3,4),true,(82259/500000)⟩,
   ⟨areaIndex (3,5,9),true,(63221/250000)⟩, ⟨areaIndex (1,3,9),true,(154013/1000000)⟩, ⟨areaIndex (0,3,9),true,(21563/100000)⟩,
   ⟨areaIndex (2,4,7),true,(128797/1000000)⟩, ⟨areaIndex (2,3,7),true,(73141/500000)⟩, ⟨areaIndex (2,4,9),true,(60351/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[20, 104, 130, 56, 35],⟨areaIndex (0,5,8),true,(1886/15625)⟩⟩, .regular ⟨.polynomial 13,[106, 21, 12, 131, 116, 129, 51],⟨areaIndex (0,8,9),true,(163593/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[113, 67, 111, 123, 58, 68, 95],⟨areaIndex (5,7,8),true,(30477/200000)⟩⟩, .regular ⟨.polynomial 17,[27, 121, 9, 15, 118, 4, 87],⟨areaIndex (1,3,7),true,(4243/31250)⟩⟩,
   .regular ⟨.polynomial 56,[26, 60, 123, 6, 132, 56, 90],⟨areaIndex (0,1,8),true,(44611/250000)⟩⟩, .regular ⟨.polynomial 57,[10, 116, 50, 57, 1, 28, 56],⟨areaIndex (1,4,7),true,(41263/250000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 62, 112, 58, 125, 30, 92],⟨areaIndex (1,3,8),true,(171003/1000000)⟩⟩, .regular ⟨.polynomial 59,[3, 63, 45, 59, 0, 118, 58],⟨areaIndex (1,7,8),true,(57049/500000)⟩⟩,
   .regular ⟨.polynomial 60,[35, 60, 126, 32, 15, 119, 92],⟨areaIndex (1,3,7),true,(28897/200000)⟩⟩, .regular ⟨.polynomial 61,[18, 113, 49, 33, 118, 116, 24],⟨areaIndex (2,4,8),true,(70053/500000)⟩⟩,
   .regular ⟨.polynomial 62,[152, 55, 35, 1, 32, 20, 102],⟨areaIndex (0,3,7),true,(105863/500000)⟩⟩, .regular ⟨.polynomial 22,[35, 129, 132, 119, 63, 38, 104],⟨areaIndex (5,7,9),true,(114797/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(114797/500000)⟩, ⟨areaIndex (0,3,7),true,(105863/500000)⟩, ⟨areaIndex (2,4,8),true,(70053/500000)⟩,
   ⟨areaIndex (1,3,7),true,(28897/200000)⟩, ⟨areaIndex (1,7,8),true,(57049/500000)⟩, ⟨areaIndex (1,3,8),true,(171003/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(41263/250000)⟩, ⟨areaIndex (0,1,8),true,(44611/250000)⟩, ⟨areaIndex (1,3,7),true,(4243/31250)⟩,
   ⟨areaIndex (5,7,8),true,(30477/200000)⟩, ⟨areaIndex (0,8,9),true,(163593/1000000)⟩, ⟨areaIndex (0,5,8),true,(1886/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[7, 140, 131],⟨areaIndex (0,1,4),true,(91111/250000)⟩⟩, .regular ⟨.polynomial 63,[148, 2, 23],⟨areaIndex (0,2,3),true,(7047/15625)⟩⟩,
   .regular ⟨.polynomial 64,[144, 13, 118],⟨areaIndex (0,3,5),true,(19169/62500)⟩⟩, .regular ⟨.polynomial 65,[143, 13, 115],⟨areaIndex (0,4,9),true,(349593/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 7, 26],⟨areaIndex (1,2,3),true,(192449/500000)⟩⟩, .regular ⟨.polynomial 66,[29, 9, 126],⟨areaIndex (1,2,8),true,(301229/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[30, 136, 126],⟨areaIndex (1,2,9),true,(280131/1000000)⟩⟩, .regular ⟨.polynomial 68,[138, 55, 19],⟨areaIndex (1,4,5),true,(17717/40000)⟩⟩,
   .regular ⟨.polynomial 27,[131, 129, 17],⟨areaIndex (2,5,8),true,(67677/200000)⟩⟩, .regular ⟨.polynomial 28,[132, 129, 9],⟨areaIndex (2,5,9),true,(207797/500000)⟩⟩,
   .regular ⟨.polynomial 30,[25],⟨areaIndex (2,5,9),false,(750559/1000000)⟩⟩, .regular ⟨.polynomial 30,[1],⟨areaIndex (4,5,9),false,(292203/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(292203/500000)⟩, ⟨areaIndex (2,5,9),false,(750559/1000000)⟩, ⟨areaIndex (2,5,9),true,(207797/500000)⟩,
   ⟨areaIndex (2,5,8),true,(67677/200000)⟩, ⟨areaIndex (1,4,5),true,(17717/40000)⟩, ⟨areaIndex (1,2,9),true,(280131/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(301229/1000000)⟩, ⟨areaIndex (1,2,3),true,(192449/500000)⟩, ⟨areaIndex (0,4,9),true,(349593/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(19169/62500)⟩, ⟨areaIndex (0,2,3),true,(7047/15625)⟩, ⟨areaIndex (0,1,4),true,(91111/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(192449/500000)⟩⟩, .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(219483/250000)⟩⟩,
   .regular ⟨.polynomial 33,[49],⟨areaIndex (2,3,4),false,(299959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[126, 146, 155, 22, 29, 2, 1],⟨areaIndex (2,5,8),false,(291293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[77, 137, 70, 163, 160, 32, 134],⟨areaIndex (3,4,7),true,(7883/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[78, 138, 71, 164, 13, 40, 129],⟨areaIndex (4,7,9),true,(136033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[124, 136, 158, 160, 63, 21, 24],⟨areaIndex (1,7,8),true,(127103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[124, 41, 22, 43, 150, 21, 137],⟨areaIndex (4,7,8),true,(102807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[123, 140, 150, 44, 45, 18, 40],⟨areaIndex (0,3,7),true,(248473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[124, 141, 151, 45, 20, 58, 17],⟨areaIndex (0,4,7),true,(414361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[125, 142, 152, 46, 29, 54, 32],⟨areaIndex (0,7,8),true,(12173/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[126, 143, 153, 47, 156, 59, 41],⟨areaIndex (3,5,7),true,(200853/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(200853/500000)⟩, ⟨areaIndex (0,7,8),true,(12173/62500)⟩, ⟨areaIndex (0,4,7),true,(414361/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(248473/1000000)⟩, ⟨areaIndex (4,7,8),true,(102807/1000000)⟩, ⟨areaIndex (1,7,8),true,(127103/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(136033/1000000)⟩, ⟨areaIndex (3,4,7),true,(7883/62500)⟩, ⟨areaIndex (2,5,8),false,(291293/500000)⟩,
   ⟨areaIndex (2,3,4),false,(299959/1000000)⟩, ⟨areaIndex (2,4,5),false,(219483/250000)⟩, ⟨areaIndex (1,2,5),true,(192449/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[127, 144, 154, 48, 16, 59, 39],⟨areaIndex (4,5,7),true,(363639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[126, 37, 73, 156, 20, 41, 61],⟨areaIndex (2,3,8),true,(109147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[127, 38, 74, 157, 19, 49, 16],⟨areaIndex (2,8,9),true,(85349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[128, 39, 75, 158, 30, 10, 3],⟨areaIndex (3,7,8),true,(78687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[91, 144, 19, 2, 42, 25],⟨areaIndex (0,5,8),true,(131249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[92, 145, 20, 3, 16, 162],⟨areaIndex (1,5,8),true,(33197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[93, 146, 21, 4, 93],⟨areaIndex (2,3,8),false,(95123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[94, 147, 22, 5, 66, 150],⟨areaIndex (4,5,8),true,(4259/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[18, 7, 155, 53, 69, 46],⟨areaIndex (0,2,7),true,(49113/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[19, 8, 156, 54, 19],⟨areaIndex (4,5,7),false,(131227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[20, 2, 25, 36, 188, 33, 185],⟨areaIndex (0,1,8),true,(197623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[21, 3, 26, 37, 162, 152, 53],⟨areaIndex (3,8,9),true,(23703/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(23703/200000)⟩, ⟨areaIndex (0,1,8),true,(197623/1000000)⟩, ⟨areaIndex (4,5,7),false,(131227/200000)⟩,
   ⟨areaIndex (0,2,7),true,(49113/500000)⟩, ⟨areaIndex (4,5,8),true,(4259/40000)⟩, ⟨areaIndex (2,3,8),false,(95123/200000)⟩,
   ⟨areaIndex (1,5,8),true,(33197/125000)⟩, ⟨areaIndex (0,5,8),true,(131249/1000000)⟩, ⟨areaIndex (3,7,8),true,(78687/500000)⟩,
   ⟨areaIndex (2,8,9),true,(85349/500000)⟩, ⟨areaIndex (2,3,8),true,(109147/500000)⟩, ⟨areaIndex (4,5,7),true,(363639/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[20, 45, 157, 159, 23, 30],⟨areaIndex (1,2,7),true,(13691/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[21, 46, 158, 160, 73, 11],⟨areaIndex (2,3,7),true,(152827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[22, 47, 159, 161, 73, 40],⟨areaIndex (2,4,7),true,(26823/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[23, 48, 160, 162, 29, 12],⟨areaIndex (2,7,9),true,(93591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[24, 49, 161, 163, 167, 58, 4],⟨areaIndex (3,7,9),true,(24519/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[7, 50, 21, 9, 57, 77, 3],⟨areaIndex (2,3,8),true,(44747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[8, 51, 22, 10, 159, 60, 1],⟨areaIndex (3,8,9),true,(61427/500000)⟩⟩, .regular ⟨.polynomial 34,[164, 23],⟨areaIndex (0,2,4),true,(702657/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[165, 16],⟨areaIndex (2,3,5),true,(94653/125000)⟩⟩, .regular ⟨.polynomial 36,[166, 25],⟨areaIndex (2,4,5),true,(702657/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 186, 177],⟨areaIndex (0,1,4),true,(383623/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 26, 9],⟨areaIndex (0,2,3),true,(249763/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(249763/500000)⟩, ⟨areaIndex (0,1,4),true,(383623/1000000)⟩, ⟨areaIndex (2,4,5),true,(702657/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(94653/125000)⟩, ⟨areaIndex (0,2,4),true,(702657/1000000)⟩, ⟨areaIndex (3,8,9),true,(61427/500000)⟩,
   ⟨areaIndex (2,3,8),true,(44747/200000)⟩, ⟨areaIndex (3,7,9),true,(24519/200000)⟩, ⟨areaIndex (2,7,9),true,(93591/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(26823/200000)⟩, ⟨areaIndex (2,3,7),true,(152827/1000000)⟩, ⟨areaIndex (1,2,7),true,(13691/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[15, 25, 169],⟨areaIndex (0,2,8),true,(192997/500000)⟩⟩, .regular ⟨.polynomial 40,[191, 20, 165],⟨areaIndex (0,3,5),true,(317249/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 53, 12],⟨areaIndex (1,2,3),true,(10171/25000)⟩⟩, .regular ⟨.polynomial 42,[14, 57, 12],⟨areaIndex (1,2,4),true,(81739/200000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 33, 173],⟨areaIndex (1,2,8),true,(329631/1000000)⟩⟩, .regular ⟨.polynomial 69,[176, 13, 53],⟨areaIndex (2,5,9),true,(83237/200000)⟩⟩,
   .regular ⟨.polynomial 46,[208, 198, 7, 6, 162],⟨areaIndex (0,1,3),true,(246803/1000000)⟩⟩, .regular ⟨.polynomial 70,[11, 178, 69, 16, 41],⟨areaIndex (0,2,7),true,(99497/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[43, 177, 3, 179, 40],⟨areaIndex (1,2,7),true,(57031/500000)⟩⟩, .regular ⟨.polynomial 48,[73, 3, 184, 11, 120],⟨areaIndex (2,4,9),true,(128059/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 179, 16, 181, 42],⟨areaIndex (2,3,7),true,(156593/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 180, 61, 182, 43],⟨areaIndex (2,4,7),true,(33633/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(33633/250000)⟩, ⟨areaIndex (2,3,7),true,(156593/1000000)⟩, ⟨areaIndex (2,4,9),true,(128059/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(57031/500000)⟩, ⟨areaIndex (0,2,7),true,(99497/1000000)⟩, ⟨areaIndex (0,1,3),true,(246803/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(83237/200000)⟩, ⟨areaIndex (1,2,8),true,(329631/1000000)⟩, ⟨areaIndex (1,2,4),true,(81739/200000)⟩,
   ⟨areaIndex (1,2,3),true,(10171/25000)⟩, ⟨areaIndex (0,3,5),true,(317249/1000000)⟩, ⟨areaIndex (0,2,8),true,(192997/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 71,[183, 33, 6, 181, 44],⟨areaIndex (2,7,9),true,(18737/200000)⟩⟩, .regular ⟨.polynomial 6,[13, 178, 205, 188, 46],⟨areaIndex (0,3,9),true,(7543/31250)⟩⟩,
   .regular ⟨.polynomial 50,[11, 179, 79, 189, 47],⟨areaIndex (1,3,9),true,(35429/200000)⟩⟩, .regular ⟨.polynomial 7,[18, 180, 190, 182, 48],⟨areaIndex (3,5,9),true,(52721/200000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 80, 208, 12, 172],⟨areaIndex (1,3,4),true,(182461/1000000)⟩⟩, .regular ⟨.polynomial 52,[19, 182, 7, 184, 53],⟨areaIndex (2,3,4),true,(33049/250000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 183, 8, 185, 51],⟨areaIndex (4,5,9),true,(257557/1000000)⟩⟩, .regular ⟨.polynomial 53,[218, 22, 17, 54, 169],⟨areaIndex (0,2,5),true,(194441/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 184, 59, 187, 131],⟨areaIndex (4,5,8),true,(13343/125000)⟩⟩, .regular ⟨.polynomial 55,[20, 185, 211, 60, 38],⟨areaIndex (0,5,8),true,(70821/500000)⟩⟩,
   .regular ⟨.polynomial 72,[57, 48, 193, 23, 13, 211, 178],⟨areaIndex (1,5,7),true,(58353/250000)⟩⟩, .regular ⟨.polynomial 13,[188, 22, 13, 213, 198, 211, 56],⟨areaIndex (0,8,9),true,(47053/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(47053/250000)⟩, ⟨areaIndex (1,5,7),true,(58353/250000)⟩, ⟨areaIndex (0,5,8),true,(70821/500000)⟩,
   ⟨areaIndex (4,5,8),true,(13343/125000)⟩, ⟨areaIndex (0,2,5),true,(194441/1000000)⟩, ⟨areaIndex (4,5,9),true,(257557/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(33049/250000)⟩, ⟨areaIndex (1,3,4),true,(182461/1000000)⟩, ⟨areaIndex (3,5,9),true,(52721/200000)⟩,
   ⟨areaIndex (1,3,9),true,(35429/200000)⟩, ⟨areaIndex (0,3,9),true,(7543/31250)⟩, ⟨areaIndex (2,7,9),true,(18737/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[195, 77, 193, 205, 63, 75, 177],⟨areaIndex (5,7,8),true,(174579/1000000)⟩⟩, .regular ⟨.polynomial 17,[28, 203, 9, 16, 200, 2, 62],⟨areaIndex (1,3,7),true,(162807/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 65, 205, 6, 214, 61, 60],⟨areaIndex (0,1,8),true,(209231/1000000)⟩⟩, .regular ⟨.polynomial 57,[10, 198, 58, 62, 1, 29, 138],⟨areaIndex (1,4,7),true,(4959/25000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 67, 194, 63, 207, 31, 62],⟨areaIndex (1,3,8),true,(11957/62500)⟩⟩, .regular ⟨.polynomial 59,[3, 68, 49, 64, 0, 200, 140],⟨areaIndex (1,7,8),true,(7357/50000)⟩⟩,
   .regular ⟨.polynomial 60,[37, 65, 208, 33, 15, 201, 67],⟨areaIndex (1,3,7),true,(44661/250000)⟩⟩, .regular ⟨.polynomial 62,[233, 62, 35, 0, 32, 20, 183],⟨areaIndex (0,3,7),true,(254327/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[29, 11, 35, 211, 67, 198, 182],⟨areaIndex (2,4,8),true,(15113/100000)⟩⟩, .regular ⟨.polynomial 74,[17, 0, 27, 199, 208, 12, 144],⟨areaIndex (4,8,9),true,(48771/500000)⟩⟩,
   .regular ⟨.polynomial 75,[236, 64, 38, 212, 35, 21, 186],⟨areaIndex (0,7,9),true,(146849/1000000)⟩⟩, .regular ⟨.polynomial 76,[17, 0, 227, 22, 39, 42, 192],⟨areaIndex (4,7,9),true,(29947/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(29947/200000)⟩, ⟨areaIndex (0,7,9),true,(146849/1000000)⟩, ⟨areaIndex (4,8,9),true,(48771/500000)⟩,
   ⟨areaIndex (2,4,8),true,(15113/100000)⟩, ⟨areaIndex (0,3,7),true,(254327/1000000)⟩, ⟨areaIndex (1,3,7),true,(44661/250000)⟩,
   ⟨areaIndex (1,7,8),true,(7357/50000)⟩, ⟨areaIndex (1,3,8),true,(11957/62500)⟩, ⟨areaIndex (1,4,7),true,(4959/25000)⟩,
   ⟨areaIndex (0,1,8),true,(209231/1000000)⟩, ⟨areaIndex (1,3,7),true,(162807/1000000)⟩, ⟨areaIndex (5,7,8),true,(174579/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[39, 214, 217, 23, 71, 43, 189],⟨areaIndex (5,7,9),true,(125639/500000)⟩⟩, .regular ⟨.polynomial 23,[10, 225, 216],⟨areaIndex (0,1,4),true,(395231/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[30, 6, 27],⟨areaIndex (0,2,3),true,(510417/1000000)⟩⟩, .regular ⟨.polynomial 77,[195, 227, 6],⟨areaIndex (0,2,8),false,(637447/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[32, 65, 209],⟨areaIndex (0,2,8),true,(77453/200000)⟩⟩, .regular ⟨.polynomial 64,[231, 19, 205],⟨areaIndex (0,3,5),true,(163821/500000)⟩⟩,
   .regular ⟨.polynomial 65,[230, 18, 8],⟨areaIndex (0,4,9),true,(189377/500000)⟩⟩, .regular ⟨.polynomial 25,[34, 12, 32],⟨areaIndex (1,2,3),true,(449299/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[35, 14, 213],⟨areaIndex (1,2,8),true,(177101/500000)⟩⟩, .regular ⟨.polynomial 67,[36, 223, 32],⟨areaIndex (1,2,9),true,(300747/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[157, 35, 217],⟨areaIndex (3,5,7),false,(657407/1000000)⟩⟩, .regular ⟨.polynomial 27,[218, 216, 22],⟨areaIndex (2,5,8),true,(360579/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(360579/1000000)⟩, ⟨areaIndex (3,5,7),false,(657407/1000000)⟩, ⟨areaIndex (1,2,9),true,(300747/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(177101/500000)⟩, ⟨areaIndex (1,2,3),true,(449299/1000000)⟩, ⟨areaIndex (0,4,9),true,(189377/500000)⟩,
   ⟨areaIndex (0,3,5),true,(163821/500000)⟩, ⟨areaIndex (0,2,8),true,(77453/200000)⟩, ⟨areaIndex (0,2,8),false,(637447/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(510417/1000000)⟩, ⟨areaIndex (0,1,4),true,(395231/1000000)⟩, ⟨areaIndex (5,7,9),true,(125639/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[219, 35, 11],⟨areaIndex (2,5,9),true,(437963/1000000)⟩⟩, .regular ⟨.polynomial 79,[213, 69, 24],⟨areaIndex (3,5,7),true,(424953/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[29, 78, 25],⟨areaIndex (4,5,7),true,(38413/100000)⟩⟩, .regular ⟨.polynomial 30,[32],⟨areaIndex (2,5,9),false,(742443/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(562037/1000000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (1,2,5),true,(449299/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[36],⟨areaIndex (2,4,5),false,(216951/250000)⟩⟩, .regular ⟨.polynomial 33,[57],⟨areaIndex (2,3,4),false,(297343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[215, 235, 244, 29, 36, 2, 1],⟨areaIndex (2,5,8),false,(562911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[17, 226, 82, 49, 249, 39, 223],⟨areaIndex (3,4,7),true,(8257/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[211, 47, 27, 49, 237, 25, 224],⟨areaIndex (4,7,8),true,(107963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[210, 46, 237, 50, 52, 20, 45],⟨areaIndex (0,3,7),true,(290047/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(290047/1000000)⟩, ⟨areaIndex (4,7,8),true,(107963/1000000)⟩, ⟨areaIndex (3,4,7),true,(8257/62500)⟩,
   ⟨areaIndex (2,5,8),false,(562911/1000000)⟩, ⟨areaIndex (2,3,4),false,(297343/1000000)⟩, ⟨areaIndex (2,4,5),false,(216951/250000)⟩,
   ⟨areaIndex (1,2,5),true,(449299/1000000)⟩, ⟨areaIndex (4,5,9),false,(562037/1000000)⟩, ⟨areaIndex (2,5,9),false,(742443/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(38413/100000)⟩, ⟨areaIndex (3,5,7),true,(424953/1000000)⟩, ⟨areaIndex (2,5,9),true,(437963/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[211, 47, 238, 51, 22, 64, 17],⟨areaIndex (0,4,7),true,(219563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[212, 48, 239, 52, 34, 20, 37],⟨areaIndex (0,7,8),true,(227259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[211, 41, 80, 241, 18, 44, 65],⟨areaIndex (2,3,8),true,(236527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[212, 42, 81, 242, 17, 53, 14],⟨areaIndex (2,8,9),true,(181661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[213, 43, 82, 243, 33, 6, 14],⟨areaIndex (3,7,8),true,(84319/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[176, 229, 17, 2, 45, 23],⟨areaIndex (0,5,8),true,(150191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[177, 230, 18, 3, 12, 247],⟨areaIndex (1,5,8),true,(287009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[178, 231, 19, 4, 178],⟨areaIndex (2,3,8),false,(453421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[179, 232, 20, 5, 70, 235],⟨areaIndex (4,5,8),true,(109019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[14, 18, 240, 57, 73, 49],⟨areaIndex (0,2,7),true,(21089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[15, 1, 22, 37, 272, 32, 269],⟨areaIndex (0,1,8),true,(218579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[16, 2, 23, 38, 16],⟨areaIndex (4,5,8),false,(71219/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(71219/200000)⟩, ⟨areaIndex (0,1,8),true,(218579/1000000)⟩, ⟨areaIndex (0,2,7),true,(21089/200000)⟩,
   ⟨areaIndex (4,5,8),true,(109019/1000000)⟩, ⟨areaIndex (2,3,8),false,(453421/1000000)⟩, ⟨areaIndex (1,5,8),true,(287009/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(150191/1000000)⟩, ⟨areaIndex (3,7,8),true,(84319/500000)⟩, ⟨areaIndex (2,8,9),true,(181661/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(236527/1000000)⟩, ⟨areaIndex (0,7,8),true,(227259/1000000)⟩, ⟨areaIndex (0,4,7),true,(219563/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[15, 47, 241, 243, 18, 27],⟨areaIndex (1,2,7),true,(33187/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[16, 48, 242, 244, 76, 10],⟨areaIndex (2,3,7),true,(8209/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[17, 49, 243, 245, 76, 41],⟨areaIndex (2,4,7),true,(2204/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[18, 50, 244, 246, 26, 11],⟨areaIndex (2,7,9),true,(102369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[19, 51, 245, 247, 251, 60, 81],⟨areaIndex (3,7,9),true,(63059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[20, 52, 246, 248, 22, 5],⟨areaIndex (4,5,7),false,(159973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[31, 53, 13, 242, 253, 29, 2],⟨areaIndex (2,8,9),true,(36563/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 54, 20, 10, 61, 82, 5],⟨areaIndex (2,3,8),true,(2431/10000)⟩⟩,
   .regular ⟨.polynomial 34,[249, 21],⟨areaIndex (0,2,4),true,(707813/1000000)⟩⟩, .regular ⟨.polynomial 35,[250, 16],⟨areaIndex (2,3,5),true,(96061/125000)⟩⟩,
   .regular ⟨.polynomial 36,[251, 23],⟨areaIndex (2,4,5),true,(707813/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 271, 262],⟨areaIndex (0,1,4),true,(404579/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(404579/1000000)⟩, ⟨areaIndex (2,4,5),true,(707813/1000000)⟩, ⟨areaIndex (2,3,5),true,(96061/125000)⟩,
   ⟨areaIndex (0,2,4),true,(707813/1000000)⟩, ⟨areaIndex (2,3,8),true,(2431/10000)⟩, ⟨areaIndex (2,8,9),true,(36563/200000)⟩,
   ⟨areaIndex (4,5,7),false,(159973/250000)⟩, ⟨areaIndex (3,7,9),true,(63059/500000)⟩, ⟨areaIndex (2,7,9),true,(102369/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(2204/15625)⟩, ⟨areaIndex (2,3,7),true,(8209/50000)⟩, ⟨areaIndex (1,2,7),true,(33187/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[14, 24, 10],⟨areaIndex (0,2,3),true,(69959/125000)⟩⟩, .regular ⟨.polynomial 39,[15, 23, 254],⟨areaIndex (0,2,8),true,(53213/125000)⟩⟩,
   .regular ⟨.polynomial 40,[276, 20, 250],⟨areaIndex (0,3,5),true,(336191/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 56, 13],⟨areaIndex (1,2,3),true,(118893/250000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 60, 13],⟨areaIndex (1,2,4),true,(118041/250000)⟩⟩, .regular ⟨.polynomial 43,[16, 59, 258],⟨areaIndex (1,2,8),true,(46611/125000)⟩⟩,
   .regular ⟨.polynomial 69,[261, 14, 53],⟨areaIndex (2,5,9),true,(446647/1000000)⟩⟩, .regular ⟨.polynomial 46,[293, 283, 7, 6, 247],⟨areaIndex (0,1,3),true,(7157/25000)⟩⟩,
   .regular ⟨.polynomial 70,[11, 263, 72, 17, 37],⟨areaIndex (0,2,7),true,(107459/1000000)⟩⟩, .regular ⟨.polynomial 47,[39, 262, 3, 264, 36],⟨areaIndex (1,2,7),true,(27167/200000)⟩⟩,
   .regular ⟨.polynomial 48,[76, 3, 269, 11, 205],⟨areaIndex (2,4,9),true,(5507/40000)⟩⟩, .regular ⟨.polynomial 49,[13, 264, 15, 266, 38],⟨areaIndex (2,3,7),true,(167127/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(167127/1000000)⟩, ⟨areaIndex (2,4,9),true,(5507/40000)⟩, ⟨areaIndex (1,2,7),true,(27167/200000)⟩,
   ⟨areaIndex (0,2,7),true,(107459/1000000)⟩, ⟨areaIndex (0,1,3),true,(7157/25000)⟩, ⟨areaIndex (2,5,9),true,(446647/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(46611/125000)⟩, ⟨areaIndex (1,2,4),true,(118041/250000)⟩, ⟨areaIndex (1,2,3),true,(118893/250000)⟩,
   ⟨areaIndex (0,3,5),true,(336191/1000000)⟩, ⟨areaIndex (0,2,8),true,(53213/125000)⟩, ⟨areaIndex (0,2,3),true,(69959/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[13, 265, 63, 267, 39],⟨areaIndex (2,4,7),true,(35477/250000)⟩⟩, .regular ⟨.polynomial 71,[268, 18, 6, 266, 40],⟨areaIndex (2,7,9),true,(20799/200000)⟩⟩,
   .regular ⟨.polynomial 80,[6, 80, 290, 10, 255],⟨areaIndex (1,3,4),true,(193893/1000000)⟩⟩, .regular ⟨.polynomial 6,[14, 264, 291, 274, 43],⟨areaIndex (0,3,9),true,(262311/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 265, 1, 275, 44],⟨areaIndex (1,3,9),true,(52347/250000)⟩⟩, .regular ⟨.polynomial 7,[19, 266, 276, 268, 45],⟨areaIndex (3,5,9),true,(269447/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 84, 294, 13, 258],⟨areaIndex (1,3,4),true,(210097/1000000)⟩⟩, .regular ⟨.polynomial 52,[20, 268, 8, 270, 50],⟨areaIndex (2,3,4),true,(69951/500000)⟩⟩,
   .regular ⟨.polynomial 52,[21, 269, 9, 271, 48],⟨areaIndex (4,5,9),true,(264443/1000000)⟩⟩, .regular ⟨.polynomial 53,[304, 23, 18, 51, 255],⟨areaIndex (0,2,5),true,(28091/125000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 270, 58, 273, 217],⟨areaIndex (4,5,8),true,(27387/250000)⟩⟩, .regular ⟨.polynomial 55,[21, 271, 297, 59, 39],⟨areaIndex (0,5,8),true,(20159/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20159/125000)⟩, ⟨areaIndex (4,5,8),true,(27387/250000)⟩, ⟨areaIndex (0,2,5),true,(28091/125000)⟩,
   ⟨areaIndex (4,5,9),true,(264443/1000000)⟩, ⟨areaIndex (2,3,4),true,(69951/500000)⟩, ⟨areaIndex (1,3,4),true,(210097/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(269447/1000000)⟩, ⟨areaIndex (1,3,9),true,(52347/250000)⟩, ⟨areaIndex (0,3,9),true,(262311/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(193893/1000000)⟩, ⟨areaIndex (2,7,9),true,(20799/200000)⟩, ⟨areaIndex (2,4,7),true,(35477/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 72,[54, 47, 279, 24, 14, 297, 264],⟨areaIndex (1,5,7),true,(280811/1000000)⟩⟩, .regular ⟨.polynomial 13,[274, 23, 14, 299, 284, 297, 53],⟨areaIndex (0,8,9),true,(41059/200000)⟩⟩,
   .regular ⟨.polynomial 14,[281, 81, 279, 291, 62, 79, 263],⟨areaIndex (5,7,8),true,(199669/1000000)⟩⟩, .regular ⟨.polynomial 17,[29, 289, 9, 17, 286, 2, 59],⟨areaIndex (1,3,7),true,(90367/500000)⟩⟩,
   .regular ⟨.polynomial 56,[28, 64, 291, 6, 300, 58, 57],⟨areaIndex (0,1,8),true,(240339/1000000)⟩⟩, .regular ⟨.polynomial 57,[10, 284, 55, 59, 1, 30, 224],⟨areaIndex (1,4,7),true,(228029/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 66, 280, 60, 293, 32, 59],⟨areaIndex (1,3,8),true,(217803/1000000)⟩⟩, .regular ⟨.polynomial 59,[3, 67, 50, 61, 0, 286, 226],⟨areaIndex (1,7,8),true,(177721/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[39, 62, 294, 34, 15, 287, 64],⟨areaIndex (1,3,7),true,(49703/250000)⟩⟩, .regular ⟨.polynomial 73,[29, 10, 35, 296, 63, 283, 267],⟨areaIndex (2,4,8),true,(166993/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[16, 0, 27, 284, 293, 11, 229],⟨areaIndex (4,8,9),true,(106639/1000000)⟩⟩, .regular ⟨.polynomial 75,[321, 83, 38, 297, 35, 21, 271],⟨areaIndex (0,7,9),true,(19627/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(19627/125000)⟩, ⟨areaIndex (4,8,9),true,(106639/1000000)⟩, ⟨areaIndex (2,4,8),true,(166993/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(49703/250000)⟩, ⟨areaIndex (1,7,8),true,(177721/1000000)⟩, ⟨areaIndex (1,3,8),true,(217803/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(228029/1000000)⟩, ⟨areaIndex (0,1,8),true,(240339/1000000)⟩, ⟨areaIndex (1,3,7),true,(90367/500000)⟩,
   ⟨areaIndex (5,7,8),true,(199669/1000000)⟩, ⟨areaIndex (0,8,9),true,(41059/200000)⟩, ⟨areaIndex (1,5,7),true,(280811/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 22,[38, 298, 301, 22, 66, 43, 273],⟨areaIndex (5,7,9),true,(34431/125000)⟩⟩, .regular ⟨.polynomial 23,[8, 309, 300],⟨areaIndex (0,1,4),true,(426339/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[29, 62, 26],⟨areaIndex (0,2,3),true,(564633/1000000)⟩⟩, .regular ⟨.polynomial 77,[279, 311, 5],⟨areaIndex (0,2,8),false,(38849/62500)⟩⟩,
   .regular ⟨.polynomial 24,[31, 62, 293],⟨areaIndex (0,2,8),true,(213859/500000)⟩⟩, .regular ⟨.polynomial 64,[315, 17, 289],⟨areaIndex (0,3,5),true,(43409/125000)⟩⟩,
   .regular ⟨.polynomial 65,[314, 16, 7],⟨areaIndex (0,4,9),true,(202467/500000)⟩⟩, .regular ⟨.polynomial 25,[33, 10, 31],⟨areaIndex (1,2,3),true,(250887/500000)⟩⟩,
   .regular ⟨.polynomial 66,[34, 12, 297],⟨areaIndex (1,2,8),true,(101639/250000)⟩⟩, .regular ⟨.polynomial 67,[35, 307, 31],⟨areaIndex (1,2,9),true,(33283/100000)⟩⟩,
   .regular ⟨.polynomial 27,[301, 299, 19],⟨areaIndex (2,5,8),true,(385669/1000000)⟩⟩, .regular ⟨.polynomial 28,[302, 33, 10],⟨areaIndex (2,5,9),true,(472443/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(472443/1000000)⟩, ⟨areaIndex (2,5,8),true,(385669/1000000)⟩, ⟨areaIndex (1,2,9),true,(33283/100000)⟩,
   ⟨areaIndex (1,2,8),true,(101639/250000)⟩, ⟨areaIndex (1,2,3),true,(250887/500000)⟩, ⟨areaIndex (0,4,9),true,(202467/500000)⟩,
   ⟨areaIndex (0,3,5),true,(43409/125000)⟩, ⟨areaIndex (0,2,8),true,(213859/500000)⟩, ⟨areaIndex (0,2,8),false,(38849/62500)⟩,
   ⟨areaIndex (0,2,3),true,(564633/1000000)⟩, ⟨areaIndex (0,1,4),true,(426339/1000000)⟩, ⟨areaIndex (5,7,9),true,(34431/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 79,[296, 67, 21],⟨areaIndex (3,5,7),true,(461307/1000000)⟩⟩, .regular ⟨.polynomial 29,[26, 74, 22],⟨areaIndex (4,5,7),true,(20859/50000)⟩⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (2,5,9),false,(735557/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(527557/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (1,2,5),true,(250887/500000)⟩⟩, .regular ⟨.polynomial 32,[55],⟨areaIndex (3,4,5),false,(28939/125000)⟩⟩,
   .regular ⟨.polynomial 33,[34],⟨areaIndex (2,4,5),false,(430049/500000)⟩⟩, .regular ⟨.polynomial 33,[56],⟨areaIndex (2,3,4),false,(292187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[299, 319, 328, 27, 34, 3, 1],⟨areaIndex (2,5,8),false,(273287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[300, 320, 329, 28, 41, 40, 306],⟨areaIndex (3,8,9),true,(129609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[18, 311, 80, 49, 334, 38, 308],⟨areaIndex (3,4,7),true,(17247/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[296, 47, 26, 49, 322, 25, 309],⟨areaIndex (4,7,8),true,(28549/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(28549/250000)⟩, ⟨areaIndex (3,4,7),true,(17247/125000)⟩, ⟨areaIndex (3,8,9),true,(129609/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(273287/500000)⟩, ⟨areaIndex (2,3,4),false,(292187/1000000)⟩, ⟨areaIndex (2,4,5),false,(430049/500000)⟩,
   ⟨areaIndex (3,4,5),false,(28939/125000)⟩, ⟨areaIndex (1,2,5),true,(250887/500000)⟩, ⟨areaIndex (4,5,9),false,(527557/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(735557/1000000)⟩, ⟨areaIndex (4,5,7),true,(20859/50000)⟩, ⟨areaIndex (3,5,7),true,(461307/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[295, 46, 322, 50, 52, 21, 44],⟨areaIndex (0,3,7),true,(160333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[296, 47, 323, 51, 23, 64, 18],⟨areaIndex (0,4,7),true,(462879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[297, 48, 324, 52, 33, 21, 36],⟨areaIndex (0,7,8),true,(251679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[297, 311, 80, 32, 17, 322, 15],⟨areaIndex (2,8,9),true,(198989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[297, 41, 81, 327, 20, 44, 66],⟨areaIndex (2,3,8),true,(12559/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[298, 42, 82, 328, 32, 6, 16],⟨areaIndex (3,7,8),true,(44911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[261, 314, 19, 1, 44, 24],⟨areaIndex (0,5,8),true,(170707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[262, 315, 20, 2, 14, 332],⟨areaIndex (1,5,8),true,(61831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[263, 316, 21, 3, 263],⟨areaIndex (2,3,8),false,(428331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[264, 317, 22, 4, 49, 14],⟨areaIndex (2,4,8),false,(173347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[265, 318, 23, 5, 265],⟨areaIndex (3,5,8),false,(270151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[266, 319, 24, 6, 72, 322],⟨areaIndex (4,5,8),true,(112121/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(112121/1000000)⟩, ⟨areaIndex (3,5,8),false,(270151/1000000)⟩, ⟨areaIndex (2,4,8),false,(173347/500000)⟩,
   ⟨areaIndex (2,3,8),false,(428331/1000000)⟩, ⟨areaIndex (1,5,8),true,(61831/200000)⟩, ⟨areaIndex (0,5,8),true,(170707/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(44911/250000)⟩, ⟨areaIndex (2,3,8),true,(12559/50000)⟩, ⟨areaIndex (2,8,9),true,(198989/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(251679/1000000)⟩, ⟨areaIndex (0,4,7),true,(462879/1000000)⟩, ⟨areaIndex (0,3,7),true,(160333/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[17, 22, 327, 59, 358, 34, 355],⟨areaIndex (0,1,7),true,(129043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[18, 23, 328, 60, 76, 51],⟨areaIndex (0,2,7),true,(113611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[19, 2, 27, 40, 360, 36, 357],⟨areaIndex (0,1,8),true,(242469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[20, 3, 28, 41, 20],⟨areaIndex (4,5,8),false,(76859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[19, 49, 329, 331, 317, 34, 350],⟨areaIndex (0,3,7),false,(101059/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[20, 50, 330, 332, 24, 32],⟨areaIndex (1,2,7),true,(154553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[21, 51, 331, 333, 315, 343, 47],⟨areaIndex (1,3,7),false,(6353/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[22, 52, 332, 334, 81, 14],⟨areaIndex (2,3,7),true,(173497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[23, 53, 333, 335, 81, 46],⟨areaIndex (2,4,7),true,(9303/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[24, 54, 334, 336, 33, 17],⟨areaIndex (2,7,9),true,(28561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[25, 55, 335, 337, 277, 11],⟨areaIndex (3,5,7),false,(644313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[26, 56, 336, 338, 342, 65, 25],⟨areaIndex (3,7,9),true,(129251/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(129251/1000000)⟩, ⟨areaIndex (3,5,7),false,(644313/1000000)⟩, ⟨areaIndex (2,7,9),true,(28561/250000)⟩,
   ⟨areaIndex (2,4,7),true,(9303/62500)⟩, ⟨areaIndex (2,3,7),true,(173497/1000000)⟩, ⟨areaIndex (1,3,7),false,(6353/20000)⟩,
   ⟨areaIndex (1,2,7),true,(154553/1000000)⟩, ⟨areaIndex (0,3,7),false,(101059/200000)⟩, ⟨areaIndex (4,5,8),false,(76859/250000)⟩,
   ⟨areaIndex (0,1,8),true,(242469/1000000)⟩, ⟨areaIndex (0,2,7),true,(113611/1000000)⟩, ⟨areaIndex (0,1,7),true,(129043/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[27, 57, 337, 339, 29, 8],⟨areaIndex (4,5,7),false,(154929/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 58, 19, 333, 344, 37, 3],⟨areaIndex (2,8,9),true,(10093/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 59, 26, 14, 66, 88, 6],⟨areaIndex (2,3,8),true,(26181/100000)⟩⟩, .regular ⟨.polynomial 35,[340, 21],⟨areaIndex (2,3,5),true,(389747/500000)⟩⟩,
   .regular ⟨.polynomial 36,[341, 28],⟨areaIndex (2,4,5),true,(357023/500000)⟩⟩, .regular ⟨.polynomial 37,[14, 361, 352],⟨areaIndex (0,1,4),true,(428469/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 29, 10],⟨areaIndex (0,2,3),true,(303887/500000)⟩⟩, .regular ⟨.polynomial 81,[17, 29, 10],⟨areaIndex (0,2,4),true,(362669/500000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 29, 345],⟨areaIndex (0,2,8),true,(45829/100000)⟩⟩, .regular ⟨.polynomial 40,[367, 26, 341],⟨areaIndex (0,3,5),true,(356707/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 61, 14],⟨areaIndex (1,2,3),true,(263431/500000)⟩⟩, .regular ⟨.polynomial 42,[17, 65, 14],⟨areaIndex (1,2,4),true,(53143/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(53143/100000)⟩, ⟨areaIndex (1,2,3),true,(263431/500000)⟩, ⟨areaIndex (0,3,5),true,(356707/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(45829/100000)⟩, ⟨areaIndex (0,2,4),true,(362669/500000)⟩, ⟨areaIndex (0,2,3),true,(303887/500000)⟩,
   ⟨areaIndex (0,1,4),true,(428469/1000000)⟩, ⟨areaIndex (2,4,5),true,(357023/500000)⟩, ⟨areaIndex (2,3,5),true,(389747/500000)⟩,
   ⟨areaIndex (2,3,8),true,(26181/100000)⟩, ⟨areaIndex (2,8,9),true,(10093/50000)⟩, ⟨areaIndex (4,5,7),false,(154929/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 43,[18, 64, 349],⟨areaIndex (1,2,8),true,(212637/500000)⟩⟩, .regular ⟨.polynomial 82,[66, 29, 345],⟨areaIndex (1,3,5),true,(309979/500000)⟩⟩,
   .regular ⟨.polynomial 0,[361, 30, 26],⟨areaIndex (1,4,5),true,(128569/250000)⟩⟩, .regular ⟨.polynomial 69,[354, 17, 62],⟨areaIndex (2,5,9),true,(120673/250000)⟩⟩,
   .regular ⟨.polynomial 46,[386, 376, 10, 9, 340],⟨areaIndex (0,1,3),true,(162413/500000)⟩⟩, .regular ⟨.polynomial 70,[9, 356, 79, 20, 46],⟨areaIndex (0,2,7),true,(2933/25000)⟩⟩,
   .regular ⟨.polynomial 47,[49, 355, 5, 357, 45],⟨areaIndex (1,2,7),true,(157737/1000000)⟩⟩, .regular ⟨.polynomial 48,[83, 3, 362, 14, 298],⟨areaIndex (2,4,9),true,(147669/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 357, 17, 359, 47],⟨areaIndex (2,3,7),true,(88589/500000)⟩⟩, .regular ⟨.polynomial 71,[360, 19, 5, 358, 48],⟨areaIndex (2,7,9),true,(116477/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[5, 86, 382, 11, 347],⟨areaIndex (1,3,4),true,(218803/1000000)⟩⟩, .regular ⟨.polynomial 6,[16, 356, 383, 366, 51],⟨areaIndex (0,3,9),true,(1129/4000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(1129/4000)⟩, ⟨areaIndex (1,3,4),true,(218803/1000000)⟩, ⟨areaIndex (2,7,9),true,(116477/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(88589/500000)⟩, ⟨areaIndex (2,4,9),true,(147669/1000000)⟩, ⟨areaIndex (1,2,7),true,(157737/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(2933/25000)⟩, ⟨areaIndex (0,1,3),true,(162413/500000)⟩, ⟨areaIndex (2,5,9),true,(120673/250000)⟩,
   ⟨areaIndex (1,4,5),true,(128569/250000)⟩, ⟨areaIndex (1,3,5),true,(309979/500000)⟩, ⟨areaIndex (1,2,8),true,(212637/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 50,[13, 357, 1, 367, 52],⟨areaIndex (1,3,9),true,(237337/1000000)⟩⟩, .regular ⟨.polynomial 7,[21, 358, 368, 360, 53],⟨areaIndex (3,5,9),true,(55541/200000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 90, 386, 14, 350],⟨areaIndex (1,3,4),true,(118091/500000)⟩⟩, .regular ⟨.polynomial 52,[22, 360, 7, 362, 59],⟨areaIndex (2,3,4),true,(75953/500000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 361, 8, 363, 56],⟨areaIndex (4,5,9),true,(137137/500000)⟩⟩, .regular ⟨.polynomial 53,[396, 25, 19, 60, 347],⟨areaIndex (0,2,5),true,(10159/40000)⟩⟩,
   .regular ⟨.polynomial 83,[20, 15, 356, 60, 348],⟨areaIndex (0,4,5),true,(51227/500000)⟩⟩, .regular ⟨.polynomial 9,[62, 363, 17, 68, 310],⟨areaIndex (1,5,8),true,(39383/125000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 364, 390, 69, 47],⟨areaIndex (0,5,8),true,(183241/1000000)⟩⟩, .regular ⟨.polynomial 84,[83, 365, 70, 367, 48],⟨areaIndex (4,5,8),true,(59997/500000)⟩⟩,
   .regular ⟨.polynomial 72,[65, 56, 373, 28, 15, 3, 358],⟨areaIndex (1,5,7),true,(20437/62500)⟩⟩, .regular ⟨.polynomial 85,[7, 83, 368, 17, 378, 57, 42],⟨areaIndex (2,4,9),true,(153989/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(153989/1000000)⟩, ⟨areaIndex (1,5,7),true,(20437/62500)⟩, ⟨areaIndex (4,5,8),true,(59997/500000)⟩,
   ⟨areaIndex (0,5,8),true,(183241/1000000)⟩, ⟨areaIndex (1,5,8),true,(39383/125000)⟩, ⟨areaIndex (0,4,5),true,(51227/500000)⟩,
   ⟨areaIndex (0,2,5),true,(10159/40000)⟩, ⟨areaIndex (4,5,9),true,(137137/500000)⟩, ⟨areaIndex (2,3,4),true,(75953/500000)⟩,
   ⟨areaIndex (1,3,4),true,(118091/500000)⟩, ⟨areaIndex (3,5,9),true,(55541/200000)⟩, ⟨areaIndex (1,3,9),true,(237337/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 13,[369, 27, 0, 394, 379, 392, 64],⟨areaIndex (0,8,9),true,(112241/500000)⟩⟩, .regular ⟨.polynomial 14,[376, 90, 374, 23, 74, 88, 358],⟨areaIndex (5,7,8),true,(55687/250000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 49, 398, 19, 30, 89, 363],⟨areaIndex (1,4,7),true,(236289/1000000)⟩⟩, .regular ⟨.polynomial 87,[11, 385, 372, 20, 382, 0, 44],⟨areaIndex (2,4,9),true,(31967/200000)⟩⟩,
   .regular ⟨.polynomial 17,[36, 386, 14, 21, 383, 5, 73],⟨areaIndex (1,3,7),true,(3989/20000)⟩⟩, .regular ⟨.polynomial 56,[35, 78, 388, 11, 397, 72, 70],⟨areaIndex (0,1,8),true,(273843/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 381, 67, 73, 1, 37, 321],⟨areaIndex (1,4,7),true,(257567/1000000)⟩⟩, .regular ⟨.polynomial 58,[16, 80, 377, 74, 390, 39, 72],⟨areaIndex (1,3,8),true,(61111/250000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 81, 62, 75, 0, 383, 323],⟨areaIndex (1,7,8),true,(26157/125000)⟩⟩, .regular ⟨.polynomial 60,[45, 76, 391, 41, 20, 384, 78],⟨areaIndex (1,3,7),true,(216733/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[46, 77, 392, 42, 21, 385, 51],⟨areaIndex (2,5,9),true,(501873/1000000)⟩⟩, .regular ⟨.polynomial 88,[417, 381, 36, 403, 40, 394, 61],⟨areaIndex (0,1,3),true,(329311/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(329311/1000000)⟩, ⟨areaIndex (2,5,9),true,(501873/1000000)⟩, ⟨areaIndex (1,3,7),true,(216733/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26157/125000)⟩, ⟨areaIndex (1,3,8),true,(61111/250000)⟩, ⟨areaIndex (1,4,7),true,(257567/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(273843/1000000)⟩, ⟨areaIndex (1,3,7),true,(3989/20000)⟩, ⟨areaIndex (2,4,9),true,(31967/200000)⟩,
   ⟨areaIndex (1,4,7),true,(236289/1000000)⟩, ⟨areaIndex (5,7,8),true,(55687/250000)⟩, ⟨areaIndex (0,8,9),true,(112241/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 73,[37, 14, 44, 395, 79, 382, 366],⟨areaIndex (2,4,8),true,(46047/250000)⟩⟩, .regular ⟨.polynomial 74,[23, 0, 2, 383, 392, 15, 328],⟨areaIndex (4,8,9),true,(60079/500000)⟩⟩,
   .regular ⟨.polynomial 22,[46, 396, 36, 28, 81, 50, 371],⟨areaIndex (5,7,9),true,(301957/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 407, 398],⟨areaIndex (0,1,4),true,(459843/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[34, 75, 31],⟨areaIndex (0,2,3),true,(153791/250000)⟩⟩, .regular ⟨.polynomial 77,[44, 409, 4],⟨areaIndex (0,2,4),true,(367739/500000)⟩⟩,
   .regular ⟨.polynomial 77,[378, 410, 5],⟨areaIndex (0,2,8),false,(604389/1000000)⟩⟩, .regular ⟨.polynomial 24,[37, 76, 392],⟨areaIndex (0,2,8),true,(461999/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[414, 23, 388],⟨areaIndex (0,3,5),true,(369241/1000000)⟩⟩, .regular ⟨.polynomial 65,[413, 20, 7],⟨areaIndex (0,4,9),true,(10941/25000)⟩⟩,
   .regular ⟨.polynomial 25,[39, 12, 37],⟨areaIndex (1,2,3),true,(17239/31250)⟩⟩, .regular ⟨.polynomial 66,[40, 14, 396],⟨areaIndex (1,2,8),true,(459993/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(459993/1000000)⟩, ⟨areaIndex (1,2,3),true,(17239/31250)⟩, ⟨areaIndex (0,4,9),true,(10941/25000)⟩,
   ⟨areaIndex (0,3,5),true,(369241/1000000)⟩, ⟨areaIndex (0,2,8),true,(461999/1000000)⟩, ⟨areaIndex (0,2,8),false,(604389/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(367739/500000)⟩, ⟨areaIndex (0,2,3),true,(153791/250000)⟩, ⟨areaIndex (0,1,4),true,(459843/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(301957/1000000)⟩, ⟨areaIndex (4,8,9),true,(60079/500000)⟩, ⟨areaIndex (2,4,8),true,(46047/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 67,[41, 406, 38],⟨areaIndex (1,2,9),true,(183607/500000)⟩⟩, .regular ⟨.polynomial 89,[17, 29, 393],⟨areaIndex (1,3,5),true,(163127/250000)⟩⟩,
   .regular ⟨.polynomial 68,[409, 30, 28],⟨areaIndex (1,4,5),true,(264029/500000)⟩⟩, .regular ⟨.polynomial 27,[402, 400, 25],⟨areaIndex (2,5,8),true,(102187/250000)⟩⟩,
   .regular ⟨.polynomial 28,[403, 42, 13],⟨areaIndex (2,5,9),true,(255717/500000)⟩⟩, .regular ⟨.polynomial 79,[397, 83, 27],⟨areaIndex (3,5,7),true,(15481/31250)⟩⟩,
   .regular ⟨.polynomial 90,[26],⟨areaIndex (2,4,5),false,(168033/200000)⟩⟩, .regular ⟨.polynomial 30,[38],⟨areaIndex (2,5,9),false,(362863/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (4,5,9),false,(244283/500000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (1,2,5),true,(17239/31250)⟩⟩,
   .regular ⟨.polynomial 33,[65],⟨areaIndex (2,3,4),false,(142977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[398, 418, 427, 29, 41, 1, 4],⟨areaIndex (2,5,8),false,(521611/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(521611/1000000)⟩, ⟨areaIndex (2,3,4),false,(142977/500000)⟩, ⟨areaIndex (1,2,5),true,(17239/31250)⟩,
   ⟨areaIndex (4,5,9),false,(244283/500000)⟩, ⟨areaIndex (2,5,9),false,(362863/500000)⟩, ⟨areaIndex (2,4,5),false,(168033/200000)⟩,
   ⟨areaIndex (3,5,7),true,(15481/31250)⟩, ⟨areaIndex (2,5,9),true,(255717/500000)⟩, ⟨areaIndex (2,5,8),true,(102187/250000)⟩,
   ⟨areaIndex (1,4,5),true,(264029/500000)⟩, ⟨areaIndex (1,3,5),true,(163127/250000)⟩, ⟨areaIndex (1,2,9),true,(183607/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[399, 419, 428, 30, 48, 47, 405],⟨areaIndex (3,8,9),true,(67873/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[18, 410, 94, 55, 43, 1],⟨areaIndex (2,5,7),false,(9253/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[19, 411, 95, 56, 434, 46, 408],⟨areaIndex (3,4,7),true,(2923/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[20, 412, 96, 57, 17, 35, 25],⟨areaIndex (4,7,9),true,(46383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[397, 55, 30, 57, 443, 46, 19],⟨areaIndex (0,5,7),true,(206057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[398, 56, 31, 58, 424, 28, 411],⟨areaIndex (4,7,8),true,(121477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[397, 56, 424, 59, 30, 25, 54],⟨areaIndex (0,3,7),true,(351727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[398, 57, 425, 60, 27, 25, 21],⟨areaIndex (0,4,7),true,(247689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[399, 58, 426, 61, 38, 24, 43],⟨areaIndex (0,7,8),true,(55511/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[398, 47, 49, 428, 22, 53, 77],⟨areaIndex (2,3,8),true,(136261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[399, 48, 50, 429, 21, 42, 17],⟨areaIndex (2,8,9),true,(225153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[400, 49, 51, 430, 37, 8, 17],⟨areaIndex (3,7,8),true,(192599/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(192599/1000000)⟩, ⟨areaIndex (2,8,9),true,(225153/1000000)⟩, ⟨areaIndex (2,3,8),true,(136261/500000)⟩,
   ⟨areaIndex (0,7,8),true,(55511/200000)⟩, ⟨areaIndex (0,4,7),true,(247689/500000)⟩, ⟨areaIndex (0,3,7),true,(351727/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(121477/1000000)⟩, ⟨areaIndex (0,5,7),true,(206057/1000000)⟩, ⟨areaIndex (4,7,9),true,(46383/250000)⟩,
   ⟨areaIndex (3,4,7),true,(2923/20000)⟩, ⟨areaIndex (2,5,7),false,(9253/50000)⟩, ⟨areaIndex (3,8,9),true,(67873/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[363, 416, 20, 2, 54, 27],⟨areaIndex (0,5,8),true,(192443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[364, 417, 21, 3, 15, 23],⟨areaIndex (1,5,8),true,(175311/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[365, 418, 22, 4, 365],⟨areaIndex (2,3,8),false,(101313/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[20, 53, 23, 38, 366, 422],⟨areaIndex (3,5,8),false,(221651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[21, 54, 24, 39, 21],⟨areaIndex (4,5,8),false,(247229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[17, 51, 426, 428, 59, 33],⟨areaIndex (0,2,7),true,(127653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[18, 52, 427, 429, 415, 33, 448],⟨areaIndex (0,3,7),false,(483469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,8, false⟩,[19, 53, 428, 430, 36, 6],⟨areaIndex (0,7,8),false,(354561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[20, 54, 429, 431, 22, 32],⟨areaIndex (1,2,7),true,(180369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[21, 55, 430, 432, 414, 31, 49],⟨areaIndex (1,3,7),false,(17913/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[22, 56, 431, 433, 414, 31, 441],⟨areaIndex (1,4,7),false,(194241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[23, 57, 432, 434, 91, 13],⟨areaIndex (2,3,7),true,(187567/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(187567/1000000)⟩, ⟨areaIndex (1,4,7),false,(194241/500000)⟩, ⟨areaIndex (1,3,7),false,(17913/62500)⟩,
   ⟨areaIndex (1,2,7),true,(180369/1000000)⟩, ⟨areaIndex (0,7,8),false,(354561/1000000)⟩, ⟨areaIndex (0,3,7),false,(483469/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(127653/1000000)⟩, ⟨areaIndex (4,5,8),false,(247229/1000000)⟩, ⟨areaIndex (3,5,8),false,(221651/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(101313/250000)⟩, ⟨areaIndex (1,5,8),true,(175311/500000)⟩, ⟨areaIndex (0,5,8),true,(192443/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[24, 58, 433, 435, 91, 47],⟨areaIndex (2,4,7),true,(160149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[25, 59, 434, 436, 32, 14],⟨areaIndex (2,7,9),true,(2052/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[26, 60, 435, 437, 377, 10],⟨areaIndex (3,5,7),false,(124619/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[27, 61, 436, 438, 442, 73, 26],⟨areaIndex (3,7,9),true,(133553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[28, 62, 437, 439, 33, 11],⟨areaIndex (4,5,7),false,(146163/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[2, 63, 17, 433, 380, 27],⟨areaIndex (2,5,8),false,(518893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 64, 24, 68, 74, 98, 6],⟨areaIndex (2,3,8),true,(289623/1000000)⟩⟩, .regular ⟨.polynomial 35,[440, 19],⟨areaIndex (2,3,5),true,(792449/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[441, 26],⟨areaIndex (2,4,5),true,(721327/1000000)⟩⟩, .regular ⟨.polynomial 38,[15, 26, 9],⟨areaIndex (0,2,3),true,(666947/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[16, 26, 9],⟨areaIndex (0,2,4),true,(39159/50000)⟩⟩, .regular ⟨.polynomial 39,[17, 26, 444],⟨areaIndex (0,2,8),true,(15569/31250)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(15569/31250)⟩, ⟨areaIndex (0,2,4),true,(39159/50000)⟩, ⟨areaIndex (0,2,3),true,(666947/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(721327/1000000)⟩, ⟨areaIndex (2,3,5),true,(792449/1000000)⟩, ⟨areaIndex (2,3,8),true,(289623/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(518893/1000000)⟩, ⟨areaIndex (4,5,7),false,(146163/250000)⟩, ⟨areaIndex (3,7,9),true,(133553/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(124619/200000)⟩, ⟨areaIndex (2,7,9),true,(2052/15625)⟩, ⟨areaIndex (2,4,7),true,(160149/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[466, 23, 440],⟨areaIndex (0,3,5),true,(378443/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 63, 13],⟨areaIndex (1,2,3),true,(584669/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 67, 13],⟨areaIndex (1,2,4),true,(119617/200000)⟩⟩, .regular ⟨.polynomial 43,[18, 66, 448],⟨areaIndex (1,2,8),true,(3861/8000)⟩⟩,
   .regular ⟨.polynomial 91,[19, 458, 14],⟨areaIndex (1,2,9),true,(404697/1000000)⟩⟩, .regular ⟨.polynomial 82,[69, 27, 445],⟨areaIndex (1,3,5),true,(344033/500000)⟩⟩,
   .regular ⟨.polynomial 92,[12, 453, 451],⟨areaIndex (5,7,8),false,(332893/1000000)⟩⟩, .regular ⟨.polynomial 45,[447, 31, 77],⟨areaIndex (3,5,7),true,(508347/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[486, 476, 64, 10, 440],⟨areaIndex (0,1,3),true,(377321/1000000)⟩⟩, .regular ⟨.polynomial 93,[487, 74, 65, 24, 437],⟨areaIndex (0,1,7),true,(34443/250000)⟩⟩,
   .regular ⟨.polynomial 94,[7, 461, 5, 90, 439],⟨areaIndex (2,4,9),true,(21091/125000)⟩⟩, .regular ⟨.polynomial 47,[49, 456, 7, 458, 17],⟨areaIndex (1,2,7),true,(18537/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18537/100000)⟩, ⟨areaIndex (2,4,9),true,(21091/125000)⟩, ⟨areaIndex (0,1,7),true,(34443/250000)⟩,
   ⟨areaIndex (0,1,3),true,(377321/1000000)⟩, ⟨areaIndex (3,5,7),true,(508347/1000000)⟩, ⟨areaIndex (5,7,8),false,(332893/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(344033/500000)⟩, ⟨areaIndex (1,2,9),true,(404697/1000000)⟩, ⟨areaIndex (1,2,8),true,(3861/8000)⟩,
   ⟨areaIndex (1,2,4),true,(119617/200000)⟩, ⟨areaIndex (1,2,3),true,(584669/1000000)⟩, ⟨areaIndex (0,3,5),true,(378443/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 49,[16, 457, 17, 459, 18],⟨areaIndex (2,3,7),true,(193937/1000000)⟩⟩, .regular ⟨.polynomial 5,[16, 458, 72, 460, 19],⟨areaIndex (2,4,7),true,(162293/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[5, 94, 482, 12, 447],⟨areaIndex (1,3,4),true,(250641/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 456, 0, 466, 52],⟨areaIndex (1,3,9),true,(54333/200000)⟩⟩,
   .regular ⟨.polynomial 7,[20, 457, 467, 459, 53],⟨areaIndex (3,5,9),true,(71993/250000)⟩⟩, .regular ⟨.polynomial 52,[20, 458, 6, 460, 56],⟨areaIndex (2,3,4),true,(10589/62500)⟩⟩,
   .regular ⟨.polynomial 53,[493, 22, 17, 56, 444],⟨areaIndex (0,2,5),true,(285269/1000000)⟩⟩, .regular ⟨.polynomial 95,[9, 51, 47, 473, 32],⟨areaIndex (0,7,9),true,(184387/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[48, 467, 51, 6, 27],⟨areaIndex (0,2,7),true,(67999/500000)⟩⟩, .regular ⟨.polynomial 97,[0, 51, 49, 466, 37],⟨areaIndex (2,4,7),true,(17653/100000)⟩⟩,
   .regular ⟨.polynomial 98,[10, 30, 476, 9, 36],⟨areaIndex (2,7,9),true,(149307/1000000)⟩⟩, .regular ⟨.polynomial 99,[470, 47, 468, 15, 16],⟨areaIndex (2,3,7),true,(97911/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(97911/500000)⟩, ⟨areaIndex (2,7,9),true,(149307/1000000)⟩, ⟨areaIndex (2,4,7),true,(17653/100000)⟩,
   ⟨areaIndex (0,2,7),true,(67999/500000)⟩, ⟨areaIndex (0,7,9),true,(184387/1000000)⟩, ⟨areaIndex (0,2,5),true,(285269/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(10589/62500)⟩, ⟨areaIndex (3,5,9),true,(71993/250000)⟩, ⟨areaIndex (1,3,9),true,(54333/200000)⟩,
   ⟨areaIndex (1,3,4),true,(250641/1000000)⟩, ⟨areaIndex (2,4,7),true,(162293/1000000)⟩, ⟨areaIndex (2,3,7),true,(193937/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 55,[24, 464, 490, 68, 45],⟨areaIndex (0,5,8),true,(104067/500000)⟩⟩, .regular ⟨.polynomial 100,[25, 55, 489, 470, 41],⟨areaIndex (2,4,8),true,(39017/200000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 466, 70, 468, 47],⟨areaIndex (4,5,8),true,(138571/1000000)⟩⟩, .regular ⟨.polynomial 85,[9, 7, 468, 6, 478, 55, 44],⟨areaIndex (2,4,9),true,(93033/500000)⟩⟩,
   .regular ⟨.polynomial 13,[469, 28, 0, 494, 479, 492, 65],⟨areaIndex (0,8,9),true,(25279/100000)⟩⟩, .regular ⟨.polynomial 14,[476, 93, 474, 23, 73, 91, 458],⟨areaIndex (5,7,8),true,(252611/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[12, 20, 498, 18, 31, 92, 463],⟨areaIndex (1,4,7),true,(13917/50000)⟩⟩, .regular ⟨.polynomial 87,[13, 485, 472, 19, 482, 0, 45],⟨areaIndex (2,4,9),true,(102721/500000)⟩⟩,
   .regular ⟨.polynomial 56,[88, 76, 487, 13, 496, 70, 73],⟨areaIndex (0,1,8),true,(158179/500000)⟩⟩, .regular ⟨.polynomial 60,[41, 71, 487, 37, 17, 480, 73],⟨areaIndex (1,3,7),true,(237881/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[42, 72, 488, 38, 18, 481, 48],⟨areaIndex (2,5,9),true,(75293/125000)⟩⟩, .regular ⟨.polynomial 73,[33, 8, 39, 490, 73, 477, 461],⟨areaIndex (2,4,8),true,(3251/15625)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(3251/15625)⟩, ⟨areaIndex (2,5,9),true,(75293/125000)⟩, ⟨areaIndex (1,3,7),true,(237881/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(158179/500000)⟩, ⟨areaIndex (2,4,9),true,(102721/500000)⟩, ⟨areaIndex (1,4,7),true,(13917/50000)⟩,
   ⟨areaIndex (5,7,8),true,(252611/1000000)⟩, ⟨areaIndex (0,8,9),true,(25279/100000)⟩, ⟨areaIndex (2,4,9),true,(93033/500000)⟩,
   ⟨areaIndex (4,5,8),true,(138571/1000000)⟩, ⟨areaIndex (2,4,8),true,(39017/200000)⟩, ⟨areaIndex (0,5,8),true,(104067/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 101,[12, 491, 2, 0, 24, 478, 465],⟨areaIndex (4,7,8),true,(122399/1000000)⟩⟩, .regular ⟨.polynomial 74,[20, 1, 2, 479, 488, 10, 424],⟨areaIndex (4,8,9),true,(14203/100000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 502, 493],⟨areaIndex (0,1,4),true,(251179/500000)⟩⟩, .regular ⟨.polynomial 102,[18, 67, 17],⟨areaIndex (0,2,4),true,(403953/500000)⟩⟩,
   .regular ⟨.polynomial 77,[472, 40, 4],⟨areaIndex (0,4,8),false,(35061/200000)⟩⟩, .regular ⟨.polynomial 77,[473, 505, 5],⟨areaIndex (0,2,8),false,(580513/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[1, 17, 15],⟨areaIndex (0,4,5),true,(857/5000)⟩⟩, .regular ⟨.polynomial 65,[507, 14, 5],⟨areaIndex (0,4,9),true,(24391/50000)⟩⟩,
   .regular ⟨.polynomial 29,[17, 7, 14],⟨areaIndex (4,5,7),true,(513581/1000000)⟩⟩, .regular ⟨.polynomial 90,[13],⟨areaIndex (2,4,5),false,(397279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[4, 491, 73, 25, 6, 10],⟨areaIndex (2,4,7),true,(44543/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[474, 24, 501, 35, 8, 7, 3],⟨areaIndex (0,4,7),true,(54871/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(54871/100000)⟩, ⟨areaIndex (2,4,7),true,(44543/250000)⟩, ⟨areaIndex (2,4,5),false,(397279/500000)⟩,
   ⟨areaIndex (4,5,7),true,(513581/1000000)⟩, ⟨areaIndex (0,4,9),true,(24391/50000)⟩, ⟨areaIndex (0,4,5),true,(857/5000)⟩,
   ⟨areaIndex (0,2,8),false,(580513/1000000)⟩, ⟨areaIndex (0,4,8),false,(35061/200000)⟩, ⟨areaIndex (0,2,4),true,(403953/500000)⟩,
   ⟨areaIndex (0,1,4),true,(251179/500000)⟩, ⟨areaIndex (4,8,9),true,(14203/100000)⟩, ⟨areaIndex (4,7,8),true,(122399/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[2, 3, 495, 1, 480, 5],⟨areaIndex (0,4,7),false,(8473/15625)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(8473/15625)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (0,4,7)) (low := (54871/100000))
    (high := (8473/15625)) hb40
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmppppStage0
