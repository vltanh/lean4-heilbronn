module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((75103/500000),(337319/500000)), ((54719/500000),(201211/500000)), ((145539/250000),(881577/1000000)), ((19019/31250),(907/1000)), ((145539/250000),(881577/1000000)), ((304261/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((42853/125000),(374261/500000)), ((66633/500000),(538569/1000000)), ((122327/500000),(146623/200000)), ((417863/1000000),(3537/4000)), ((739911/1000000),(1)), ((30111/250000),(549007/1000000))]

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
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(184362929773/250000000000)⟩, ⟨areaIndex (2,5,8),false,(344596034543/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(236464873/250000000)⟩, ⟨areaIndex (1,5,9),false,(475322114033/500000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(494911133/500000000)⟩, ⟨areaIndex (1,3,4),false,(9419719429/15625000000)⟩, ⟨areaIndex (1,2,4),false,(772139/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,5),false,(424897/500000)⟩, ⟨areaIndex (0,3,4),false,(72866565661/125000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(439741497437/500000000000)⟩, ⟨areaIndex (0,1,9),false,(330444597311/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(72567817089/100000000000)⟩, ⟨areaIndex (0,1,3),false,(192036395191/250000000000)⟩, ⟨areaIndex (0,1,2),false,(260457155341/500000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(152132852917/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(27343023287/250000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(52133434339/125000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (184362929773/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (344596034543/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236464873/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (475322114033/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494911133/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (9419719429/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (772139/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (424897/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (72866565661/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (439741497437/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (330444597311/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72567817089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (192036395191/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (260457155341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (152132852917/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (27343023287/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (52133434339/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 1 2 4 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 2 1 3 4 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 7 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 8 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 0 1 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (4,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 0 1 4 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 1 3 4 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 4 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 5 2 4 7 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,5,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (1,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 7 2 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,2,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (0,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,1,9) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 35, 19],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 48, 58, 54, 16],⟨areaIndex (0,2,5),true,(50429/500000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 38, 57, 40, 6],⟨areaIndex (0,1,3),true,(205889/1000000)⟩⟩, .regular ⟨.polynomial 3,[33, 29, 32, 31, 4],⟨areaIndex (2,4,7),true,(53099/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 26, 54, 40, 11],⟨areaIndex (0,3,9),true,(2011/12500)⟩⟩, .regular ⟨.polynomial 5,[58, 40, 51, 48, 20],⟨areaIndex (2,4,8),true,(24939/200000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 27, 44, 33, 9],⟨areaIndex (1,5,8),true,(47563/250000)⟩⟩, .regular ⟨.polynomial 7,[37, 28, 34, 31, 10],⟨areaIndex (4,5,8),true,(23917/250000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 67, 35, 66, 2, 65, 10],⟨areaIndex (0,1,8),true,(13943/125000)⟩⟩, .regular ⟨.polynomial 9,[48, 60, 32, 68, 44, 63, 21],⟨areaIndex (1,3,8),true,(105389/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 0, 36, 48, 37, 47, 19],⟨areaIndex (5,7,8),true,(133057/1000000)⟩⟩, .regular ⟨.polynomial 11,[44, 67, 61, 52, 64, 48, 24],⟨areaIndex (1,4,7),true,(115411/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(115411/1000000)⟩, ⟨areaIndex (5,7,8),true,(133057/1000000)⟩, ⟨areaIndex (1,3,8),true,(105389/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(13943/125000)⟩, ⟨areaIndex (4,5,8),true,(23917/250000)⟩, ⟨areaIndex (1,5,8),true,(47563/250000)⟩,
   ⟨areaIndex (2,4,8),true,(24939/200000)⟩, ⟨areaIndex (0,3,9),true,(2011/12500)⟩, ⟨areaIndex (2,4,7),true,(53099/500000)⟩,
   ⟨areaIndex (0,1,3),true,(205889/1000000)⟩, ⟨areaIndex (0,2,5),true,(50429/500000)⟩, ⟨areaIndex (1,5,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 47, 45, 3, 62, 52, 24],⟨areaIndex (1,3,8),true,(73639/500000)⟩⟩, .regular ⟨.polynomial 13,[51, 39, 34, 54, 0, 41, 12],⟨areaIndex (2,3,7),true,(113487/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 3, 38, 40, 46, 32, 16],⟨areaIndex (3,7,8),true,(3153/31250)⟩⟩, .regular ⟨.polynomial 15,[53, 59, 64, 49, 72, 35, 31],⟨areaIndex (5,7,9),true,(118713/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 62, 51],⟨areaIndex (0,1,4),true,(37193/125000)⟩⟩, .regular ⟨.polynomial 17,[58, 54, 3],⟨areaIndex (1,2,3),true,(299487/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 6, 14],⟨areaIndex (1,2,4),true,(314609/1000000)⟩⟩, .regular ⟨.polynomial 19,[47, 45, 8],⟨areaIndex (2,5,8),true,(319057/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 5, 9],⟨areaIndex (3,5,7),true,(326953/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 39, 10],⟨areaIndex (4,5,7),true,(12869/40000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(299487/1000000)⟩⟩, .regular ⟨.polynomial 23,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(299487/1000000)⟩, ⟨areaIndex (4,5,7),true,(12869/40000)⟩,
   ⟨areaIndex (3,5,7),true,(326953/1000000)⟩, ⟨areaIndex (2,5,8),true,(319057/1000000)⟩, ⟨areaIndex (1,2,4),true,(314609/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(299487/1000000)⟩, ⟨areaIndex (0,1,4),true,(37193/125000)⟩, ⟨areaIndex (5,7,9),true,(118713/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3153/31250)⟩, ⟨areaIndex (2,3,7),true,(113487/1000000)⟩, ⟨areaIndex (1,3,8),true,(73639/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[54],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[40, 60, 71, 16, 84, 37],⟨areaIndex (0,2,8),false,(6437/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[41, 61, 72, 17, 43, 34],⟨areaIndex (1,2,8),false,(640989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[42, 62, 73, 18, 80, 8],⟨areaIndex (2,4,8),true,(129259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[43, 63, 74, 19, 26, 5, 30],⟨areaIndex (2,5,8),false,(75539/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[44, 64, 75, 20, 24, 65, 51],⟨areaIndex (3,8,9),true,(3923/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[44, 64, 74, 86, 80, 69, 52],⟨areaIndex (3,4,7),true,(64511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[5, 57, 76, 83, 84, 3],⟨areaIndex (2,4,7),true,(59471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[43, 55, 78, 80, 88, 69, 20],⟨areaIndex (1,7,8),true,(3863/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[42, 19, 70, 74, 24, 84, 81],⟨areaIndex (0,7,8),true,(120957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[43, 20, 71, 75, 69, 6, 57],⟨areaIndex (4,7,8),true,(48929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[8, 61, 2, 76, 71, 66, 5],⟨areaIndex (3,7,9),true,(124707/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(124707/1000000)⟩, ⟨areaIndex (4,7,8),true,(48929/500000)⟩, ⟨areaIndex (0,7,8),true,(120957/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(3863/40000)⟩, ⟨areaIndex (2,4,7),true,(59471/500000)⟩, ⟨areaIndex (3,4,7),true,(64511/500000)⟩,
   ⟨areaIndex (3,8,9),true,(3923/31250)⟩, ⟨areaIndex (2,5,8),false,(75539/125000)⟩, ⟨areaIndex (2,4,8),true,(129259/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(640989/1000000)⟩, ⟨areaIndex (0,2,8),false,(6437/10000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[41, 28, 29, 71, 18, 69, 68],⟨areaIndex (2,3,8),true,(198791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[42, 29, 30, 72, 74, 6, 16],⟨areaIndex (3,7,8),true,(62727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[14, 59, 18, 1, 36, 87],⟨areaIndex (0,5,8),true,(21697/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[15, 60, 19, 2, 16, 77],⟨areaIndex (1,5,8),true,(61193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[16, 61, 20, 3, 70, 64],⟨areaIndex (4,5,8),true,(51937/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[43, 19, 69, 9, 43],⟨areaIndex (4,5,7),false,(133927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[44, 1, 22, 14, 101, 25, 99],⟨areaIndex (0,1,8),true,(167027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 32, 69, 71, 75, 6],⟨areaIndex (2,3,7),true,(27479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[44, 28, 69, 72, 103, 101, 99],⟨areaIndex (0,1,7),true,(14557/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 34, 10, 4, 78, 77, 1],⟨areaIndex (2,3,8),true,(102739/500000)⟩⟩,
   .regular ⟨.polynomial 25,[72, 11],⟨areaIndex (0,2,4),true,(174427/250000)⟩⟩, .regular ⟨.polynomial 26,[73, 9],⟨areaIndex (2,3,5),true,(90663/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(90663/125000)⟩, ⟨areaIndex (0,2,4),true,(174427/250000)⟩, ⟨areaIndex (2,3,8),true,(102739/500000)⟩,
   ⟨areaIndex (0,1,7),true,(14557/125000)⟩, ⟨areaIndex (2,3,7),true,(27479/200000)⟩, ⟨areaIndex (0,1,8),true,(167027/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(133927/200000)⟩, ⟨areaIndex (4,5,8),true,(51937/500000)⟩, ⟨areaIndex (1,5,8),true,(61193/250000)⟩,
   ⟨areaIndex (0,5,8),true,(21697/200000)⟩, ⟨areaIndex (3,7,8),true,(62727/500000)⟩, ⟨areaIndex (2,3,8),true,(198791/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[74, 13],⟨areaIndex (2,4,5),true,(174427/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 95, 84],⟨areaIndex (0,1,4),true,(353027/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[102, 16, 76],⟨areaIndex (0,2,8),true,(306957/1000000)⟩⟩, .regular ⟨.polynomial 30,[99, 12, 72],⟨areaIndex (0,3,5),true,(58897/200000)⟩⟩,
   .regular ⟨.polynomial 31,[93, 19, 78],⟨areaIndex (1,2,8),true,(11303/40000)⟩⟩, .regular ⟨.polynomial 32,[90, 87, 17],⟨areaIndex (1,3,9),true,(310707/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 10, 82],⟨areaIndex (3,5,7),false,(135321/200000)⟩⟩, .regular ⟨.polynomial 34,[76, 17, 44],⟨areaIndex (3,5,7),true,(351511/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 82, 10, 84, 27],⟨areaIndex (2,3,7),true,(143241/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 83, 29, 85, 28],⟨areaIndex (2,4,7),true,(25453/200000)⟩⟩,
   .regular ⟨.polynomial 36,[112, 80, 108, 89, 33],⟨areaIndex (0,3,9),true,(211549/1000000)⟩⟩, .regular ⟨.polynomial 37,[116, 11, 7, 36, 65],⟨areaIndex (0,2,5),true,(2457/15625)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(2457/15625)⟩, ⟨areaIndex (0,3,9),true,(211549/1000000)⟩, ⟨areaIndex (2,4,7),true,(25453/200000)⟩,
   ⟨areaIndex (2,3,7),true,(143241/1000000)⟩, ⟨areaIndex (3,5,7),true,(351511/1000000)⟩, ⟨areaIndex (3,5,7),false,(135321/200000)⟩,
   ⟨areaIndex (1,3,9),true,(310707/1000000)⟩, ⟨areaIndex (1,2,8),true,(11303/40000)⟩, ⟨areaIndex (0,3,5),true,(58897/200000)⟩,
   ⟨areaIndex (0,2,8),true,(306957/1000000)⟩, ⟨areaIndex (0,1,4),true,(353027/1000000)⟩, ⟨areaIndex (2,4,5),true,(174427/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[0, 81, 8, 40, 36],⟨areaIndex (0,5,8),true,(23943/200000)⟩⟩, .regular ⟨.polynomial 39,[38, 5, 99, 89, 37],⟨areaIndex (1,5,7),true,(178463/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 83, 42, 86, 38],⟨areaIndex (4,5,8),true,(52127/500000)⟩⟩, .regular ⟨.polynomial 10,[91, 50, 89, 101, 43, 100, 72],⟨areaIndex (5,7,8),true,(72019/500000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 44, 99, 4, 110, 41, 66],⟨areaIndex (0,1,8),true,(43987/250000)⟩⟩, .regular ⟨.polynomial 41,[104, 93, 34, 42, 102, 16, 41],⟨areaIndex (1,4,7),true,(65427/500000)⟩⟩,
   .regular ⟨.polynomial 42,[105, 46, 89, 43, 101, 18, 68],⟨areaIndex (1,3,8),true,(83547/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 88, 32, 19, 93, 91, 12],⟨areaIndex (2,4,8),true,(135177/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 114, 103],⟨areaIndex (0,1,4),true,(90487/250000)⟩⟩, .regular ⟨.polynomial 44,[117, 8, 90],⟨areaIndex (0,3,5),true,(61143/200000)⟩⟩,
   .regular ⟨.polynomial 17,[111, 107, 13],⟨areaIndex (1,2,3),true,(329241/1000000)⟩⟩, .regular ⟨.polynomial 45,[73, 13, 99],⟨areaIndex (4,5,7),false,(10333/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(10333/15625)⟩, ⟨areaIndex (1,2,3),true,(329241/1000000)⟩, ⟨areaIndex (0,3,5),true,(61143/200000)⟩,
   ⟨areaIndex (0,1,4),true,(90487/250000)⟩, ⟨areaIndex (2,4,8),true,(135177/1000000)⟩, ⟨areaIndex (1,3,8),true,(83547/500000)⟩,
   ⟨areaIndex (1,4,7),true,(65427/500000)⟩, ⟨areaIndex (0,1,8),true,(43987/250000)⟩, ⟨areaIndex (5,7,8),true,(72019/500000)⟩,
   ⟨areaIndex (4,5,8),true,(52127/500000)⟩, ⟨areaIndex (1,5,7),true,(178463/1000000)⟩, ⟨areaIndex (0,5,8),true,(23943/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[100, 98, 8],⟨areaIndex (2,5,8),true,(165019/500000)⟩⟩, .regular ⟨.polynomial 20,[94, 35, 9],⟨areaIndex (3,5,7),true,(90623/250000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 39, 10],⟨areaIndex (4,5,7),true,(6923/20000)⟩⟩, .regular ⟨.polynomial 46,[26],⟨areaIndex (2,4,9),false,(75573/250000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(329241/1000000)⟩⟩, .regular ⟨.polynomial 24,[28],⟨areaIndex (2,3,4),false,(75573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[93, 113, 124, 13, 18, 1, 80],⟨areaIndex (2,5,8),false,(74159/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[94, 114, 125, 14, 20, 25, 101],⟨areaIndex (3,8,9),true,(136093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[90, 101, 19, 128, 35, 117, 18],⟨areaIndex (1,7,8),true,(104919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[90, 24, 118, 122, 12, 34, 131],⟨areaIndex (0,4,7),true,(352229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[91, 25, 119, 123, 17, 31, 130],⟨areaIndex (0,7,8),true,(138791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[92, 26, 120, 124, 118, 15, 106],⟨areaIndex (4,7,8),true,(98651/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(98651/1000000)⟩, ⟨areaIndex (0,7,8),true,(138791/1000000)⟩, ⟨areaIndex (0,4,7),true,(352229/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(104919/1000000)⟩, ⟨areaIndex (3,8,9),true,(136093/1000000)⟩, ⟨areaIndex (2,5,8),false,(74159/125000)⟩,
   ⟨areaIndex (2,3,4),false,(75573/250000)⟩, ⟨areaIndex (1,2,5),true,(329241/1000000)⟩, ⟨areaIndex (2,4,9),false,(75573/250000)⟩,
   ⟨areaIndex (4,5,7),true,(6923/20000)⟩, ⟨areaIndex (3,5,7),true,(90623/250000)⟩, ⟨areaIndex (2,5,8),true,(165019/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[57, 110, 3, 125, 30, 115, 4],⟨areaIndex (3,7,9),true,(130839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[90, 22, 45, 120, 14, 118, 37],⟨areaIndex (2,3,8),true,(1659/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[91, 23, 46, 121, 123, 55, 12],⟨areaIndex (3,7,8),true,(131431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[63, 108, 14, 1, 27, 17],⟨areaIndex (0,5,8),true,(63683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[64, 109, 15, 2, 11, 126],⟨areaIndex (1,5,8),true,(25519/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[65, 110, 16, 3, 40, 113],⟨areaIndex (4,5,8),true,(5269/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[92, 15, 118, 32, 149, 21, 147],⟨areaIndex (0,1,7),true,(30343/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[93, 1, 18, 23, 150, 22, 148],⟨areaIndex (0,1,8),true,(96843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 28, 118, 120, 15, 39],⟨areaIndex (1,2,7),true,(47953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 29, 119, 121, 45, 7],⟨areaIndex (2,3,7),true,(36551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 30, 120, 122, 45, 26],⟨areaIndex (2,4,7),true,(130561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[23, 31, 11, 5, 128, 47, 1],⟨areaIndex (2,3,8),true,(213381/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(213381/1000000)⟩, ⟨areaIndex (2,4,7),true,(130561/1000000)⟩, ⟨areaIndex (2,3,7),true,(36551/250000)⟩,
   ⟨areaIndex (1,2,7),true,(47953/500000)⟩, ⟨areaIndex (0,1,8),true,(96843/500000)⟩, ⟨areaIndex (0,1,7),true,(30343/250000)⟩,
   ⟨areaIndex (4,5,8),true,(5269/50000)⟩, ⟨areaIndex (1,5,8),true,(25519/100000)⟩, ⟨areaIndex (0,5,8),true,(63683/500000)⟩,
   ⟨areaIndex (3,7,8),true,(131431/1000000)⟩, ⟨areaIndex (2,3,8),true,(1659/8000)⟩, ⟨areaIndex (3,7,9),true,(130839/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[122, 12],⟨areaIndex (0,2,4),true,(698501/1000000)⟩⟩, .regular ⟨.polynomial 26,[123, 10],⟨areaIndex (2,3,5),true,(731281/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[124, 14],⟨areaIndex (2,4,5),true,(698501/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 145, 134],⟨areaIndex (0,1,4),true,(189843/500000)⟩⟩,
   .regular ⟨.polynomial 30,[148, 12, 121],⟨areaIndex (0,3,5),true,(156683/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 35, 6],⟨areaIndex (1,2,4),true,(357321/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 21, 128],⟨areaIndex (1,2,8),true,(11753/40000)⟩⟩, .regular ⟨.polynomial 32,[140, 137, 18],⟨areaIndex (1,3,9),true,(316839/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[80, 10, 132],⟨areaIndex (3,5,7),false,(166949/250000)⟩⟩, .regular ⟨.polynomial 34,[126, 18, 41],⟨areaIndex (3,5,7),true,(368469/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 134, 46, 11, 108],⟨areaIndex (0,2,7),true,(3879/40000)⟩⟩, .regular ⟨.polynomial 49,[30, 133, 4, 135, 28],⟨areaIndex (1,2,7),true,(9767/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(9767/100000)⟩, ⟨areaIndex (0,2,7),true,(3879/40000)⟩, ⟨areaIndex (3,5,7),true,(368469/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(166949/250000)⟩, ⟨areaIndex (1,3,9),true,(316839/1000000)⟩, ⟨areaIndex (1,2,8),true,(11753/40000)⟩,
   ⟨areaIndex (1,2,4),true,(357321/1000000)⟩, ⟨areaIndex (0,3,5),true,(156683/500000)⟩, ⟨areaIndex (0,1,4),true,(189843/500000)⟩,
   ⟨areaIndex (2,4,5),true,(698501/1000000)⟩, ⟨areaIndex (2,3,5),true,(731281/1000000)⟩, ⟨areaIndex (0,2,4),true,(698501/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[10, 134, 12, 136, 29],⟨areaIndex (2,3,7),true,(148083/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 135, 41, 137, 30],⟨areaIndex (2,4,7),true,(26137/200000)⟩⟩,
   .regular ⟨.polynomial 36,[164, 132, 160, 141, 32],⟨areaIndex (0,3,9),true,(3346/15625)⟩⟩, .regular ⟨.polynomial 50,[11, 144, 161, 9, 123],⟨areaIndex (1,3,4),true,(164087/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[169, 14, 11, 35, 118],⟨areaIndex (0,2,5),true,(86471/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 134, 12, 40, 89],⟨areaIndex (0,5,8),true,(131759/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[37, 8, 152, 142, 90],⟨areaIndex (1,5,7),true,(3923/20000)⟩⟩, .regular ⟨.polynomial 7,[16, 136, 42, 139, 91],⟨areaIndex (4,5,8),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 51,[149, 160, 138, 9, 147, 34, 40],⟨areaIndex (0,3,7),true,(17463/100000)⟩⟩, .regular ⟨.polynomial 10,[145, 50, 143, 155, 44, 154, 126],⟨areaIndex (5,7,8),true,(29633/200000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 45, 153, 5, 164, 41, 120],⟨areaIndex (0,1,8),true,(2439/12500)⟩⟩, .regular ⟨.polynomial 41,[7, 147, 88, 42, 156, 20, 95],⟨areaIndex (1,4,7),true,(135281/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(135281/1000000)⟩, ⟨areaIndex (0,1,8),true,(2439/12500)⟩, ⟨areaIndex (5,7,8),true,(29633/200000)⟩,
   ⟨areaIndex (0,3,7),true,(17463/100000)⟩, ⟨areaIndex (4,5,8),true,(52731/500000)⟩, ⟨areaIndex (1,5,7),true,(3923/20000)⟩,
   ⟨areaIndex (0,5,8),true,(131759/1000000)⟩, ⟨areaIndex (0,2,5),true,(86471/500000)⟩, ⟨areaIndex (1,3,4),true,(164087/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(3346/15625)⟩, ⟨areaIndex (2,4,7),true,(26137/200000)⟩, ⟨areaIndex (2,3,7),true,(148083/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 42,[8, 47, 143, 43, 155, 22, 122],⟨areaIndex (1,3,8),true,(173307/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 142, 37, 23, 147, 145, 16],⟨areaIndex (2,4,8),true,(6959/50000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 168, 157],⟨areaIndex (0,1,4),true,(1191/3125)⟩⟩, .regular ⟨.polynomial 52,[16, 40, 149],⟨areaIndex (0,2,8),true,(164383/500000)⟩⟩,
   .regular ⟨.polynomial 44,[172, 10, 145],⟨areaIndex (0,3,5),true,(317759/1000000)⟩⟩, .regular ⟨.polynomial 17,[17, 162, 16],⟨areaIndex (1,2,3),true,(338753/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 45, 152],⟨areaIndex (1,2,8),true,(295589/1000000)⟩⟩, .regular ⟨.polynomial 45,[129, 17, 155],⟨areaIndex (4,5,7),false,(164473/250000)⟩⟩,
   .regular ⟨.polynomial 19,[156, 154, 10],⟨areaIndex (2,5,8),true,(66833/200000)⟩⟩, .regular ⟨.polynomial 20,[150, 42, 11],⟨areaIndex (3,5,7),true,(93149/250000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 46, 12],⟨areaIndex (4,5,7),true,(176139/500000)⟩⟩, .regular ⟨.polynomial 46,[32],⟨areaIndex (2,4,9),false,(301499/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(301499/1000000)⟩, ⟨areaIndex (4,5,7),true,(176139/500000)⟩, ⟨areaIndex (3,5,7),true,(93149/250000)⟩,
   ⟨areaIndex (2,5,8),true,(66833/200000)⟩, ⟨areaIndex (4,5,7),false,(164473/250000)⟩, ⟨areaIndex (1,2,8),true,(295589/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(338753/1000000)⟩, ⟨areaIndex (0,3,5),true,(317759/1000000)⟩, ⟨areaIndex (0,2,8),true,(164383/500000)⟩,
   ⟨areaIndex (0,1,4),true,(1191/3125)⟩, ⟨areaIndex (2,4,8),true,(6959/50000)⟩, ⟨areaIndex (1,3,8),true,(173307/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(338753/1000000)⟩⟩, .regular ⟨.polynomial 24,[34],⟨areaIndex (2,3,4),false,(301499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[149, 169, 180, 15, 21, 1, 136],⟨areaIndex (2,5,8),false,(295021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[150, 170, 181, 16, 24, 31, 157],⟨areaIndex (3,8,9),true,(137211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[150, 170, 180, 45, 186, 24, 158],⟨areaIndex (3,4,7),true,(129177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[147, 158, 23, 185, 46, 174, 22],⟨areaIndex (1,7,8),true,(107393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[147, 29, 175, 30, 15, 41, 188],⟨areaIndex (0,4,7),true,(71401/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[148, 30, 176, 31, 20, 15, 187],⟨areaIndex (0,7,8),true,(146383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[149, 31, 177, 32, 175, 18, 163],⟨areaIndex (4,7,8),true,(24797/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[114, 167, 3, 33, 37, 172, 5],⟨areaIndex (3,7,9),true,(132213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[147, 26, 53, 177, 179, 5, 12],⟨areaIndex (3,7,8),true,(132967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[119, 164, 14, 47, 30, 18],⟨areaIndex (0,5,8),true,(33701/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(33701/250000)⟩, ⟨areaIndex (3,7,8),true,(132967/1000000)⟩, ⟨areaIndex (3,7,9),true,(132213/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(24797/250000)⟩, ⟨areaIndex (0,7,8),true,(146383/1000000)⟩, ⟨areaIndex (0,4,7),true,(71401/200000)⟩,
   ⟨areaIndex (1,7,8),true,(107393/1000000)⟩, ⟨areaIndex (3,4,7),true,(129177/1000000)⟩, ⟨areaIndex (3,8,9),true,(137211/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(295021/500000)⟩, ⟨areaIndex (2,3,4),false,(301499/1000000)⟩, ⟨areaIndex (1,2,5),true,(338753/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[120, 165, 15, 48, 11, 182],⟨areaIndex (1,5,8),true,(129467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[121, 166, 16, 49, 46, 169],⟨areaIndex (4,5,8),true,(21177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[148, 15, 174, 36, 205, 23, 203],⟨areaIndex (0,1,7),true,(61697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[149, 16, 175, 37, 50, 34],⟨areaIndex (0,2,7),true,(99323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[150, 2, 19, 26, 207, 25, 205],⟨areaIndex (0,1,8),true,(50553/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 31, 175, 177, 16, 22],⟨areaIndex (1,2,7),true,(49991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 32, 176, 178, 52, 54],⟨areaIndex (2,3,7),true,(148893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 33, 177, 179, 52, 29],⟨areaIndex (2,4,7),true,(132031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 34, 11, 6, 185, 54, 1],⟨areaIndex (2,3,8),true,(8629/40000)⟩⟩, .regular ⟨.polynomial 25,[179, 12],⟨areaIndex (0,2,4),true,(349519/500000)⟩⟩,
   .regular ⟨.polynomial 26,[180, 11],⟨areaIndex (2,3,5),true,(732817/1000000)⟩⟩, .regular ⟨.polynomial 27,[181, 14],⟨areaIndex (2,4,5),true,(349519/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(349519/500000)⟩, ⟨areaIndex (2,3,5),true,(732817/1000000)⟩, ⟨areaIndex (0,2,4),true,(349519/500000)⟩,
   ⟨areaIndex (2,3,8),true,(8629/40000)⟩, ⟨areaIndex (2,4,7),true,(132031/1000000)⟩, ⟨areaIndex (2,3,7),true,(148893/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(49991/500000)⟩, ⟨areaIndex (0,1,8),true,(50553/250000)⟩, ⟨areaIndex (0,2,7),true,(99323/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61697/500000)⟩, ⟨areaIndex (4,5,8),true,(21177/200000)⟩, ⟨areaIndex (1,5,8),true,(129467/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[7, 202, 191],⟨areaIndex (0,1,4),true,(97053/250000)⟩⟩, .regular ⟨.polynomial 54,[9, 40, 6],⟨areaIndex (0,2,3),true,(211423/500000)⟩⟩,
   .regular ⟨.polynomial 30,[206, 14, 179],⟨areaIndex (0,3,5),true,(80201/250000)⟩⟩, .regular ⟨.polynomial 47,[9, 39, 7],⟨areaIndex (1,2,4),true,(183647/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 22, 186],⟨areaIndex (1,2,8),true,(2403/8000)⟩⟩, .regular ⟨.polynomial 32,[198, 195, 19],⟨areaIndex (1,3,9),true,(318213/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[138, 11, 190],⟨areaIndex (3,5,7),false,(665107/1000000)⟩⟩, .regular ⟨.polynomial 34,[184, 20, 45],⟨areaIndex (3,5,7),true,(93533/250000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 192, 51, 12, 166],⟨areaIndex (0,2,7),true,(24911/250000)⟩⟩, .regular ⟨.polynomial 49,[32, 191, 4, 193, 30],⟨areaIndex (1,2,7),true,(1574/15625)⟩⟩,
   .regular ⟨.polynomial 35,[11, 192, 13, 194, 31],⟨areaIndex (2,3,7),true,(29901/200000)⟩⟩, .regular ⟨.polynomial 3,[11, 193, 45, 195, 32],⟨areaIndex (2,4,7),true,(33029/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(33029/250000)⟩, ⟨areaIndex (2,3,7),true,(29901/200000)⟩, ⟨areaIndex (1,2,7),true,(1574/15625)⟩,
   ⟨areaIndex (0,2,7),true,(24911/250000)⟩, ⟨areaIndex (3,5,7),true,(93533/250000)⟩, ⟨areaIndex (3,5,7),false,(665107/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(318213/1000000)⟩, ⟨areaIndex (1,2,8),true,(2403/8000)⟩, ⟨areaIndex (1,2,4),true,(183647/500000)⟩,
   ⟨areaIndex (0,3,5),true,(80201/250000)⟩, ⟨areaIndex (0,2,3),true,(211423/500000)⟩, ⟨areaIndex (0,1,4),true,(97053/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[10, 190, 218, 199, 34],⟨areaIndex (0,3,9),true,(21649/100000)⟩⟩, .regular ⟨.polynomial 50,[12, 202, 219, 9, 181],⟨areaIndex (1,3,4),true,(168389/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[227, 15, 11, 37, 176],⟨areaIndex (0,2,5),true,(178643/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 192, 12, 42, 147],⟨areaIndex (0,5,8),true,(13651/100000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 8, 210, 200, 148],⟨areaIndex (1,5,7),true,(202129/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 194, 44, 197, 149],⟨areaIndex (4,5,8),true,(5297/50000)⟩⟩,
   .regular ⟨.polynomial 51,[207, 218, 196, 9, 205, 35, 42],⟨areaIndex (0,3,7),true,(35477/200000)⟩⟩, .regular ⟨.polynomial 10,[203, 54, 201, 213, 46, 212, 184],⟨areaIndex (5,7,8),true,(2991/20000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 204, 39, 43, 213, 20, 152],⟨areaIndex (1,4,7),true,(34297/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 48, 200, 44, 212, 22, 179],⟨areaIndex (1,3,8),true,(176871/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 199, 37, 23, 204, 202, 15],⟨areaIndex (2,4,8),true,(70381/500000)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 205],⟨areaIndex (0,2,8),true,(339027/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(339027/1000000)⟩, ⟨areaIndex (2,4,8),true,(70381/500000)⟩, ⟨areaIndex (1,3,8),true,(176871/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(34297/250000)⟩, ⟨areaIndex (5,7,8),true,(2991/20000)⟩, ⟨areaIndex (0,3,7),true,(35477/200000)⟩,
   ⟨areaIndex (4,5,8),true,(5297/50000)⟩, ⟨areaIndex (1,5,7),true,(202129/1000000)⟩, ⟨areaIndex (0,5,8),true,(13651/100000)⟩,
   ⟨areaIndex (0,2,5),true,(178643/1000000)⟩, ⟨areaIndex (1,3,4),true,(168389/1000000)⟩, ⟨areaIndex (0,3,9),true,(21649/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 44,[228, 8, 201],⟨areaIndex (0,3,5),true,(32251/100000)⟩⟩, .regular ⟨.polynomial 17,[15, 218, 14],⟨areaIndex (1,2,3),true,(343241/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 208],⟨areaIndex (1,2,8),true,(301129/1000000)⟩⟩, .regular ⟨.polynomial 45,[185, 15, 211],⟨areaIndex (4,5,7),false,(656461/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[212, 210, 8],⟨areaIndex (2,5,8),true,(6711/20000)⟩⟩, .regular ⟨.polynomial 20,[206, 42, 9],⟨areaIndex (3,5,7),true,(375517/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 45, 10],⟨areaIndex (4,5,7),true,(177339/500000)⟩⟩, .regular ⟨.polynomial 46,[31],⟨areaIndex (2,4,9),false,(150481/500000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(343241/1000000)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(150481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[205, 225, 236, 41, 19, 1, 192],⟨areaIndex (2,5,8),false,(9199/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[206, 226, 237, 42, 22, 29, 213],⟨areaIndex (3,8,9),true,(17211/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(17211/125000)⟩, ⟨areaIndex (2,5,8),false,(9199/15625)⟩, ⟨areaIndex (2,3,4),false,(150481/500000)⟩,
   ⟨areaIndex (1,2,5),true,(343241/1000000)⟩, ⟨areaIndex (2,4,9),false,(150481/500000)⟩, ⟨areaIndex (4,5,7),true,(177339/500000)⟩,
   ⟨areaIndex (3,5,7),true,(375517/1000000)⟩, ⟨areaIndex (2,5,8),true,(6711/20000)⟩, ⟨areaIndex (4,5,7),false,(656461/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(301129/1000000)⟩, ⟨areaIndex (1,2,3),true,(343241/1000000)⟩, ⟨areaIndex (0,3,5),true,(32251/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[206, 226, 236, 45, 242, 22, 214],⟨areaIndex (3,4,7),true,(64891/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[203, 214, 21, 241, 46, 230, 20],⟨areaIndex (1,7,8),true,(108269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[203, 27, 231, 28, 37, 40, 244],⟨areaIndex (0,4,7),true,(179407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[204, 28, 232, 29, 46, 15, 243],⟨areaIndex (0,7,8),true,(18687/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[205, 29, 233, 30, 231, 17, 219],⟨areaIndex (4,7,8),true,(497/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[170, 223, 3, 31, 35, 228, 5],⟨areaIndex (3,7,9),true,(66349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[203, 24, 53, 233, 235, 5, 12],⟨areaIndex (3,7,8),true,(66803/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[175, 220, 14, 46, 28, 18],⟨areaIndex (0,5,8),true,(137631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[176, 221, 15, 47, 11, 238],⟨areaIndex (1,5,8),true,(65081/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[177, 222, 16, 48, 45, 225],⟨areaIndex (4,5,8),true,(53041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[204, 15, 230, 34, 261, 45, 259],⟨areaIndex (0,1,7),true,(62071/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[205, 16, 231, 35, 49, 32],⟨areaIndex (0,2,7),true,(20103/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20103/200000)⟩, ⟨areaIndex (0,1,7),true,(62071/500000)⟩, ⟨areaIndex (4,5,8),true,(53041/500000)⟩,
   ⟨areaIndex (1,5,8),true,(65081/250000)⟩, ⟨areaIndex (0,5,8),true,(137631/1000000)⟩, ⟨areaIndex (3,7,8),true,(66803/500000)⟩,
   ⟨areaIndex (3,7,9),true,(66349/500000)⟩, ⟨areaIndex (4,7,8),true,(497/5000)⟩, ⟨areaIndex (0,7,8),true,(18687/125000)⟩,
   ⟨areaIndex (0,4,7),true,(179407/500000)⟩, ⟨areaIndex (1,7,8),true,(108269/1000000)⟩, ⟨areaIndex (3,4,7),true,(64891/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[206, 2, 19, 25, 263, 47, 261],⟨areaIndex (0,1,8),true,(51341/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 231, 233, 16, 22],⟨areaIndex (1,2,7),true,(25447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 232, 234, 51, 53],⟨areaIndex (2,3,7),true,(37459/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 233, 235, 51, 28],⟨areaIndex (2,4,7),true,(132659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 11, 6, 241, 53, 1],⟨areaIndex (2,3,8),true,(216529/1000000)⟩⟩, .regular ⟨.polynomial 25,[235, 12],⟨areaIndex (0,2,4),true,(2797/4000)⟩⟩,
   .regular ⟨.polynomial 26,[236, 11],⟨areaIndex (2,3,5),true,(45841/62500)⟩⟩, .regular ⟨.polynomial 27,[237, 14],⟨areaIndex (2,4,5),true,(2797/4000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 258, 247],⟨areaIndex (0,1,4),true,(97841/250000)⟩⟩, .regular ⟨.polynomial 54,[9, 38, 6],⟨areaIndex (0,2,3),true,(53467/125000)⟩⟩,
   .regular ⟨.polynomial 30,[262, 14, 235],⟨areaIndex (0,3,5),true,(323631/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 7],⟨areaIndex (1,2,4),true,(74327/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(74327/200000)⟩, ⟨areaIndex (0,3,5),true,(323631/1000000)⟩, ⟨areaIndex (0,2,3),true,(53467/125000)⟩,
   ⟨areaIndex (0,1,4),true,(97841/250000)⟩, ⟨areaIndex (2,4,5),true,(2797/4000)⟩, ⟨areaIndex (2,3,5),true,(45841/62500)⟩,
   ⟨areaIndex (0,2,4),true,(2797/4000)⟩, ⟨areaIndex (2,3,8),true,(216529/1000000)⟩, ⟨areaIndex (2,4,7),true,(132659/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(37459/250000)⟩, ⟨areaIndex (1,2,7),true,(25447/250000)⟩, ⟨areaIndex (0,1,8),true,(51341/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[10, 22, 242],⟨areaIndex (1,2,8),true,(303057/1000000)⟩⟩, .regular ⟨.polynomial 32,[254, 251, 19],⟨areaIndex (1,3,9),true,(159349/500000)⟩⟩,
   .regular ⟨.polynomial 33,[194, 11, 246],⟨areaIndex (3,5,7),false,(166041/250000)⟩⟩, .regular ⟨.polynomial 34,[240, 20, 43],⟨areaIndex (3,5,7),true,(94039/250000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 248, 49, 12, 222],⟨areaIndex (0,2,7),true,(100647/1000000)⟩⟩, .regular ⟨.polynomial 49,[32, 247, 4, 249, 30],⟨areaIndex (1,2,7),true,(25523/250000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 248, 13, 250, 31],⟨areaIndex (2,3,7),true,(9379/62500)⟩⟩, .regular ⟨.polynomial 3,[11, 249, 44, 251, 32],⟨areaIndex (2,4,7),true,(33173/250000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 246, 274, 255, 34],⟨areaIndex (0,3,9),true,(218387/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 258, 275, 9, 237],⟨areaIndex (1,3,4),true,(85093/500000)⟩⟩,
   .regular ⟨.polynomial 37,[283, 15, 11, 37, 232],⟨areaIndex (0,2,5),true,(90569/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 248, 12, 42, 203],⟨areaIndex (0,5,8),true,(69151/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(69151/500000)⟩, ⟨areaIndex (0,2,5),true,(90569/500000)⟩, ⟨areaIndex (1,3,4),true,(85093/500000)⟩,
   ⟨areaIndex (0,3,9),true,(218387/1000000)⟩, ⟨areaIndex (2,4,7),true,(33173/250000)⟩, ⟨areaIndex (2,3,7),true,(9379/62500)⟩,
   ⟨areaIndex (1,2,7),true,(25523/250000)⟩, ⟨areaIndex (0,2,7),true,(100647/1000000)⟩, ⟨areaIndex (3,5,7),true,(94039/250000)⟩,
   ⟨areaIndex (3,5,7),false,(166041/250000)⟩, ⟨areaIndex (1,3,9),true,(159349/500000)⟩, ⟨areaIndex (1,2,8),true,(303057/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 39,[39, 8, 266, 256, 204],⟨areaIndex (1,5,7),true,(204747/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 250, 44, 253, 205],⟨areaIndex (4,5,8),true,(13263/125000)⟩⟩,
   .regular ⟨.polynomial 51,[263, 274, 252, 9, 261, 35, 42],⟨areaIndex (0,3,7),true,(178571/1000000)⟩⟩, .regular ⟨.polynomial 10,[259, 53, 257, 269, 46, 268, 240],⟨areaIndex (5,7,8),true,(75107/500000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 260, 39, 43, 269, 20, 208],⟨areaIndex (1,4,7),true,(69131/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 48, 256, 44, 268, 22, 235],⟨areaIndex (1,3,8),true,(4459/25000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 255, 37, 23, 260, 258, 15],⟨areaIndex (2,4,8),true,(141373/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 261],⟨areaIndex (0,2,8),true,(343143/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[284, 8, 257],⟨areaIndex (0,3,5),true,(162151/500000)⟩⟩, .regular ⟨.polynomial 17,[15, 274, 14],⟨areaIndex (1,2,3),true,(86289/250000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 264],⟨areaIndex (1,2,8),true,(303361/1000000)⟩⟩, .regular ⟨.polynomial 45,[241, 15, 267],⟨areaIndex (4,5,7),false,(131177/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(131177/200000)⟩, ⟨areaIndex (1,2,8),true,(303361/1000000)⟩, ⟨areaIndex (1,2,3),true,(86289/250000)⟩,
   ⟨areaIndex (0,3,5),true,(162151/500000)⟩, ⟨areaIndex (0,2,8),true,(343143/1000000)⟩, ⟨areaIndex (2,4,8),true,(141373/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(4459/25000)⟩, ⟨areaIndex (1,4,7),true,(69131/500000)⟩, ⟨areaIndex (5,7,8),true,(75107/500000)⟩,
   ⟨areaIndex (0,3,7),true,(178571/1000000)⟩, ⟨areaIndex (4,5,8),true,(13263/125000)⟩, ⟨areaIndex (1,5,7),true,(204747/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 19,[268, 266, 8],⟨areaIndex (2,5,8),true,(168107/500000)⟩⟩, .regular ⟨.polynomial 20,[262, 42, 9],⟨areaIndex (3,5,7),true,(18841/50000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 45, 10],⟨areaIndex (4,5,7),true,(177859/500000)⟩⟩, .regular ⟨.polynomial 46,[31],⟨areaIndex (2,4,9),false,(1203/4000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(86289/250000)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(1203/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[261, 281, 292, 41, 19, 1, 248],⟨areaIndex (2,5,8),false,(588171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[262, 282, 293, 42, 22, 29, 269],⟨areaIndex (3,8,9),true,(137993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[262, 282, 292, 45, 298, 22, 270],⟨areaIndex (3,4,7),true,(26007/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[259, 270, 21, 297, 46, 286, 20],⟨areaIndex (1,7,8),true,(108637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[259, 27, 287, 28, 37, 40, 300],⟨areaIndex (0,4,7),true,(89903/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[260, 28, 288, 29, 46, 15, 299],⟨areaIndex (0,7,8),true,(150817/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(150817/1000000)⟩, ⟨areaIndex (0,4,7),true,(89903/250000)⟩, ⟨areaIndex (1,7,8),true,(108637/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(26007/200000)⟩, ⟨areaIndex (3,8,9),true,(137993/1000000)⟩, ⟨areaIndex (2,5,8),false,(588171/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(1203/4000)⟩, ⟨areaIndex (1,2,5),true,(86289/250000)⟩, ⟨areaIndex (2,4,9),false,(1203/4000)⟩,
   ⟨areaIndex (4,5,7),true,(177859/500000)⟩, ⟨areaIndex (3,5,7),true,(18841/50000)⟩, ⟨areaIndex (2,5,8),true,(168107/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[261, 29, 289, 30, 287, 17, 275],⟨areaIndex (4,7,8),true,(49741/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[226, 279, 3, 31, 35, 284, 5],⟨areaIndex (3,7,9),true,(8307/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[259, 24, 53, 289, 291, 5, 12],⟨areaIndex (3,7,8),true,(133877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[231, 276, 14, 46, 28, 18],⟨areaIndex (0,5,8),true,(138787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[232, 277, 15, 47, 11, 294],⟨areaIndex (1,5,8),true,(130483/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[233, 278, 16, 48, 45, 281],⟨areaIndex (4,5,8),true,(26543/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[260, 15, 286, 34, 317, 45, 315],⟨areaIndex (0,1,7),true,(4979/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[261, 16, 287, 35, 49, 32],⟨areaIndex (0,2,7),true,(10103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[262, 2, 19, 25, 319, 47, 317],⟨areaIndex (0,1,8),true,(206789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 287, 289, 16, 22],⟨areaIndex (1,2,7),true,(102541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 288, 290, 51, 53],⟨areaIndex (2,3,7),true,(150209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 289, 291, 51, 28],⟨areaIndex (2,4,7),true,(132917/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(132917/1000000)⟩, ⟨areaIndex (2,3,7),true,(150209/1000000)⟩, ⟨areaIndex (1,2,7),true,(102541/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(206789/1000000)⟩, ⟨areaIndex (0,2,7),true,(10103/100000)⟩, ⟨areaIndex (0,1,7),true,(4979/40000)⟩,
   ⟨areaIndex (4,5,8),true,(26543/250000)⟩, ⟨areaIndex (1,5,8),true,(130483/500000)⟩, ⟨areaIndex (0,5,8),true,(138787/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(133877/1000000)⟩, ⟨areaIndex (3,7,9),true,(8307/62500)⟩, ⟨areaIndex (4,7,8),true,(49741/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 11, 6, 297, 53, 1],⟨areaIndex (2,3,8),true,(108427/500000)⟩⟩, .regular ⟨.polynomial 25,[291, 12],⟨areaIndex (0,2,4),true,(174833/250000)⟩⟩,
   .regular ⟨.polynomial 26,[292, 11],⟨areaIndex (2,3,5),true,(733727/1000000)⟩⟩, .regular ⟨.polynomial 27,[293, 14],⟨areaIndex (2,4,5),true,(174833/250000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 314, 303],⟨areaIndex (0,1,4),true,(392789/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 38, 6],⟨areaIndex (0,2,3),true,(42981/100000)⟩⟩,
   .regular ⟨.polynomial 30,[318, 14, 291],⟨areaIndex (0,3,5),true,(324787/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 7],⟨areaIndex (1,2,4),true,(9343/25000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 22, 298],⟨areaIndex (1,2,8),true,(152089/500000)⟩⟩, .regular ⟨.polynomial 32,[310, 307, 19],⟨areaIndex (1,3,9),true,(4983/15625)⟩⟩,
   .regular ⟨.polynomial 33,[250, 11, 302],⟨areaIndex (3,5,7),false,(663791/1000000)⟩⟩, .regular ⟨.polynomial 34,[296, 20, 43],⟨areaIndex (3,5,7),true,(377091/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(377091/1000000)⟩, ⟨areaIndex (3,5,7),false,(663791/1000000)⟩, ⟨areaIndex (1,3,9),true,(4983/15625)⟩,
   ⟨areaIndex (1,2,8),true,(152089/500000)⟩, ⟨areaIndex (1,2,4),true,(9343/25000)⟩, ⟨areaIndex (0,3,5),true,(324787/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(42981/100000)⟩, ⟨areaIndex (0,1,4),true,(392789/1000000)⟩, ⟨areaIndex (2,4,5),true,(174833/250000)⟩,
   ⟨areaIndex (2,3,5),true,(733727/1000000)⟩, ⟨areaIndex (0,2,4),true,(174833/250000)⟩, ⟨areaIndex (2,3,8),true,(108427/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[10, 304, 49, 12, 278],⟨areaIndex (0,2,7),true,(25271/250000)⟩⟩, .regular ⟨.polynomial 49,[32, 303, 4, 305, 30],⟨areaIndex (1,2,7),true,(10267/100000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 304, 13, 306, 31],⟨areaIndex (2,3,7),true,(150303/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 305, 44, 307, 32],⟨areaIndex (2,4,7),true,(132929/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 302, 330, 311, 34],⟨areaIndex (0,3,9),true,(219183/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 314, 331, 9, 293],⟨areaIndex (1,3,4),true,(171037/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[339, 15, 11, 37, 288],⟨areaIndex (0,2,5),true,(182193/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 304, 12, 42, 259],⟨areaIndex (0,5,8),true,(5563/40000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 8, 322, 312, 260],⟨areaIndex (1,5,7),true,(205897/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 306, 44, 309, 261],⟨areaIndex (4,5,8),true,(5309/50000)⟩⟩,
   .regular ⟨.polynomial 51,[319, 330, 308, 9, 317, 35, 42],⟨areaIndex (0,3,7),true,(179079/1000000)⟩⟩, .regular ⟨.polynomial 10,[315, 53, 313, 325, 46, 324, 296],⟨areaIndex (5,7,8),true,(75251/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(75251/500000)⟩, ⟨areaIndex (0,3,7),true,(179079/1000000)⟩, ⟨areaIndex (4,5,8),true,(5309/50000)⟩,
   ⟨areaIndex (1,5,7),true,(205897/1000000)⟩, ⟨areaIndex (0,5,8),true,(5563/40000)⟩, ⟨areaIndex (0,2,5),true,(182193/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(171037/1000000)⟩, ⟨areaIndex (0,3,9),true,(219183/1000000)⟩, ⟨areaIndex (2,4,7),true,(132929/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(150303/1000000)⟩, ⟨areaIndex (1,2,7),true,(10267/100000)⟩, ⟨areaIndex (0,2,7),true,(25271/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 41,[6, 316, 39, 43, 325, 20, 264],⟨areaIndex (1,4,7),true,(17341/125000)⟩⟩, .regular ⟨.polynomial 42,[7, 48, 312, 44, 324, 22, 291],⟨areaIndex (1,3,8),true,(44761/250000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 311, 37, 23, 316, 314, 15],⟨areaIndex (2,4,8),true,(8851/62500)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 317],⟨areaIndex (0,2,8),true,(344901/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[340, 8, 313],⟨areaIndex (0,3,5),true,(13003/40000)⟩⟩, .regular ⟨.polynomial 17,[15, 330, 14],⟨areaIndex (1,2,3),true,(345973/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 320],⟨areaIndex (1,2,8),true,(304307/1000000)⟩⟩, .regular ⟨.polynomial 45,[297, 15, 323],⟨areaIndex (4,5,7),false,(20489/31250)⟩⟩,
   .regular ⟨.polynomial 19,[324, 322, 8],⟨areaIndex (2,5,8),true,(168251/500000)⟩⟩, .regular ⟨.polynomial 20,[318, 42, 9],⟨areaIndex (3,5,7),true,(377379/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 45, 10],⟨areaIndex (4,5,7),true,(89041/250000)⟩⟩, .regular ⟨.polynomial 46,[31],⟨areaIndex (2,4,9),false,(75167/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(75167/250000)⟩, ⟨areaIndex (4,5,7),true,(89041/250000)⟩, ⟨areaIndex (3,5,7),true,(377379/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(168251/500000)⟩, ⟨areaIndex (4,5,7),false,(20489/31250)⟩, ⟨areaIndex (1,2,8),true,(304307/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(345973/1000000)⟩, ⟨areaIndex (0,3,5),true,(13003/40000)⟩, ⟨areaIndex (0,2,8),true,(344901/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(8851/62500)⟩, ⟨areaIndex (1,3,8),true,(44761/250000)⟩, ⟨areaIndex (1,4,7),true,(17341/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(345973/1000000)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(75167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[317, 337, 348, 41, 19, 1, 304],⟨areaIndex (2,5,8),false,(587931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[318, 338, 349, 42, 22, 29, 325],⟨areaIndex (3,8,9),true,(138123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[318, 338, 348, 45, 354, 22, 326],⟨areaIndex (3,4,7),true,(26031/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[315, 326, 21, 353, 46, 342, 20],⟨areaIndex (1,7,8),true,(108799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[315, 27, 343, 28, 37, 40, 356],⟨areaIndex (0,4,7),true,(35997/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[316, 28, 344, 29, 46, 15, 355],⟨areaIndex (0,7,8),true,(757/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[317, 29, 345, 30, 343, 17, 331],⟨areaIndex (4,7,8),true,(49757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[282, 335, 3, 31, 35, 340, 5],⟨areaIndex (3,7,9),true,(33251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[315, 24, 53, 345, 347, 5, 12],⟨areaIndex (3,7,8),true,(66999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[287, 332, 14, 46, 28, 18],⟨areaIndex (0,5,8),true,(27857/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(27857/200000)⟩, ⟨areaIndex (3,7,8),true,(66999/500000)⟩, ⟨areaIndex (3,7,9),true,(33251/250000)⟩,
   ⟨areaIndex (4,7,8),true,(49757/500000)⟩, ⟨areaIndex (0,7,8),true,(757/5000)⟩, ⟨areaIndex (0,4,7),true,(35997/100000)⟩,
   ⟨areaIndex (1,7,8),true,(108799/1000000)⟩, ⟨areaIndex (3,4,7),true,(26031/200000)⟩, ⟨areaIndex (3,8,9),true,(138123/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(587931/1000000)⟩, ⟨areaIndex (2,3,4),false,(75167/250000)⟩, ⟨areaIndex (1,2,5),true,(345973/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[288, 333, 15, 47, 11, 350],⟨areaIndex (1,5,8),true,(261243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[289, 334, 16, 48, 45, 337],⟨areaIndex (4,5,8),true,(10621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[316, 15, 342, 34, 373, 45, 371],⟨areaIndex (0,1,7),true,(997/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[317, 16, 343, 35, 49, 32],⟨areaIndex (0,2,7),true,(50623/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[318, 2, 19, 25, 375, 47, 373],⟨areaIndex (0,1,8),true,(20743/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 343, 345, 16, 22],⟨areaIndex (1,2,7),true,(51431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 344, 346, 51, 53],⟨areaIndex (2,3,7),true,(37591/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 345, 347, 51, 28],⟨areaIndex (2,4,7),true,(66511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 11, 6, 353, 53, 1],⟨areaIndex (2,3,8),true,(216987/1000000)⟩⟩, .regular ⟨.polynomial 25,[347, 12],⟨areaIndex (0,2,4),true,(174841/250000)⟩⟩,
   .regular ⟨.polynomial 26,[348, 11],⟨areaIndex (2,3,5),true,(91731/125000)⟩⟩, .regular ⟨.polynomial 27,[349, 14],⟨areaIndex (2,4,5),true,(174841/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(174841/250000)⟩, ⟨areaIndex (2,3,5),true,(91731/125000)⟩, ⟨areaIndex (0,2,4),true,(174841/250000)⟩,
   ⟨areaIndex (2,3,8),true,(216987/1000000)⟩, ⟨areaIndex (2,4,7),true,(66511/500000)⟩, ⟨areaIndex (2,3,7),true,(37591/250000)⟩,
   ⟨areaIndex (1,2,7),true,(51431/500000)⟩, ⟨areaIndex (0,1,8),true,(20743/100000)⟩, ⟨areaIndex (0,2,7),true,(50623/500000)⟩,
   ⟨areaIndex (0,1,7),true,(997/8000)⟩, ⟨areaIndex (4,5,8),true,(10621/100000)⟩, ⟨areaIndex (1,5,8),true,(261243/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 28,[7, 370, 359],⟨areaIndex (0,1,4),true,(39343/100000)⟩⟩, .regular ⟨.polynomial 54,[9, 38, 6],⟨areaIndex (0,2,3),true,(430689/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[374, 14, 347],⟨areaIndex (0,3,5),true,(65057/200000)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 7],⟨areaIndex (1,2,4),true,(93653/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 22, 354],⟨areaIndex (1,2,8),true,(304661/1000000)⟩⟩, .regular ⟨.polynomial 32,[366, 363, 19],⟨areaIndex (1,3,9),true,(79751/250000)⟩⟩,
   .regular ⟨.polynomial 33,[306, 11, 358],⟨areaIndex (3,5,7),false,(165909/250000)⟩⟩, .regular ⟨.polynomial 34,[352, 20, 43],⟨areaIndex (3,5,7),true,(151/400)⟩⟩,
   .regular ⟨.polynomial 48,[10, 360, 49, 12, 334],⟨areaIndex (0,2,7),true,(101269/1000000)⟩⟩, .regular ⟨.polynomial 49,[32, 359, 4, 361, 30],⟨areaIndex (1,2,7),true,(51459/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 360, 13, 362, 31],⟨areaIndex (2,3,7),true,(37601/250000)⟩⟩, .regular ⟨.polynomial 3,[11, 361, 44, 363, 32],⟨areaIndex (2,4,7),true,(133027/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(133027/1000000)⟩, ⟨areaIndex (2,3,7),true,(37601/250000)⟩, ⟨areaIndex (1,2,7),true,(51459/500000)⟩,
   ⟨areaIndex (0,2,7),true,(101269/1000000)⟩, ⟨areaIndex (3,5,7),true,(151/400)⟩, ⟨areaIndex (3,5,7),false,(165909/250000)⟩,
   ⟨areaIndex (1,3,9),true,(79751/250000)⟩, ⟨areaIndex (1,2,8),true,(304661/1000000)⟩, ⟨areaIndex (1,2,4),true,(93653/250000)⟩,
   ⟨areaIndex (0,3,5),true,(65057/200000)⟩, ⟨areaIndex (0,2,3),true,(430689/1000000)⟩, ⟨areaIndex (0,1,4),true,(39343/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[10, 358, 386, 367, 34],⟨areaIndex (0,3,9),true,(109757/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 370, 387, 9, 349],⟨areaIndex (1,3,4),true,(85703/500000)⟩⟩,
   .regular ⟨.polynomial 37,[395, 15, 11, 37, 344],⟨areaIndex (0,2,5),true,(91323/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 360, 12, 42, 315],⟨areaIndex (0,5,8),true,(13941/100000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 8, 378, 368, 316],⟨areaIndex (1,5,7),true,(25799/125000)⟩⟩, .regular ⟨.polynomial 7,[17, 362, 44, 365, 317],⟨areaIndex (4,5,8),true,(106213/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[375, 386, 364, 9, 373, 35, 42],⟨areaIndex (0,3,7),true,(35859/200000)⟩⟩, .regular ⟨.polynomial 10,[371, 53, 369, 381, 46, 380, 352],⟨areaIndex (5,7,8),true,(18829/125000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 372, 39, 43, 381, 20, 320],⟨areaIndex (1,4,7),true,(34733/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 48, 368, 44, 380, 22, 347],⟨areaIndex (1,3,8),true,(179339/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 367, 37, 23, 372, 370, 15],⟨areaIndex (2,4,8),true,(141717/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 373],⟨areaIndex (0,2,8),true,(345669/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(345669/1000000)⟩, ⟨areaIndex (2,4,8),true,(141717/1000000)⟩, ⟨areaIndex (1,3,8),true,(179339/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(34733/250000)⟩, ⟨areaIndex (5,7,8),true,(18829/125000)⟩, ⟨areaIndex (0,3,7),true,(35859/200000)⟩,
   ⟨areaIndex (4,5,8),true,(106213/1000000)⟩, ⟨areaIndex (1,5,7),true,(25799/125000)⟩, ⟨areaIndex (0,5,8),true,(13941/100000)⟩,
   ⟨areaIndex (0,2,5),true,(91323/500000)⟩, ⟨areaIndex (1,3,4),true,(85703/500000)⟩, ⟨areaIndex (0,3,9),true,(109757/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 44,[396, 8, 369],⟨areaIndex (0,3,5),true,(32541/100000)⟩⟩, .regular ⟨.polynomial 17,[15, 386, 14],⟨areaIndex (1,2,3),true,(173161/500000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 376],⟨areaIndex (1,2,8),true,(304717/1000000)⟩⟩, .regular ⟨.polynomial 45,[353, 15, 379],⟨areaIndex (4,5,7),false,(13111/20000)⟩⟩,
   .regular ⟨.polynomial 19,[380, 378, 8],⟨areaIndex (2,5,8),true,(42079/125000)⟩⟩, .regular ⟨.polynomial 20,[374, 42, 9],⟨areaIndex (3,5,7),true,(37763/100000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 45, 10],⟨areaIndex (4,5,7),true,(356359/1000000)⟩⟩, .regular ⟨.polynomial 46,[31],⟨areaIndex (2,4,9),false,(75159/250000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(173161/500000)⟩⟩, .regular ⟨.polynomial 24,[33],⟨areaIndex (2,3,4),false,(75159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[373, 393, 404, 41, 19, 1, 360],⟨areaIndex (2,5,8),false,(146957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[374, 394, 405, 42, 22, 29, 381],⟨areaIndex (3,8,9),true,(138177/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(138177/1000000)⟩, ⟨areaIndex (2,5,8),false,(146957/250000)⟩, ⟨areaIndex (2,3,4),false,(75159/250000)⟩,
   ⟨areaIndex (1,2,5),true,(173161/500000)⟩, ⟨areaIndex (2,4,9),false,(75159/250000)⟩, ⟨areaIndex (4,5,7),true,(356359/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(37763/100000)⟩, ⟨areaIndex (2,5,8),true,(42079/125000)⟩, ⟨areaIndex (4,5,7),false,(13111/20000)⟩,
   ⟨areaIndex (1,2,8),true,(304717/1000000)⟩, ⟨areaIndex (1,2,3),true,(173161/500000)⟩, ⟨areaIndex (0,3,5),true,(32541/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[374, 394, 404, 45, 410, 22, 382],⟨areaIndex (3,4,7),true,(130207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[371, 382, 21, 409, 46, 398, 20],⟨areaIndex (1,7,8),true,(10887/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[371, 27, 399, 28, 37, 40, 412],⟨areaIndex (0,4,7),true,(36013/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[372, 28, 400, 29, 46, 15, 411],⟨areaIndex (0,7,8),true,(75829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[373, 29, 401, 30, 399, 17, 387],⟨areaIndex (4,7,8),true,(12441/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[338, 391, 3, 31, 35, 396, 5],⟨areaIndex (3,7,9),true,(33261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[371, 24, 53, 401, 403, 5, 12],⟨areaIndex (3,7,8),true,(33513/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[343, 388, 14, 46, 28, 18],⟨areaIndex (0,5,8),true,(139503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[344, 389, 15, 47, 11, 406],⟨areaIndex (1,5,8),true,(130683/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[345, 390, 16, 48, 45, 393],⟨areaIndex (4,5,8),true,(53113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[372, 15, 398, 34, 429, 45, 427],⟨areaIndex (0,1,7),true,(124693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[373, 16, 399, 35, 49, 32],⟨areaIndex (0,2,7),true,(50669/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(50669/500000)⟩, ⟨areaIndex (0,1,7),true,(124693/1000000)⟩, ⟨areaIndex (4,5,8),true,(53113/500000)⟩,
   ⟨areaIndex (1,5,8),true,(130683/500000)⟩, ⟨areaIndex (0,5,8),true,(139503/1000000)⟩, ⟨areaIndex (3,7,8),true,(33513/250000)⟩,
   ⟨areaIndex (3,7,9),true,(33261/250000)⟩, ⟨areaIndex (4,7,8),true,(12441/125000)⟩, ⟨areaIndex (0,7,8),true,(75829/500000)⟩,
   ⟨areaIndex (0,4,7),true,(36013/100000)⟩, ⟨areaIndex (1,7,8),true,(10887/100000)⟩, ⟨areaIndex (3,4,7),true,(130207/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[374, 2, 19, 25, 431, 47, 429],⟨areaIndex (0,1,8),true,(207719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[14, 29, 399, 401, 16, 22],⟨areaIndex (1,2,7),true,(103/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[15, 30, 400, 402, 51, 53],⟨areaIndex (2,3,7),true,(150431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[16, 31, 401, 403, 51, 28],⟨areaIndex (2,4,7),true,(133067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 32, 11, 6, 409, 53, 1],⟨areaIndex (2,3,8),true,(43409/200000)⟩⟩, .regular ⟨.polynomial 25,[403, 12],⟨areaIndex (0,2,4),true,(349689/500000)⟩⟩,
   .regular ⟨.polynomial 26,[404, 11],⟨areaIndex (2,3,5),true,(366951/500000)⟩⟩, .regular ⟨.polynomial 27,[405, 14],⟨areaIndex (2,4,5),true,(349689/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 426, 415],⟨areaIndex (0,1,4),true,(393719/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 38, 6],⟨areaIndex (0,2,3),true,(53883/125000)⟩⟩,
   .regular ⟨.polynomial 30,[430, 14, 403],⟨areaIndex (0,3,5),true,(325503/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 38, 7],⟨areaIndex (1,2,4),true,(374999/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(374999/1000000)⟩, ⟨areaIndex (0,3,5),true,(325503/1000000)⟩, ⟨areaIndex (0,2,3),true,(53883/125000)⟩,
   ⟨areaIndex (0,1,4),true,(393719/1000000)⟩, ⟨areaIndex (2,4,5),true,(349689/500000)⟩, ⟨areaIndex (2,3,5),true,(366951/500000)⟩,
   ⟨areaIndex (0,2,4),true,(349689/500000)⟩, ⟨areaIndex (2,3,8),true,(43409/200000)⟩, ⟨areaIndex (2,4,7),true,(133067/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(150431/1000000)⟩, ⟨areaIndex (1,2,7),true,(103/1000)⟩, ⟨areaIndex (0,1,8),true,(207719/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[10, 22, 410],⟨areaIndex (1,2,8),true,(30487/100000)⟩⟩, .regular ⟨.polynomial 32,[422, 419, 19],⟨areaIndex (1,3,9),true,(79761/250000)⟩⟩,
   .regular ⟨.polynomial 33,[362, 11, 414],⟨areaIndex (3,5,7),false,(663569/1000000)⟩⟩, .regular ⟨.polynomial 34,[408, 20, 43],⟨areaIndex (3,5,7),true,(94421/250000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 416, 49, 12, 390],⟨areaIndex (0,2,7),true,(25337/250000)⟩⟩, .regular ⟨.polynomial 49,[32, 415, 4, 417, 30],⟨areaIndex (1,2,7),true,(6439/62500)⟩⟩,
   .regular ⟨.polynomial 35,[11, 416, 13, 418, 31],⟨areaIndex (2,3,7),true,(9403/62500)⟩⟩, .regular ⟨.polynomial 3,[11, 417, 44, 419, 32],⟨areaIndex (2,4,7),true,(133069/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 414, 442, 423, 34],⟨areaIndex (0,3,9),true,(109827/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 426, 443, 9, 405],⟨areaIndex (1,3,4),true,(171567/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[451, 15, 11, 37, 400],⟨areaIndex (0,2,5),true,(91421/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 416, 12, 42, 371],⟨areaIndex (0,5,8),true,(139557/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(139557/1000000)⟩, ⟨areaIndex (0,2,5),true,(91421/500000)⟩, ⟨areaIndex (1,3,4),true,(171567/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(109827/500000)⟩, ⟨areaIndex (2,4,7),true,(133069/1000000)⟩, ⟨areaIndex (2,3,7),true,(9403/62500)⟩,
   ⟨areaIndex (1,2,7),true,(6439/62500)⟩, ⟨areaIndex (0,2,7),true,(25337/250000)⟩, ⟨areaIndex (3,5,7),true,(94421/250000)⟩,
   ⟨areaIndex (3,5,7),false,(663569/1000000)⟩, ⟨areaIndex (1,3,9),true,(79761/250000)⟩, ⟨areaIndex (1,2,8),true,(30487/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 39,[39, 8, 434, 424, 372],⟨areaIndex (1,5,7),true,(12913/62500)⟩⟩, .regular ⟨.polynomial 7,[17, 418, 44, 421, 373],⟨areaIndex (4,5,8),true,(26557/250000)⟩⟩,
   .regular ⟨.polynomial 51,[431, 442, 420, 9, 429, 35, 42],⟨areaIndex (0,3,7),true,(179389/1000000)⟩⟩, .regular ⟨.polynomial 10,[427, 53, 425, 437, 46, 436, 408],⟨areaIndex (5,7,8),true,(150689/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 428, 39, 43, 437, 20, 376],⟨areaIndex (1,4,7),true,(6951/50000)⟩⟩, .regular ⟨.polynomial 42,[7, 48, 424, 44, 436, 22, 403],⟨areaIndex (1,3,8),true,(179469/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 423, 37, 23, 428, 426, 15],⟨areaIndex (2,4,8),true,(141761/1000000)⟩⟩, .regular ⟨.polynomial 52,[14, 39, 429],⟨areaIndex (0,2,8),true,(173003/500000)⟩⟩,
   .regular ⟨.polynomial 44,[452, 8, 425],⟨areaIndex (0,3,5),true,(325557/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 442, 14],⟨areaIndex (1,2,3),true,(43309/125000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 44, 432],⟨areaIndex (1,2,8),true,(152447/500000)⟩⟩, .regular ⟨.polynomial 45,[409, 15, 435],⟨areaIndex (4,5,7),false,(163877/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(163877/250000)⟩, ⟨areaIndex (1,2,8),true,(152447/500000)⟩, ⟨areaIndex (1,2,3),true,(43309/125000)⟩,
   ⟨areaIndex (0,3,5),true,(325557/1000000)⟩, ⟨areaIndex (0,2,8),true,(173003/500000)⟩, ⟨areaIndex (2,4,8),true,(141761/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(179469/1000000)⟩, ⟨areaIndex (1,4,7),true,(6951/50000)⟩, ⟨areaIndex (5,7,8),true,(150689/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(179389/1000000)⟩, ⟨areaIndex (4,5,8),true,(26557/250000)⟩, ⟨areaIndex (1,5,7),true,(12913/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 19,[436, 434, 8],⟨areaIndex (2,5,8),true,(336689/1000000)⟩⟩, .regular ⟨.polynomial 20,[430, 42, 9],⟨areaIndex (3,5,7),true,(377741/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 45, 10],⟨areaIndex (4,5,7),true,(71289/200000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(43309/125000)⟩⟩,
   .regular ⟨.polynomial 24,[32],⟨areaIndex (2,3,4),false,(150311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[428, 448, 459, 40, 18, 1, 415],⟨areaIndex (2,5,8),false,(73473/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[429, 449, 460, 41, 21, 28, 436],⟨areaIndex (3,8,9),true,(691/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[429, 449, 459, 44, 465, 21, 437],⟨areaIndex (3,4,7),true,(130229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[426, 437, 20, 464, 45, 453, 19],⟨areaIndex (1,7,8),true,(108901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[426, 26, 454, 27, 44, 13, 465],⟨areaIndex (0,7,8),true,(151773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[427, 27, 455, 28, 453, 15, 441],⟨areaIndex (4,7,8),true,(49767/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[392, 445, 2, 29, 33, 450, 4],⟨areaIndex (3,7,9),true,(133061/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(133061/1000000)⟩, ⟨areaIndex (4,7,8),true,(49767/500000)⟩, ⟨areaIndex (0,7,8),true,(151773/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(108901/1000000)⟩, ⟨areaIndex (3,4,7),true,(130229/1000000)⟩, ⟨areaIndex (3,8,9),true,(691/5000)⟩,
   ⟨areaIndex (2,5,8),false,(73473/125000)⟩, ⟨areaIndex (2,3,4),false,(150311/500000)⟩, ⟨areaIndex (1,2,5),true,(43309/125000)⟩,
   ⟨areaIndex (4,5,7),true,(71289/200000)⟩, ⟨areaIndex (3,5,7),true,(377741/1000000)⟩, ⟨areaIndex (2,5,8),true,(336689/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[425, 22, 51, 455, 457, 4, 10],⟨areaIndex (3,7,8),true,(5363/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[397, 442, 12, 44, 26, 16],⟨areaIndex (0,5,8),true,(69799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[398, 443, 13, 45, 10, 460],⟨areaIndex (1,5,8),true,(261419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[399, 444, 14, 46, 43, 447],⟨areaIndex (4,5,8),true,(106233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[426, 13, 452, 32, 483, 43, 481],⟨areaIndex (0,1,7),true,(124723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[427, 14, 453, 33, 47, 30],⟨areaIndex (0,2,7),true,(50689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[428, 2, 17, 23, 485, 45, 483],⟨areaIndex (0,1,8),true,(207849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 27, 453, 455, 15, 20],⟨areaIndex (1,2,7),true,(5153/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[14, 28, 454, 456, 49, 51],⟨areaIndex (2,3,7),true,(7523/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 29, 455, 457, 49, 26],⟨areaIndex (2,4,7),true,(66543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[22, 30, 11, 6, 463, 51, 1],⟨areaIndex (2,3,8),true,(21707/100000)⟩⟩, .regular ⟨.polynomial 25,[457, 12],⟨areaIndex (0,2,4),true,(87423/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(87423/125000)⟩, ⟨areaIndex (2,3,8),true,(21707/100000)⟩, ⟨areaIndex (2,4,7),true,(66543/500000)⟩,
   ⟨areaIndex (2,3,7),true,(7523/50000)⟩, ⟨areaIndex (1,2,7),true,(5153/50000)⟩, ⟨areaIndex (0,1,8),true,(207849/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(50689/500000)⟩, ⟨areaIndex (0,1,7),true,(124723/1000000)⟩, ⟨areaIndex (4,5,8),true,(106233/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(261419/1000000)⟩, ⟨areaIndex (0,5,8),true,(69799/500000)⟩, ⟨areaIndex (3,7,8),true,(5363/40000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 26,[458, 11],⟨areaIndex (2,3,5),true,(29357/40000)⟩⟩, .regular ⟨.polynomial 27,[459, 14],⟨areaIndex (2,4,5),true,(87423/125000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 480, 469],⟨areaIndex (0,1,4),true,(393849/1000000)⟩⟩, .regular ⟨.polynomial 54,[9, 36, 6],⟨areaIndex (0,2,3),true,(431227/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[484, 14, 457],⟨areaIndex (0,3,5),true,(162799/500000)⟩⟩, .regular ⟨.polynomial 47,[9, 36, 7],⟨areaIndex (1,2,4),true,(187583/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 21, 464],⟨areaIndex (1,2,8),true,(304961/1000000)⟩⟩, .regular ⟨.polynomial 32,[476, 473, 19],⟨areaIndex (1,3,9),true,(319061/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[416, 11, 468],⟨areaIndex (3,5,7),false,(33177/50000)⟩⟩, .regular ⟨.polynomial 34,[462, 20, 41],⟨areaIndex (3,5,7),true,(94441/250000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 470, 47, 12, 444],⟨areaIndex (0,2,7),true,(50691/500000)⟩⟩, .regular ⟨.polynomial 49,[31, 469, 4, 471, 29],⟨areaIndex (1,2,7),true,(10307/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(10307/100000)⟩, ⟨areaIndex (0,2,7),true,(50691/500000)⟩, ⟨areaIndex (3,5,7),true,(94441/250000)⟩,
   ⟨areaIndex (3,5,7),false,(33177/50000)⟩, ⟨areaIndex (1,3,9),true,(319061/1000000)⟩, ⟨areaIndex (1,2,8),true,(304961/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(187583/500000)⟩, ⟨areaIndex (0,3,5),true,(162799/500000)⟩, ⟨areaIndex (0,2,3),true,(431227/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(393849/1000000)⟩, ⟨areaIndex (2,4,5),true,(87423/125000)⟩, ⟨areaIndex (2,3,5),true,(29357/40000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 35,[11, 470, 13, 472, 30],⟨areaIndex (2,3,7),true,(150467/1000000)⟩⟩, .regular ⟨.polynomial 3,[11, 471, 42, 473, 31],⟨areaIndex (2,4,7),true,(133087/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 468, 496, 477, 33],⟨areaIndex (0,3,9),true,(109857/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 480, 497, 9, 459],⟨areaIndex (1,3,4),true,(171637/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[505, 15, 11, 36, 454],⟨areaIndex (0,2,5),true,(182927/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 470, 12, 40, 425],⟨areaIndex (0,5,8),true,(69811/500000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 8, 488, 478, 426],⟨areaIndex (1,5,7),true,(206701/1000000)⟩⟩, .regular ⟨.polynomial 7,[17, 472, 42, 475, 427],⟨areaIndex (4,5,8),true,(53117/500000)⟩⟩,
   .regular ⟨.polynomial 10,[480, 50, 478, 490, 43, 489, 461],⟨areaIndex (5,7,8),true,(75357/500000)⟩⟩, .regular ⟨.polynomial 42,[5, 44, 476, 41, 488, 20, 455],⟨areaIndex (1,3,8),true,(7181/40000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 475, 35, 21, 480, 478, 13],⟨areaIndex (2,4,8),true,(141779/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 37, 481],⟨areaIndex (0,2,8),true,(69231/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(69231/200000)⟩, ⟨areaIndex (2,4,8),true,(141779/1000000)⟩, ⟨areaIndex (1,3,8),true,(7181/40000)⟩,
   ⟨areaIndex (5,7,8),true,(75357/500000)⟩, ⟨areaIndex (4,5,8),true,(53117/500000)⟩, ⟨areaIndex (1,5,7),true,(206701/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(69811/500000)⟩, ⟨areaIndex (0,2,5),true,(182927/1000000)⟩, ⟨areaIndex (1,3,4),true,(171637/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(109857/500000)⟩, ⟨areaIndex (2,4,7),true,(133087/1000000)⟩, ⟨areaIndex (2,3,7),true,(150467/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 44,[504, 6, 477],⟨areaIndex (0,3,5),true,(162811/500000)⟩⟩, .regular ⟨.polynomial 17,[13, 494, 12],⟨areaIndex (1,2,3),true,(346537/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 41, 484],⟨areaIndex (1,2,8),true,(304971/1000000)⟩⟩, .regular ⟨.polynomial 45,[461, 13, 487],⟨areaIndex (4,5,7),false,(65549/100000)⟩⟩,
   .regular ⟨.polynomial 19,[488, 486, 7],⟨areaIndex (2,5,8),true,(168357/500000)⟩⟩, .regular ⟨.polynomial 20,[482, 40, 8],⟨areaIndex (3,5,7),true,(377789/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 43, 9],⟨areaIndex (4,5,7),true,(178241/500000)⟩⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(346537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[479, 499, 510, 37, 15, 0, 466],⟨areaIndex (2,5,8),false,(117553/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[480, 500, 511, 38, 18, 25, 487],⟨areaIndex (3,8,9),true,(13821/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[480, 500, 510, 41, 516, 18, 488],⟨areaIndex (3,4,7),true,(130239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[477, 488, 17, 515, 42, 504, 16],⟨areaIndex (1,7,8),true,(54457/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(54457/500000)⟩, ⟨areaIndex (3,4,7),true,(130239/1000000)⟩, ⟨areaIndex (3,8,9),true,(13821/100000)⟩,
   ⟨areaIndex (2,5,8),false,(117553/200000)⟩, ⟨areaIndex (1,2,5),true,(346537/1000000)⟩, ⟨areaIndex (4,5,7),true,(178241/500000)⟩,
   ⟨areaIndex (3,5,7),true,(377789/1000000)⟩, ⟨areaIndex (2,5,8),true,(168357/500000)⟩, ⟨areaIndex (4,5,7),false,(65549/100000)⟩,
   ⟨areaIndex (1,2,8),true,(304971/1000000)⟩, ⟨areaIndex (1,2,3),true,(346537/1000000)⟩, ⟨areaIndex (0,3,5),true,(162811/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[477, 23, 505, 24, 41, 12, 516],⟨areaIndex (0,7,8),true,(9489/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[478, 24, 506, 25, 504, 14, 492],⟨areaIndex (4,7,8),true,(6221/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[443, 496, 2, 26, 30, 501, 4],⟨areaIndex (3,7,9),true,(33267/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[476, 19, 48, 506, 508, 4, 9],⟨areaIndex (3,7,8),true,(26817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[448, 493, 11, 41, 23, 15],⟨areaIndex (0,5,8),true,(3491/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[449, 494, 12, 42, 39, 497],⟨areaIndex (4,5,8),true,(106237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[476, 11, 502, 28, 533, 39, 531],⟨areaIndex (0,1,7),true,(124737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[477, 1, 14, 20, 534, 40, 532],⟨areaIndex (0,1,8),true,(207907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[11, 23, 502, 504, 12, 17],⟨areaIndex (1,2,7),true,(20617/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[12, 24, 503, 505, 44, 46],⟨areaIndex (2,3,7),true,(18809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[13, 25, 504, 506, 44, 23],⟨areaIndex (2,4,7),true,(66547/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[19, 26, 9, 5, 512, 46, 1],⟨areaIndex (2,3,8),true,(217081/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(217081/1000000)⟩, ⟨areaIndex (2,4,7),true,(66547/500000)⟩, ⟨areaIndex (2,3,7),true,(18809/125000)⟩,
   ⟨areaIndex (1,2,7),true,(20617/200000)⟩, ⟨areaIndex (0,1,8),true,(207907/1000000)⟩, ⟨areaIndex (0,1,7),true,(124737/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(106237/1000000)⟩, ⟨areaIndex (0,5,8),true,(3491/25000)⟩, ⟨areaIndex (3,7,8),true,(26817/200000)⟩,
   ⟨areaIndex (3,7,9),true,(33267/250000)⟩, ⟨areaIndex (4,7,8),true,(6221/62500)⟩, ⟨areaIndex (0,7,8),true,(9489/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 25,[506, 10],⟨areaIndex (0,2,4),true,(349693/500000)⟩⟩, .regular ⟨.polynomial 26,[507, 9],⟨areaIndex (2,3,5),true,(146787/200000)⟩⟩,
   .regular ⟨.polynomial 27,[508, 12],⟨areaIndex (2,4,5),true,(349693/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 527, 517],⟨areaIndex (0,1,9),true,(310737/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[532, 11, 505],⟨areaIndex (0,3,5),true,(8141/25000)⟩⟩, .regular ⟨.polynomial 31,[8, 17, 511],⟨areaIndex (1,2,8),true,(304999/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[523, 520, 15],⟨areaIndex (1,3,9),true,(79767/250000)⟩⟩, .regular ⟨.polynomial 33,[463, 9, 515],⟨areaIndex (3,5,7),false,(82941/125000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 516, 39, 9, 490],⟨areaIndex (0,2,7),true,(101397/1000000)⟩⟩, .regular ⟨.polynomial 49,[25, 515, 3, 517, 24],⟨areaIndex (1,2,7),true,(10309/100000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 516, 10, 518, 25],⟨areaIndex (2,3,7),true,(6019/40000)⟩⟩, .regular ⟨.polynomial 37,[548, 9, 6, 27, 497],⟨areaIndex (0,2,5),true,(45741/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(45741/250000)⟩, ⟨areaIndex (2,3,7),true,(6019/40000)⟩, ⟨areaIndex (1,2,7),true,(10309/100000)⟩,
   ⟨areaIndex (0,2,7),true,(101397/1000000)⟩, ⟨areaIndex (3,5,7),false,(82941/125000)⟩, ⟨areaIndex (1,3,9),true,(79767/250000)⟩,
   ⟨areaIndex (1,2,8),true,(304999/1000000)⟩, ⟨areaIndex (0,3,5),true,(8141/25000)⟩, ⟨areaIndex (0,1,9),true,(310737/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(349693/500000)⟩, ⟨areaIndex (2,3,5),true,(146787/200000)⟩, ⟨areaIndex (0,2,4),true,(349693/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[0, 513, 7, 31, 468],⟨areaIndex (0,5,8),true,(2793/20000)⟩⟩, .regular ⟨.polynomial 10,[521, 39, 519, 531, 32, 530, 502],⟨areaIndex (5,7,8),true,(6029/40000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 515, 24, 12, 520, 518, 6],⟨areaIndex (2,4,8),true,(141787/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 26, 521],⟨areaIndex (0,2,8),true,(346221/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[544, 3, 517],⟨areaIndex (0,3,5),true,(6513/20000)⟩⟩, .regular ⟨.polynomial 17,[7, 534, 6],⟨areaIndex (1,2,3),true,(69313/200000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 30, 524],⟨areaIndex (1,2,8),true,(76251/250000)⟩⟩, .regular ⟨.polynomial 19,[527, 525, 5],⟨areaIndex (2,5,8),true,(13469/40000)⟩⟩,
   .regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(69313/200000)⟩⟩, .regular ⟨.polynomial 24,[18],⟨areaIndex (2,3,4),false,(150307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[517, 537, 548, 26, 10, 1, 504],⟨areaIndex (2,5,8),false,(146939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[479, 524, 3, 23, 2, 541],⟨areaIndex (1,5,8),true,(261453/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(261453/1000000)⟩, ⟨areaIndex (2,5,8),false,(146939/250000)⟩, ⟨areaIndex (2,3,4),false,(150307/500000)⟩,
   ⟨areaIndex (1,2,5),true,(69313/200000)⟩, ⟨areaIndex (2,5,8),true,(13469/40000)⟩, ⟨areaIndex (1,2,8),true,(76251/250000)⟩,
   ⟨areaIndex (1,2,3),true,(69313/200000)⟩, ⟨areaIndex (0,3,5),true,(6513/20000)⟩, ⟨areaIndex (0,2,8),true,(346221/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(141787/1000000)⟩, ⟨areaIndex (5,7,8),true,(6029/40000)⟩, ⟨areaIndex (0,5,8),true,(2793/20000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 10, 530, 532, 3, 5],⟨areaIndex (1,2,7),true,(103097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 531, 533, 22, 10],⟨areaIndex (2,4,7),true,(133097/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(133097/1000000)⟩, ⟨areaIndex (1,2,7),true,(103097/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(310737/1000000)⟩, ⟨areaIndex (0,2,8),true,(346221/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6513/20000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(103097/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(79767/250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(261453/1000000)⟩, ⟨areaIndex (2,3,4),false,(150307/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(133097/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpppmStage1
