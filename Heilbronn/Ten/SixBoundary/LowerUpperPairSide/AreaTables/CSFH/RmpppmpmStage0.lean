module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421369/1000000),(907/1000)), ((119863/1000000),(793217/1000000)), ((21133/200000),(17069/25000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(186569/250000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(56600917/62500000)⟩, ⟨areaIndex (2,4,9),false,(41815510319/62500000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩, ⟨areaIndex (1,8,9),false,(10139462791/12500000000)⟩, ⟨areaIndex (1,5,9),false,(48659132091/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (56600917/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (41815510319/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (10139462791/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48659132091/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 8 1 3 4 5

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 0 1 3 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 7 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 1 3 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 2 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,1,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,7,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,1,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,8,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 3 0 2 5 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 0 3 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 7 1 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,2,3,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,4,5) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,4,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 33, 27],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[35, 31, 34, 32, 4],⟨areaIndex (2,5,7),true,(138699/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 23, 40, 0, 4],⟨areaIndex (1,5,7),true,(126583/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 19, 0, 23, 2],⟨areaIndex (1,5,8),true,(97913/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 20, 2, 24, 3],⟨areaIndex (2,5,8),true,(99359/1000000)⟩⟩, .regular ⟨.polynomial 5,[44, 53, 30, 63, 43, 54, 12],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 43, 25, 51, 36, 44, 15],⟨areaIndex (2,5,7),true,(148769/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 37, 44, 63, 59, 51, 10],⟨areaIndex (0,1,7),true,(96911/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 64, 54, 38, 55, 37, 9],⟨areaIndex (0,7,8),true,(6137/62500)⟩⟩, .regular ⟨.polynomial 9,[47, 39, 30, 53, 46, 40, 12],⟨areaIndex (1,5,7),true,(7079/40000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 30, 59, 44, 64, 35, 23],⟨areaIndex (2,4,8),true,(118493/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 32, 41, 49, 53, 36, 13],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (2,4,8),true,(118493/1000000)⟩, ⟨areaIndex (1,5,7),true,(7079/40000)⟩,
   ⟨areaIndex (0,7,8),true,(6137/62500)⟩, ⟨areaIndex (0,1,7),true,(96911/1000000)⟩, ⟨areaIndex (2,5,7),true,(148769/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(22491/200000)⟩, ⟨areaIndex (2,5,8),true,(99359/1000000)⟩, ⟨areaIndex (1,5,8),true,(97913/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(126583/1000000)⟩, ⟨areaIndex (2,5,7),true,(138699/1000000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 30, 50, 61, 71, 35, 25],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 65, 50],⟨areaIndex (0,1,3),true,(282911/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 62, 34],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 62, 30],⟨areaIndex (0,8,9),true,(8881/31250)⟩⟩,
   .regular ⟨.polynomial 16,[53, 4, 40],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩, .regular ⟨.polynomial 17,[25, 13, 37],⟨areaIndex (1,3,8),false,(399629/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 14, 36],⟨areaIndex (1,4,5),true,(4743/15625)⟩⟩, .regular ⟨.polynomial 19,[47],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[70],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 21,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[56],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[37, 56, 75, 78, 72, 12, 46],⟨areaIndex (4,7,8),true,(23923/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(23923/250000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (1,4,5),true,(4743/15625)⟩,
   ⟨areaIndex (1,3,8),false,(399629/500000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,8,9),true,(8881/31250)⟩,
   ⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,1,3),true,(282911/1000000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[36, 42, 72, 73, 10, 7, 62],⟨areaIndex (1,3,8),true,(83219/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[37, 43, 73, 74, 17, 13, 15],⟨areaIndex (1,7,8),true,(67/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[38, 44, 74, 75, 83, 61, 60],⟨areaIndex (2,3,8),true,(328741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[39, 45, 75, 76, 79, 51, 48],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 0, 2, 65, 68, 60, 54],⟨areaIndex (2,7,9),true,(57321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[36, 47, 25, 16, 71, 59, 22],⟨areaIndex (2,7,8),true,(801/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[34, 45, 66, 4, 13, 53, 52],⟨areaIndex (3,4,7),true,(28859/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[34, 0, 61, 64, 93, 17, 91],⟨areaIndex (0,1,7),true,(12427/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[35, 1, 62, 65, 11, 17, 82],⟨areaIndex (0,5,7),true,(281669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[36, 2, 63, 66, 76, 71, 14],⟨areaIndex (1,5,7),true,(204337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[37, 3, 64, 67, 75, 9, 21],⟨areaIndex (1,7,8),true,(128603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[38, 4, 65, 68, 13, 60],⟨areaIndex (3,5,7),false,(322689/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(322689/500000)⟩, ⟨areaIndex (1,7,8),true,(128603/1000000)⟩, ⟨areaIndex (1,5,7),true,(204337/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(281669/1000000)⟩, ⟨areaIndex (0,1,7),true,(12427/100000)⟩, ⟨areaIndex (3,4,7),true,(28859/250000)⟩,
   ⟨areaIndex (2,7,8),true,(801/8000)⟩, ⟨areaIndex (2,7,9),true,(57321/500000)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(328741/1000000)⟩, ⟨areaIndex (1,7,8),true,(67/625)⟩, ⟨areaIndex (1,3,8),true,(83219/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[39, 5, 66, 69, 16, 13],⟨areaIndex (4,5,7),false,(17661/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[15, 57, 32, 10, 94, 16],⟨areaIndex (0,2,8),true,(65843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[18, 56, 33, 27, 91, 49, 48],⟨areaIndex (0,8,9),false,(150923/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[19, 57, 34, 28, 40, 39],⟨areaIndex (2,8,9),false,(378101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[41, 57, 11, 70, 2, 89, 24],⟨areaIndex (0,7,8),true,(124953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 56, 12, 11, 76, 64, 63],⟨areaIndex (3,4,7),true,(57937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 58, 14, 62, 76, 35],⟨areaIndex (2,5,8),true,(30361/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 59, 19, 61, 99, 22, 98],⟨areaIndex (0,2,8),true,(82109/500000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 60],⟨areaIndex (1,3,5),true,(728453/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 61],⟨areaIndex (2,3,5),true,(27999/40000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 98, 83],⟨areaIndex (0,1,3),true,(31027/100000)⟩⟩, .regular ⟨.polynomial 25,[6, 94, 62],⟨areaIndex (0,8,9),true,(310953/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(310953/1000000)⟩, ⟨areaIndex (0,1,3),true,(31027/100000)⟩, ⟨areaIndex (2,3,5),true,(27999/40000)⟩,
   ⟨areaIndex (1,3,5),true,(728453/1000000)⟩, ⟨areaIndex (0,2,8),true,(82109/500000)⟩, ⟨areaIndex (2,5,8),true,(30361/250000)⟩,
   ⟨areaIndex (3,4,7),true,(57937/500000)⟩, ⟨areaIndex (0,7,8),true,(124953/1000000)⟩, ⟨areaIndex (2,8,9),false,(378101/500000)⟩,
   ⟨areaIndex (0,8,9),false,(150923/200000)⟩, ⟨areaIndex (0,2,8),true,(65843/500000)⟩, ⟨areaIndex (4,5,7),false,(17661/31250)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[81, 78, 6],⟨areaIndex (2,3,4),true,(150937/500000)⟩⟩, .regular ⟨.polynomial 27,[38, 6, 67],⟨areaIndex (2,4,5),true,(332937/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 21, 65],⟨areaIndex (2,8,9),true,(307767/1000000)⟩⟩, .regular ⟨.polynomial 29,[71, 23, 67],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[70, 28, 68],⟨areaIndex (4,5,7),true,(70423/250000)⟩⟩, .regular ⟨.polynomial 31,[115, 7, 32, 98, 67],⟨areaIndex (1,2,5),true,(25849/250000)⟩⟩,
   .regular ⟨.polynomial 32,[99, 2, 91, 8, 62],⟨areaIndex (2,3,7),true,(47021/500000)⟩⟩, .regular ⟨.polynomial 33,[111, 80, 105, 6, 35],⟨areaIndex (0,3,4),true,(159947/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[11, 72, 22, 76, 20],⟨areaIndex (1,5,8),true,(8401/62500)⟩⟩, .regular ⟨.polynomial 4,[11, 73, 50, 77, 21],⟨areaIndex (2,5,8),true,(24461/200000)⟩⟩,
   .regular ⟨.polynomial 34,[37, 95, 51, 11, 25, 103, 66],⟨areaIndex (0,2,7),true,(24819/250000)⟩⟩, .regular ⟨.polynomial 6,[9, 96, 6, 104, 89, 14, 68],⟨areaIndex (2,5,7),true,(154891/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(154891/1000000)⟩, ⟨areaIndex (0,2,7),true,(24819/250000)⟩, ⟨areaIndex (2,5,8),true,(24461/200000)⟩,
   ⟨areaIndex (1,5,8),true,(8401/62500)⟩, ⟨areaIndex (0,3,4),true,(159947/1000000)⟩, ⟨areaIndex (2,3,7),true,(47021/500000)⟩,
   ⟨areaIndex (1,2,5),true,(25849/250000)⟩, ⟨areaIndex (4,5,7),true,(70423/250000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(307767/1000000)⟩, ⟨areaIndex (2,4,5),true,(332937/1000000)⟩, ⟨areaIndex (2,3,4),true,(150937/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[4, 2, 83, 39, 109, 14, 40],⟨areaIndex (0,3,8),true,(153407/1000000)⟩⟩, .regular ⟨.polynomial 36,[106, 8, 16, 91, 7, 19, 39],⟨areaIndex (1,4,7),true,(23357/200000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 80, 17, 111, 121, 85, 75],⟨areaIndex (1,4,8),true,(119583/1000000)⟩⟩, .regular ⟨.polynomial 37,[120, 81, 17, 112, 42, 86, 76],⟨areaIndex (2,4,8),true,(33231/250000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 116, 9],⟨areaIndex (0,2,3),true,(143159/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 113, 85],⟨areaIndex (0,3,5),true,(339407/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[103, 4, 24],⟨areaIndex (1,3,4),true,(325659/1000000)⟩⟩, .regular ⟨.polynomial 17,[75, 10, 87],⟨areaIndex (1,3,8),false,(152551/200000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 11, 86],⟨areaIndex (1,4,5),true,(346999/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 99, 27],⟨areaIndex (2,3,4),true,(75729/250000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 12, 88],⟨areaIndex (2,4,5),true,(348229/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(651771/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(651771/1000000)⟩, ⟨areaIndex (2,4,5),true,(348229/1000000)⟩, ⟨areaIndex (2,3,4),true,(75729/250000)⟩,
   ⟨areaIndex (1,4,5),true,(346999/1000000)⟩, ⟨areaIndex (1,3,8),false,(152551/200000)⟩, ⟨areaIndex (1,3,4),true,(325659/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(339407/1000000)⟩, ⟨areaIndex (0,2,3),true,(143159/500000)⟩, ⟨areaIndex (2,4,8),true,(33231/250000)⟩,
   ⟨areaIndex (1,4,8),true,(119583/1000000)⟩, ⟨areaIndex (1,4,7),true,(23357/200000)⟩, ⟨areaIndex (0,3,8),true,(153407/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[26],⟨areaIndex (3,4,5),false,(12001/40000)⟩⟩, .regular ⟨.polynomial 41,[3],⟨areaIndex (2,4,5),false,(174271/250000)⟩⟩,
   .regular ⟨.polynomial 41,[3],⟨areaIndex (2,3,4),false,(651771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[89, 20, 127, 16, 124, 11, 98],⟨areaIndex (4,7,8),true,(1519/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[89, 96, 124, 15, 138, 121, 22],⟨areaIndex (1,2,8),true,(23703/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[89, 95, 125, 126, 30, 10, 32],⟨areaIndex (1,3,8),true,(362237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[90, 96, 126, 127, 13, 8, 32],⟨areaIndex (2,3,8),true,(10559/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[91, 97, 127, 128, 131, 37, 27],⟨areaIndex (3,7,8),true,(120707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 95, 127, 39, 142, 3, 120],⟨areaIndex (1,2,7),true,(93223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[13, 1, 46, 118, 121, 113, 30],⟨areaIndex (2,7,9),true,(23837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[89, 100, 25, 19, 1, 112, 22],⟨areaIndex (2,7,8),true,(50709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[87, 98, 119, 48, 16, 106, 105],⟨areaIndex (3,4,7),true,(59837/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(59837/500000)⟩, ⟨areaIndex (2,7,8),true,(50709/500000)⟩, ⟨areaIndex (2,7,9),true,(23837/200000)⟩,
   ⟨areaIndex (1,2,7),true,(93223/1000000)⟩, ⟨areaIndex (3,7,8),true,(120707/1000000)⟩, ⟨areaIndex (2,3,8),true,(10559/31250)⟩,
   ⟨areaIndex (1,3,8),true,(362237/1000000)⟩, ⟨areaIndex (1,2,8),true,(23703/250000)⟩, ⟨areaIndex (4,7,8),true,(1519/15625)⟩,
   ⟨areaIndex (2,3,4),false,(651771/1000000)⟩, ⟨areaIndex (2,4,5),false,(174271/250000)⟩, ⟨areaIndex (3,4,5),false,(12001/40000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 0, 114, 29, 63, 18, 134],⟨areaIndex (0,5,7),true,(287619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 1, 115, 30, 31, 40, 16],⟨areaIndex (1,5,7),true,(56933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 2, 116, 31, 9, 8, 23],⟨areaIndex (1,7,8),true,(4267/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 3, 117, 32, 65, 112],⟨areaIndex (3,5,7),false,(126659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 4, 118, 33, 14, 15],⟨areaIndex (4,5,7),false,(539849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 37, 29, 34, 151, 42, 148],⟨areaIndex (0,1,7),true,(130103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[68, 110, 32, 11, 135, 98],⟨areaIndex (1,3,8),false,(745587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[17, 109, 33, 27, 144, 102, 101],⟨areaIndex (0,8,9),false,(187577/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[20, 109, 10, 122, 48, 141, 44],⟨areaIndex (0,7,8),true,(134261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 109, 13, 113, 138, 39, 12],⟨areaIndex (1,2,8),true,(47507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 110, 14, 114, 49, 8],⟨areaIndex (1,5,8),true,(2194/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 111, 15, 115, 49, 35],⟨areaIndex (2,5,8),true,(125537/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(125537/1000000)⟩, ⟨areaIndex (1,5,8),true,(2194/15625)⟩, ⟨areaIndex (1,2,8),true,(47507/500000)⟩,
   ⟨areaIndex (0,7,8),true,(134261/1000000)⟩, ⟨areaIndex (0,8,9),false,(187577/250000)⟩, ⟨areaIndex (1,3,8),false,(745587/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(130103/1000000)⟩, ⟨areaIndex (4,5,7),false,(539849/1000000)⟩, ⟨areaIndex (3,5,7),false,(126659/200000)⟩,
   ⟨areaIndex (1,7,8),true,(4267/31250)⟩, ⟨areaIndex (1,5,7),true,(56933/250000)⟩, ⟨areaIndex (0,5,7),true,(287619/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 112, 20, 114, 152, 75, 37],⟨areaIndex (0,2,8),true,(86073/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 113, 21, 115, 147, 12],⟨areaIndex (0,5,8),true,(97611/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 114],⟨areaIndex (1,3,5),true,(368197/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 115],⟨areaIndex (2,3,5),true,(175317/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 152, 137],⟨areaIndex (0,1,3),true,(316103/1000000)⟩⟩, .regular ⟨.polynomial 42,[150, 3, 119],⟨areaIndex (0,4,5),true,(283611/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 149, 117],⟨areaIndex (0,8,9),true,(320261/1000000)⟩⟩, .regular ⟨.polynomial 43,[140, 41, 19],⟨areaIndex (1,3,4),true,(329459/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 9, 122],⟨areaIndex (1,4,5),true,(352999/1000000)⟩⟩, .regular ⟨.polynomial 26,[50, 135, 21],⟨areaIndex (2,3,4),true,(76679/250000)⟩⟩,
   .regular ⟨.polynomial 27,[42, 10, 124],⟨areaIndex (2,4,5),true,(351461/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 25, 122],⟨areaIndex (2,8,9),true,(313603/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(313603/1000000)⟩, ⟨areaIndex (2,4,5),true,(351461/1000000)⟩, ⟨areaIndex (2,3,4),true,(76679/250000)⟩,
   ⟨areaIndex (1,4,5),true,(352999/1000000)⟩, ⟨areaIndex (1,3,4),true,(329459/1000000)⟩, ⟨areaIndex (0,8,9),true,(320261/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(283611/1000000)⟩, ⟨areaIndex (0,1,3),true,(316103/1000000)⟩, ⟨areaIndex (2,3,5),true,(175317/250000)⟩,
   ⟨areaIndex (1,3,5),true,(368197/500000)⟩, ⟨areaIndex (0,5,8),true,(97611/1000000)⟩, ⟨areaIndex (0,2,8),true,(86073/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[128, 28, 124],⟨areaIndex (3,5,7),true,(306707/1000000)⟩⟩, .regular ⟨.polynomial 30,[127, 33, 125],⟨areaIndex (4,5,7),true,(17701/62500)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 169, 6, 118],⟨areaIndex (0,1,4),true,(28727/200000)⟩⟩, .regular ⟨.polynomial 31,[173, 11, 90, 156, 125],⟨areaIndex (1,2,5),true,(103533/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[157, 3, 149, 12, 120],⟨areaIndex (2,3,7),true,(5917/62500)⟩⟩, .regular ⟨.polynomial 33,[169, 138, 11, 7, 39],⟨areaIndex (0,3,4),true,(84701/500000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 130, 29, 132, 25],⟨areaIndex (0,5,8),true,(49203/500000)⟩⟩, .regular ⟨.polynomial 3,[16, 131, 29, 135, 27],⟨areaIndex (1,5,8),true,(70791/500000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 132, 56, 136, 28],⟨areaIndex (2,5,8),true,(125727/1000000)⟩⟩, .regular ⟨.polynomial 34,[96, 154, 57, 16, 32, 162, 125],⟨areaIndex (0,2,7),true,(51333/500000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 155, 8, 163, 148, 19, 127],⟨areaIndex (2,5,7),true,(158119/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 2, 142, 98, 168, 19, 45],⟨areaIndex (0,3,8),true,(161333/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(161333/1000000)⟩, ⟨areaIndex (2,5,7),true,(158119/1000000)⟩, ⟨areaIndex (0,2,7),true,(51333/500000)⟩,
   ⟨areaIndex (2,5,8),true,(125727/1000000)⟩, ⟨areaIndex (1,5,8),true,(70791/500000)⟩, ⟨areaIndex (0,5,8),true,(49203/500000)⟩,
   ⟨areaIndex (0,3,4),true,(84701/500000)⟩, ⟨areaIndex (2,3,7),true,(5917/62500)⟩, ⟨areaIndex (1,2,5),true,(103533/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(28727/200000)⟩, ⟨areaIndex (4,5,7),true,(17701/62500)⟩, ⟨areaIndex (3,5,7),true,(306707/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[165, 10, 21, 150, 8, 36, 98],⟨areaIndex (1,4,7),true,(118207/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 139, 22, 170, 180, 144, 134],⟨areaIndex (1,4,8),true,(121039/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[57, 140, 22, 171, 101, 145, 135],⟨areaIndex (2,4,8),true,(66917/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 175, 10],⟨areaIndex (0,2,3),true,(145169/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 9, 144],⟨areaIndex (0,3,5),true,(352739/1000000)⟩⟩, .regular ⟨.polynomial 47,[174, 10, 143],⟨areaIndex (0,4,5),true,(142203/500000)⟩⟩,
   .regular ⟨.polynomial 16,[163, 5, 42],⟨areaIndex (1,3,4),true,(330881/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 11, 145],⟨areaIndex (1,4,5),true,(355621/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 158, 44],⟨areaIndex (2,3,4),true,(153673/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 12, 147],⟨areaIndex (2,4,5),true,(352561/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(647439/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(142203/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(142203/500000)⟩, ⟨areaIndex (2,4,9),false,(647439/1000000)⟩, ⟨areaIndex (2,4,5),true,(352561/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(153673/500000)⟩, ⟨areaIndex (1,4,5),true,(355621/1000000)⟩, ⟨areaIndex (1,3,4),true,(330881/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(142203/500000)⟩, ⟨areaIndex (0,3,5),true,(352739/1000000)⟩, ⟨areaIndex (0,2,3),true,(145169/500000)⟩,
   ⟨areaIndex (2,4,8),true,(66917/500000)⟩, ⟨areaIndex (1,4,8),true,(121039/1000000)⟩, ⟨areaIndex (1,4,7),true,(118207/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[32],⟨areaIndex (3,4,5),false,(74683/250000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(346327/500000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(647439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[149, 22, 187, 17, 184, 12, 158],⟨areaIndex (4,7,8),true,(3041/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[148, 154, 21, 185, 35, 9, 37],⟨areaIndex (1,3,8),true,(368353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[149, 155, 22, 186, 13, 8, 37],⟨areaIndex (2,3,8),true,(85437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[150, 156, 23, 187, 190, 54, 29],⟨areaIndex (3,7,8),true,(121997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[47, 154, 186, 46, 201, 45, 179],⟨areaIndex (1,2,7),true,(93249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[49, 1, 53, 177, 180, 172, 32],⟨areaIndex (2,7,9),true,(30129/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[148, 159, 25, 19, 1, 171, 22],⟨areaIndex (2,7,8),true,(50983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[146, 157, 178, 55, 15, 165, 164],⟨areaIndex (3,4,7),true,(120273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 173, 30, 205, 42, 32],⟨areaIndex (0,1,7),true,(132451/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(132451/1000000)⟩, ⟨areaIndex (3,4,7),true,(120273/1000000)⟩, ⟨areaIndex (2,7,8),true,(50983/500000)⟩,
   ⟨areaIndex (2,7,9),true,(30129/250000)⟩, ⟨areaIndex (1,2,7),true,(93249/1000000)⟩, ⟨areaIndex (3,7,8),true,(121997/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(85437/250000)⟩, ⟨areaIndex (1,3,8),true,(368353/1000000)⟩, ⟨areaIndex (4,7,8),true,(3041/31250)⟩,
   ⟨areaIndex (2,3,4),false,(647439/1000000)⟩, ⟨areaIndex (2,4,5),false,(346327/500000)⟩, ⟨areaIndex (3,4,5),false,(74683/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 174, 31, 12, 19, 18],⟨areaIndex (0,5,7),true,(294221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 2, 175, 32, 33, 46, 17],⟨areaIndex (1,5,7),true,(2313/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 3, 176, 33, 52, 9, 24],⟨areaIndex (1,7,8),true,(69041/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 4, 177, 34, 125, 172],⟨areaIndex (3,5,7),false,(630491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 5, 178, 35, 14, 15],⟨areaIndex (4,5,7),false,(534787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[127, 169, 32, 11, 194, 157],⟨areaIndex (1,3,8),false,(741851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[16, 168, 33, 27, 203, 161, 160],⟨areaIndex (0,8,9),false,(374739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[17, 169, 34, 28, 191, 157, 156],⟨areaIndex (1,8,9),false,(202779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 169, 11, 182, 55, 201, 49],⟨areaIndex (0,7,8),true,(137013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[5, 169, 14, 173, 54, 7],⟨areaIndex (1,5,8),true,(71369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[6, 170, 15, 174, 54, 35],⟨areaIndex (2,5,8),true,(126763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 171, 19, 173, 211, 23, 37],⟨areaIndex (0,2,8),true,(35207/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(35207/200000)⟩, ⟨areaIndex (2,5,8),true,(126763/1000000)⟩, ⟨areaIndex (1,5,8),true,(71369/500000)⟩,
   ⟨areaIndex (0,7,8),true,(137013/1000000)⟩, ⟨areaIndex (1,8,9),false,(202779/250000)⟩, ⟨areaIndex (0,8,9),false,(374739/500000)⟩,
   ⟨areaIndex (1,3,8),false,(741851/1000000)⟩, ⟨areaIndex (4,5,7),false,(534787/1000000)⟩, ⟨areaIndex (3,5,7),false,(630491/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(69041/500000)⟩, ⟨areaIndex (1,5,7),true,(2313/10000)⟩, ⟨areaIndex (0,5,7),true,(294221/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[7, 172, 20, 174, 30, 11],⟨areaIndex (0,5,8),true,(100623/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 173],⟨areaIndex (1,3,5),true,(184483/250000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 174],⟨areaIndex (2,3,5),true,(87727/125000)⟩⟩, .regular ⟨.polynomial 24,[15, 211, 196],⟨areaIndex (0,1,3),true,(318451/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[209, 3, 178],⟨areaIndex (0,4,5),true,(286623/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 208, 176],⟨areaIndex (0,8,9),true,(323013/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[199, 41, 19],⟨areaIndex (1,3,4),true,(8287/25000)⟩⟩, .regular ⟨.polynomial 44,[41, 9, 181],⟨areaIndex (1,4,5),true,(356777/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[51, 194, 21],⟨areaIndex (2,3,4),true,(61589/200000)⟩⟩, .regular ⟨.polynomial 27,[42, 10, 183],⟨areaIndex (2,4,5),true,(353597/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 25, 181],⟨areaIndex (2,8,9),true,(157741/500000)⟩⟩, .regular ⟨.polynomial 29,[187, 28, 183],⟨areaIndex (3,5,7),true,(307997/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(307997/1000000)⟩, ⟨areaIndex (2,8,9),true,(157741/500000)⟩, ⟨areaIndex (2,4,5),true,(353597/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(61589/200000)⟩, ⟨areaIndex (1,4,5),true,(356777/1000000)⟩, ⟨areaIndex (1,3,4),true,(8287/25000)⟩,
   ⟨areaIndex (0,8,9),true,(323013/1000000)⟩, ⟨areaIndex (0,4,5),true,(286623/1000000)⟩, ⟨areaIndex (0,1,3),true,(318451/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(87727/125000)⟩, ⟨areaIndex (1,3,5),true,(184483/250000)⟩, ⟨areaIndex (0,5,8),true,(100623/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[186, 32, 184],⟨areaIndex (4,5,7),true,(17707/62500)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 228, 6, 177],⟨areaIndex (0,1,4),true,(145877/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[232, 11, 38, 215, 184],⟨areaIndex (1,2,5),true,(52081/500000)⟩⟩, .regular ⟨.polynomial 32,[216, 3, 208, 12, 179],⟨areaIndex (2,3,7),true,(23711/250000)⟩⟩,
   .regular ⟨.polynomial 33,[228, 197, 11, 7, 38],⟨areaIndex (0,3,4),true,(172327/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 189, 28, 191, 24],⟨areaIndex (0,5,8),true,(101009/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[16, 190, 28, 194, 26],⟨areaIndex (1,5,8),true,(28593/200000)⟩⟩, .regular ⟨.polynomial 4,[16, 191, 56, 195, 27],⟨areaIndex (2,5,8),true,(126843/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[44, 213, 57, 16, 31, 221, 184],⟨areaIndex (0,2,7),true,(105199/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 214, 8, 222, 207, 19, 186],⟨areaIndex (2,5,7),true,(79277/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 2, 201, 46, 227, 19, 44],⟨areaIndex (0,3,8),true,(163973/1000000)⟩⟩, .regular ⟨.polynomial 36,[224, 10, 21, 209, 8, 36, 157],⟨areaIndex (1,4,7),true,(59263/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(59263/500000)⟩, ⟨areaIndex (0,3,8),true,(163973/1000000)⟩, ⟨areaIndex (2,5,7),true,(79277/500000)⟩,
   ⟨areaIndex (0,2,7),true,(105199/1000000)⟩, ⟨areaIndex (2,5,8),true,(126843/1000000)⟩, ⟨areaIndex (1,5,8),true,(28593/200000)⟩,
   ⟨areaIndex (0,5,8),true,(101009/1000000)⟩, ⟨areaIndex (0,3,4),true,(172327/1000000)⟩, ⟨areaIndex (2,3,7),true,(23711/250000)⟩,
   ⟨areaIndex (1,2,5),true,(52081/500000)⟩, ⟨areaIndex (0,1,4),true,(145877/1000000)⟩, ⟨areaIndex (4,5,7),true,(17707/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[20, 198, 22, 229, 239, 203, 193],⟨areaIndex (1,4,8),true,(121449/1000000)⟩⟩, .regular ⟨.polynomial 37,[57, 199, 22, 230, 49, 204, 194],⟨areaIndex (2,4,8),true,(16861/125000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 234, 10],⟨areaIndex (0,2,3),true,(293043/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 9, 203],⟨areaIndex (0,3,5),true,(178991/500000)⟩⟩,
   .regular ⟨.polynomial 47,[233, 10, 202],⟨areaIndex (0,4,5),true,(287009/1000000)⟩⟩, .regular ⟨.polynomial 16,[222, 5, 42],⟨areaIndex (1,3,4),true,(331799/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 11, 204],⟨areaIndex (1,4,5),true,(178707/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 217, 44],⟨areaIndex (2,3,4),true,(308117/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 12, 206],⟨areaIndex (2,4,5),true,(354731/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(645269/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(287009/1000000)⟩⟩, .regular ⟨.polynomial 21,[32],⟨areaIndex (3,4,5),false,(37273/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(37273/125000)⟩, ⟨areaIndex (0,2,5),true,(287009/1000000)⟩, ⟨areaIndex (2,4,9),false,(645269/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(354731/1000000)⟩, ⟨areaIndex (2,3,4),true,(308117/1000000)⟩, ⟨areaIndex (1,4,5),true,(178707/500000)⟩,
   ⟨areaIndex (1,3,4),true,(331799/1000000)⟩, ⟨areaIndex (0,4,5),true,(287009/1000000)⟩, ⟨areaIndex (0,3,5),true,(178991/500000)⟩,
   ⟨areaIndex (0,2,3),true,(293043/1000000)⟩, ⟨areaIndex (2,4,8),true,(16861/125000)⟩, ⟨areaIndex (1,4,8),true,(121449/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(691883/1000000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(645269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[208, 22, 246, 17, 243, 12, 217],⟨areaIndex (4,7,8),true,(6089/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[208, 215, 21, 16, 257, 240, 24],⟨areaIndex (1,2,8),true,(95079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[208, 214, 22, 245, 36, 10, 38],⟨areaIndex (1,3,8),true,(370467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[209, 215, 23, 246, 14, 9, 38],⟨areaIndex (2,3,8),true,(43/125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[210, 216, 24, 247, 21, 228, 20],⟨areaIndex (2,7,8),true,(102319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[211, 217, 25, 248, 251, 56, 31],⟨areaIndex (3,7,8),true,(122319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[49, 215, 247, 47, 262, 4, 240],⟨areaIndex (1,2,7),true,(93257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[51, 1, 54, 238, 241, 233, 34],⟨areaIndex (2,7,9),true,(12089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[50, 217, 238, 55, 16, 225, 224],⟨areaIndex (3,4,7),true,(120379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[9, 0, 233, 31, 265, 43, 33],⟨areaIndex (0,1,7),true,(26653/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(26653/200000)⟩, ⟨areaIndex (3,4,7),true,(120379/1000000)⟩, ⟨areaIndex (2,7,9),true,(12089/100000)⟩,
   ⟨areaIndex (1,2,7),true,(93257/1000000)⟩, ⟨areaIndex (3,7,8),true,(122319/1000000)⟩, ⟨areaIndex (2,7,8),true,(102319/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(43/125)⟩, ⟨areaIndex (1,3,8),true,(370467/1000000)⟩, ⟨areaIndex (1,2,8),true,(95079/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6089/62500)⟩, ⟨areaIndex (2,3,4),false,(645269/1000000)⟩, ⟨areaIndex (2,4,5),false,(691883/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[10, 1, 234, 32, 13, 20, 19],⟨areaIndex (0,5,7),true,(148619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[11, 2, 235, 33, 34, 47, 18],⟨areaIndex (1,5,7),true,(29091/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[12, 3, 236, 34, 10, 9, 25],⟨areaIndex (1,7,8),true,(27729/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 4, 237, 35, 185, 232],⟨areaIndex (3,5,7),false,(125859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[14, 5, 238, 36, 15, 16],⟨areaIndex (4,5,7),false,(266723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[187, 229, 33, 11, 254, 217],⟨areaIndex (1,3,8),false,(740633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[17, 228, 34, 28, 263, 221, 220],⟨areaIndex (0,8,9),false,(749333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[18, 229, 35, 29, 251, 217, 216],⟨areaIndex (1,8,9),false,(810767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[22, 229, 10, 242, 56, 261, 50],⟨areaIndex (0,7,8),true,(69059/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 229, 13, 233, 258, 42, 12],⟨areaIndex (1,2,8),true,(95207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 230, 14, 234, 56, 8],⟨areaIndex (1,5,8),true,(17931/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 231, 15, 235, 56, 37],⟨areaIndex (2,5,8),true,(127149/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127149/1000000)⟩, ⟨areaIndex (1,5,8),true,(17931/125000)⟩, ⟨areaIndex (1,2,8),true,(95207/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(69059/500000)⟩, ⟨areaIndex (1,8,9),false,(810767/1000000)⟩, ⟨areaIndex (0,8,9),false,(749333/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(740633/1000000)⟩, ⟨areaIndex (4,5,7),false,(266723/500000)⟩, ⟨areaIndex (3,5,7),false,(125859/200000)⟩,
   ⟨areaIndex (1,7,8),true,(27729/200000)⟩, ⟨areaIndex (1,5,7),true,(29091/125000)⟩, ⟨areaIndex (0,5,7),true,(148619/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 232, 21, 234, 272, 25, 39],⟨areaIndex (0,2,8),true,(89181/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 233, 22, 235, 32, 12],⟨areaIndex (0,5,8),true,(3183/31250)⟩⟩,
   .regular ⟨.polynomial 22,[11, 234],⟨areaIndex (1,3,5),true,(147699/200000)⟩⟩, .regular ⟨.polynomial 23,[20, 235],⟨areaIndex (2,3,5),true,(702169/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 272, 257],⟨areaIndex (0,1,3),true,(63853/200000)⟩⟩, .regular ⟨.polynomial 42,[270, 3, 239],⟨areaIndex (0,4,5),true,(17991/62500)⟩⟩,
   .regular ⟨.polynomial 25,[9, 269, 237],⟨areaIndex (0,8,9),true,(162059/500000)⟩⟩, .regular ⟨.polynomial 43,[260, 43, 20],⟨areaIndex (1,3,4),true,(66381/200000)⟩⟩,
   .regular ⟨.polynomial 44,[43, 9, 242],⟨areaIndex (1,4,5),true,(357897/1000000)⟩⟩, .regular ⟨.polynomial 26,[53, 255, 22],⟨areaIndex (2,3,4),true,(308223/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[44, 10, 244],⟨areaIndex (2,4,5),true,(355037/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 25, 242],⟨areaIndex (2,8,9),true,(316209/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(316209/1000000)⟩, ⟨areaIndex (2,4,5),true,(355037/1000000)⟩, ⟨areaIndex (2,3,4),true,(308223/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(357897/1000000)⟩, ⟨areaIndex (1,3,4),true,(66381/200000)⟩, ⟨areaIndex (0,8,9),true,(162059/500000)⟩,
   ⟨areaIndex (0,4,5),true,(17991/62500)⟩, ⟨areaIndex (0,1,3),true,(63853/200000)⟩, ⟨areaIndex (2,3,5),true,(702169/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(147699/200000)⟩, ⟨areaIndex (0,5,8),true,(3183/31250)⟩, ⟨areaIndex (0,2,8),true,(89181/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 29,[248, 28, 244],⟨areaIndex (3,5,7),true,(308319/1000000)⟩⟩, .regular ⟨.polynomial 30,[247, 34, 245],⟨areaIndex (4,5,7),true,(8857/31250)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 289, 6, 238],⟨areaIndex (0,1,4),true,(146571/1000000)⟩⟩, .regular ⟨.polynomial 31,[293, 11, 40, 276, 245],⟨areaIndex (1,2,5),true,(52237/500000)⟩⟩,
   .regular ⟨.polynomial 32,[277, 3, 269, 12, 240],⟨areaIndex (2,3,7),true,(23727/250000)⟩⟩, .regular ⟨.polynomial 33,[289, 258, 11, 7, 40],⟨areaIndex (0,3,4),true,(2706/15625)⟩⟩,
   .regular ⟨.polynomial 46,[12, 250, 29, 252, 25],⟨areaIndex (0,5,8),true,(25501/250000)⟩⟩, .regular ⟨.polynomial 3,[16, 251, 29, 255, 27],⟨areaIndex (1,5,8),true,(143531/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 252, 58, 256, 28],⟨areaIndex (2,5,8),true,(127201/1000000)⟩⟩, .regular ⟨.polynomial 34,[46, 274, 59, 16, 32, 282, 245],⟨areaIndex (0,2,7),true,(105997/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 275, 8, 283, 268, 19, 247],⟨areaIndex (2,5,7),true,(79399/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 2, 262, 48, 288, 19, 46],⟨areaIndex (0,3,8),true,(103/625)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(103/625)⟩, ⟨areaIndex (2,5,7),true,(79399/500000)⟩, ⟨areaIndex (0,2,7),true,(105997/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127201/1000000)⟩, ⟨areaIndex (1,5,8),true,(143531/1000000)⟩, ⟨areaIndex (0,5,8),true,(25501/250000)⟩,
   ⟨areaIndex (0,3,4),true,(2706/15625)⟩, ⟨areaIndex (2,3,7),true,(23727/250000)⟩, ⟨areaIndex (1,2,5),true,(52237/500000)⟩,
   ⟨areaIndex (0,1,4),true,(146571/1000000)⟩, ⟨areaIndex (4,5,7),true,(8857/31250)⟩, ⟨areaIndex (3,5,7),true,(308319/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[285, 10, 21, 270, 8, 37, 218],⟨areaIndex (1,4,7),true,(118649/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 259, 22, 290, 300, 264, 254],⟨areaIndex (1,4,8),true,(24319/200000)⟩⟩,
   .regular ⟨.polynomial 37,[59, 260, 22, 291, 51, 265, 255],⟨areaIndex (2,4,8),true,(67743/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 295, 10],⟨areaIndex (0,2,3),true,(58781/200000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 9, 264],⟨areaIndex (0,3,5),true,(89951/250000)⟩⟩, .regular ⟨.polynomial 47,[294, 10, 263],⟨areaIndex (0,4,5),true,(72001/250000)⟩⟩,
   .regular ⟨.polynomial 16,[283, 5, 43],⟨areaIndex (1,3,4),true,(83007/250000)⟩⟩, .regular ⟨.polynomial 18,[5, 11, 265],⟨areaIndex (1,4,5),true,(179063/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 278, 45],⟨areaIndex (2,3,4),true,(308287/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 12, 267],⟨areaIndex (2,4,5),true,(355687/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(644313/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(72001/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(72001/250000)⟩, ⟨areaIndex (2,4,9),false,(644313/1000000)⟩, ⟨areaIndex (2,4,5),true,(355687/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(308287/1000000)⟩, ⟨areaIndex (1,4,5),true,(179063/500000)⟩, ⟨areaIndex (1,3,4),true,(83007/250000)⟩,
   ⟨areaIndex (0,4,5),true,(72001/250000)⟩, ⟨areaIndex (0,3,5),true,(89951/250000)⟩, ⟨areaIndex (0,2,3),true,(58781/200000)⟩,
   ⟨areaIndex (2,4,8),true,(67743/500000)⟩, ⟨areaIndex (1,4,8),true,(24319/200000)⟩, ⟨areaIndex (1,4,7),true,(118649/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[32],⟨areaIndex (3,4,5),false,(297831/1000000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(691713/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(644313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[269, 22, 307, 17, 304, 12, 278],⟨areaIndex (4,7,8),true,(97487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[268, 274, 21, 305, 35, 9, 37],⟨areaIndex (1,3,8),true,(371191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[269, 275, 22, 306, 13, 8, 37],⟨areaIndex (2,3,8),true,(34473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[270, 276, 23, 307, 20, 288, 19],⟨areaIndex (2,7,8),true,(25611/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[271, 277, 24, 308, 311, 56, 30],⟨areaIndex (3,7,8),true,(122407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[49, 275, 307, 47, 322, 46, 300],⟨areaIndex (1,2,7),true,(93273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[51, 1, 54, 298, 301, 293, 33],⟨areaIndex (2,7,9),true,(121027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[50, 277, 298, 55, 15, 285, 284],⟨areaIndex (3,4,7),true,(120417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 293, 30, 325, 42, 32],⟨areaIndex (0,1,7),true,(2671/20000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(2671/20000)⟩, ⟨areaIndex (3,4,7),true,(120417/1000000)⟩, ⟨areaIndex (2,7,9),true,(121027/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93273/1000000)⟩, ⟨areaIndex (3,7,8),true,(122407/1000000)⟩, ⟨areaIndex (2,7,8),true,(25611/250000)⟩,
   ⟨areaIndex (2,3,8),true,(34473/100000)⟩, ⟨areaIndex (1,3,8),true,(371191/1000000)⟩, ⟨areaIndex (4,7,8),true,(97487/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(644313/1000000)⟩, ⟨areaIndex (2,4,5),false,(691713/1000000)⟩, ⟨areaIndex (3,4,5),false,(297831/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 294, 31, 12, 19, 18],⟨areaIndex (0,5,7),true,(298367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 2, 295, 32, 33, 46, 17],⟨areaIndex (1,5,7),true,(233351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 3, 296, 33, 52, 9, 24],⟨areaIndex (1,7,8),true,(138929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 4, 297, 34, 245, 292],⟨areaIndex (3,5,7),false,(628783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 5, 298, 35, 14, 15],⟨areaIndex (4,5,7),false,(532971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[247, 289, 32, 11, 314, 277],⟨areaIndex (1,3,8),false,(370121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[16, 288, 33, 27, 323, 281, 280],⟨areaIndex (0,8,9),false,(7493/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[17, 289, 34, 28, 311, 277, 276],⟨areaIndex (1,8,9),false,(405337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 289, 10, 302, 55, 321, 49],⟨areaIndex (0,7,8),true,(3467/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 289, 13, 293, 318, 41, 12],⟨areaIndex (1,2,8),true,(47637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 290, 14, 294, 55, 8],⟨areaIndex (1,5,8),true,(7187/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 291, 15, 295, 55, 36],⟨areaIndex (2,5,8),true,(127341/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127341/1000000)⟩, ⟨areaIndex (1,5,8),true,(7187/50000)⟩, ⟨areaIndex (1,2,8),true,(47637/500000)⟩,
   ⟨areaIndex (0,7,8),true,(3467/25000)⟩, ⟨areaIndex (1,8,9),false,(405337/500000)⟩, ⟨areaIndex (0,8,9),false,(7493/10000)⟩,
   ⟨areaIndex (1,3,8),false,(370121/500000)⟩, ⟨areaIndex (4,5,7),false,(532971/1000000)⟩, ⟨areaIndex (3,5,7),false,(628783/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(138929/1000000)⟩, ⟨areaIndex (1,5,7),true,(233351/1000000)⟩, ⟨areaIndex (0,5,7),true,(298367/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 292, 20, 294, 332, 24, 38],⟨areaIndex (0,2,8),true,(179143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 293, 21, 295, 31, 12],⟨areaIndex (0,5,8),true,(102317/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 294],⟨areaIndex (1,3,5),true,(738779/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 295],⟨areaIndex (2,3,5),true,(351147/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 332, 317],⟨areaIndex (0,1,3),true,(6391/20000)⟩⟩, .regular ⟨.polynomial 42,[330, 3, 299],⟨areaIndex (0,4,5),true,(288317/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 329, 297],⟨areaIndex (0,8,9),true,(8117/25000)⟩⟩, .regular ⟨.polynomial 43,[320, 42, 20],⟨areaIndex (1,3,4),true,(166033/500000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 9, 302],⟨areaIndex (1,4,5),true,(71667/200000)⟩⟩, .regular ⟨.polynomial 26,[52, 315, 22],⟨areaIndex (2,3,4),true,(12333/40000)⟩⟩,
   .regular ⟨.polynomial 27,[43, 10, 304],⟨areaIndex (2,4,5),true,(355827/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 25, 302],⟨areaIndex (2,8,9),true,(316471/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(316471/1000000)⟩, ⟨areaIndex (2,4,5),true,(355827/1000000)⟩, ⟨areaIndex (2,3,4),true,(12333/40000)⟩,
   ⟨areaIndex (1,4,5),true,(71667/200000)⟩, ⟨areaIndex (1,3,4),true,(166033/500000)⟩, ⟨areaIndex (0,8,9),true,(8117/25000)⟩,
   ⟨areaIndex (0,4,5),true,(288317/1000000)⟩, ⟨areaIndex (0,1,3),true,(6391/20000)⟩, ⟨areaIndex (2,3,5),true,(351147/500000)⟩,
   ⟨areaIndex (1,3,5),true,(738779/1000000)⟩, ⟨areaIndex (0,5,8),true,(102317/1000000)⟩, ⟨areaIndex (0,2,8),true,(179143/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[308, 28, 304],⟨areaIndex (3,5,7),true,(308407/1000000)⟩⟩, .regular ⟨.polynomial 30,[307, 33, 305],⟨areaIndex (4,5,7),true,(283487/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 349, 6, 298],⟨areaIndex (0,1,4),true,(146831/1000000)⟩⟩, .regular ⟨.polynomial 31,[353, 11, 39, 336, 305],⟨areaIndex (1,2,5),true,(6537/62500)⟩⟩,
   .regular ⟨.polynomial 32,[337, 3, 329, 12, 300],⟨areaIndex (2,3,7),true,(5933/62500)⟩⟩, .regular ⟨.polynomial 33,[349, 318, 11, 7, 39],⟨areaIndex (0,3,4),true,(86737/500000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 310, 29, 312, 25],⟨areaIndex (0,5,8),true,(25593/250000)⟩⟩, .regular ⟨.polynomial 3,[16, 311, 29, 315, 27],⟨areaIndex (1,5,8),true,(71891/500000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 312, 57, 316, 28],⟨areaIndex (2,5,8),true,(127359/1000000)⟩⟩, .regular ⟨.polynomial 34,[45, 334, 58, 16, 32, 342, 305],⟨areaIndex (0,2,7),true,(106321/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 335, 8, 343, 328, 19, 307],⟨areaIndex (2,5,7),true,(158929/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 2, 322, 47, 348, 19, 45],⟨areaIndex (0,3,8),true,(41271/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(41271/250000)⟩, ⟨areaIndex (2,5,7),true,(158929/1000000)⟩, ⟨areaIndex (0,2,7),true,(106321/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127359/1000000)⟩, ⟨areaIndex (1,5,8),true,(71891/500000)⟩, ⟨areaIndex (0,5,8),true,(25593/250000)⟩,
   ⟨areaIndex (0,3,4),true,(86737/500000)⟩, ⟨areaIndex (2,3,7),true,(5933/62500)⟩, ⟨areaIndex (1,2,5),true,(6537/62500)⟩,
   ⟨areaIndex (0,1,4),true,(146831/1000000)⟩, ⟨areaIndex (4,5,7),true,(283487/1000000)⟩, ⟨areaIndex (3,5,7),true,(308407/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 36,[345, 10, 21, 330, 8, 37, 278],⟨areaIndex (1,4,7),true,(7419/62500)⟩⟩, .regular ⟨.polynomial 12,[20, 319, 22, 350, 360, 324, 314],⟨areaIndex (1,4,8),true,(24331/200000)⟩⟩,
   .regular ⟨.polynomial 37,[58, 320, 22, 351, 50, 325, 315],⟨areaIndex (2,4,8),true,(27139/200000)⟩⟩, .regular ⟨.polynomial 38,[5, 355, 10],⟨areaIndex (0,2,3),true,(294249/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 9, 324],⟨areaIndex (0,3,5),true,(45057/125000)⟩⟩, .regular ⟨.polynomial 47,[354, 10, 323],⟨areaIndex (0,4,5),true,(72093/250000)⟩⟩,
   .regular ⟨.polynomial 16,[343, 5, 43],⟨areaIndex (1,3,4),true,(332121/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 11, 325],⟨areaIndex (1,4,5),true,(358437/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 338, 45],⟨areaIndex (2,3,4),true,(61669/200000)⟩⟩, .regular ⟨.polynomial 40,[6, 12, 327],⟨areaIndex (2,4,5),true,(178027/500000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(321973/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(72093/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(72093/250000)⟩, ⟨areaIndex (2,4,9),false,(321973/500000)⟩, ⟨areaIndex (2,4,5),true,(178027/500000)⟩,
   ⟨areaIndex (2,3,4),true,(61669/200000)⟩, ⟨areaIndex (1,4,5),true,(358437/1000000)⟩, ⟨areaIndex (1,3,4),true,(332121/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(72093/250000)⟩, ⟨areaIndex (0,3,5),true,(45057/125000)⟩, ⟨areaIndex (0,2,3),true,(294249/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(27139/200000)⟩, ⟨areaIndex (1,4,8),true,(24331/200000)⟩, ⟨areaIndex (1,4,7),true,(7419/62500)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 21,[32],⟨areaIndex (3,4,5),false,(148853/500000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(138331/200000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(321973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[329, 22, 367, 17, 364, 12, 338],⟨areaIndex (4,7,8),true,(97509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[328, 334, 21, 365, 35, 9, 37],⟨areaIndex (1,3,8),true,(371457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[329, 335, 22, 366, 13, 8, 37],⟨areaIndex (2,3,8),true,(43127/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[330, 336, 23, 367, 20, 348, 19],⟨areaIndex (2,7,8),true,(51249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[331, 337, 24, 368, 371, 56, 30],⟨areaIndex (3,7,8),true,(24487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[49, 335, 367, 47, 382, 46, 360],⟨areaIndex (1,2,7),true,(46641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[51, 1, 54, 358, 361, 353, 33],⟨areaIndex (2,7,9),true,(4843/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[50, 337, 358, 55, 15, 345, 344],⟨areaIndex (3,4,7),true,(120431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 353, 30, 385, 42, 32],⟨areaIndex (0,1,7),true,(66827/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(66827/500000)⟩, ⟨areaIndex (3,4,7),true,(120431/1000000)⟩, ⟨areaIndex (2,7,9),true,(4843/40000)⟩,
   ⟨areaIndex (1,2,7),true,(46641/500000)⟩, ⟨areaIndex (3,7,8),true,(24487/200000)⟩, ⟨areaIndex (2,7,8),true,(51249/500000)⟩,
   ⟨areaIndex (2,3,8),true,(43127/125000)⟩, ⟨areaIndex (1,3,8),true,(371457/1000000)⟩, ⟨areaIndex (4,7,8),true,(97509/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(321973/500000)⟩, ⟨areaIndex (2,4,5),false,(138331/200000)⟩, ⟨areaIndex (3,4,5),false,(148853/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 354, 31, 12, 19, 18],⟨areaIndex (0,5,7),true,(149391/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 2, 355, 32, 33, 46, 17],⟨areaIndex (1,5,7),true,(233603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 3, 356, 33, 52, 9, 24],⟨areaIndex (1,7,8),true,(139049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 4, 357, 34, 305, 352],⟨areaIndex (3,5,7),false,(314297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 5, 358, 35, 14, 15],⟨areaIndex (4,5,7),false,(333/625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[307, 349, 32, 11, 374, 337],⟨areaIndex (1,3,8),false,(740069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[16, 348, 33, 27, 383, 341, 340],⟨areaIndex (0,8,9),false,(749289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[17, 349, 34, 28, 371, 337, 336],⟨areaIndex (1,8,9),false,(202659/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 349, 10, 362, 55, 381, 49],⟨areaIndex (0,7,8),true,(1389/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 349, 13, 353, 378, 41, 12],⟨areaIndex (1,2,8),true,(95299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 350, 14, 354, 55, 8],⟨areaIndex (1,5,8),true,(143863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 351, 15, 355, 55, 36],⟨areaIndex (2,5,8),true,(127417/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127417/1000000)⟩, ⟨areaIndex (1,5,8),true,(143863/1000000)⟩, ⟨areaIndex (1,2,8),true,(95299/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1389/10000)⟩, ⟨areaIndex (1,8,9),false,(202659/250000)⟩, ⟨areaIndex (0,8,9),false,(749289/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(740069/1000000)⟩, ⟨areaIndex (4,5,7),false,(333/625)⟩, ⟨areaIndex (3,5,7),false,(314297/500000)⟩,
   ⟨areaIndex (1,7,8),true,(139049/1000000)⟩, ⟨areaIndex (1,5,7),true,(233603/1000000)⟩, ⟨areaIndex (0,5,7),true,(149391/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 352, 20, 354, 392, 24, 38],⟨areaIndex (0,2,8),true,(3589/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 353, 21, 355, 31, 12],⟨areaIndex (0,5,8),true,(102487/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 354],⟨areaIndex (1,3,5),true,(738899/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 355],⟨areaIndex (2,3,5),true,(175587/250000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 392, 377],⟨areaIndex (0,1,3),true,(159827/500000)⟩⟩, .regular ⟨.polynomial 42,[390, 3, 359],⟨areaIndex (0,4,5),true,(288487/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 389, 357],⟨areaIndex (0,8,9),true,(3249/10000)⟩⟩, .regular ⟨.polynomial 43,[380, 42, 20],⟨areaIndex (1,3,4),true,(66427/200000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 9, 362],⟨areaIndex (1,4,5),true,(179259/500000)⟩⟩, .regular ⟨.polynomial 26,[52, 375, 22],⟨areaIndex (2,3,4),true,(308359/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[43, 10, 364],⟨areaIndex (2,4,5),true,(22257/62500)⟩⟩, .regular ⟨.polynomial 28,[28, 25, 362],⟨areaIndex (2,8,9),true,(316573/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(316573/1000000)⟩, ⟨areaIndex (2,4,5),true,(22257/62500)⟩, ⟨areaIndex (2,3,4),true,(308359/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(179259/500000)⟩, ⟨areaIndex (1,3,4),true,(66427/200000)⟩, ⟨areaIndex (0,8,9),true,(3249/10000)⟩,
   ⟨areaIndex (0,4,5),true,(288487/1000000)⟩, ⟨areaIndex (0,1,3),true,(159827/500000)⟩, ⟨areaIndex (2,3,5),true,(175587/250000)⟩,
   ⟨areaIndex (1,3,5),true,(738899/1000000)⟩, ⟨areaIndex (0,5,8),true,(102487/1000000)⟩, ⟨areaIndex (0,2,8),true,(3589/20000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 29,[368, 28, 364],⟨areaIndex (3,5,7),true,(61687/200000)⟩⟩, .regular ⟨.polynomial 30,[367, 33, 365],⟨areaIndex (4,5,7),true,(283509/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 409, 6, 358],⟨areaIndex (0,1,4),true,(73467/500000)⟩⟩, .regular ⟨.polynomial 31,[413, 11, 39, 396, 365],⟨areaIndex (1,2,5),true,(104637/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[397, 3, 389, 12, 360],⟨areaIndex (2,3,7),true,(11867/125000)⟩⟩, .regular ⟨.polynomial 33,[409, 378, 11, 7, 39],⟨areaIndex (0,3,4),true,(173579/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 370, 29, 372, 25],⟨areaIndex (0,5,8),true,(102507/1000000)⟩⟩, .regular ⟨.polynomial 3,[16, 371, 29, 375, 27],⟨areaIndex (1,5,8),true,(3597/25000)⟩⟩,
   .regular ⟨.polynomial 4,[16, 372, 57, 376, 28],⟨areaIndex (2,5,8),true,(5097/40000)⟩⟩, .regular ⟨.polynomial 34,[45, 394, 58, 16, 32, 402, 365],⟨areaIndex (0,2,7),true,(53227/500000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 395, 8, 403, 388, 19, 367],⟨areaIndex (2,5,7),true,(79489/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 2, 382, 47, 408, 19, 45],⟨areaIndex (0,3,8),true,(165191/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(165191/1000000)⟩, ⟨areaIndex (2,5,7),true,(79489/500000)⟩, ⟨areaIndex (0,2,7),true,(53227/500000)⟩,
   ⟨areaIndex (2,5,8),true,(5097/40000)⟩, ⟨areaIndex (1,5,8),true,(3597/25000)⟩, ⟨areaIndex (0,5,8),true,(102507/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(173579/1000000)⟩, ⟨areaIndex (2,3,7),true,(11867/125000)⟩, ⟨areaIndex (1,2,5),true,(104637/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(73467/500000)⟩, ⟨areaIndex (4,5,7),true,(283509/1000000)⟩, ⟨areaIndex (3,5,7),true,(61687/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 36,[405, 10, 21, 390, 8, 37, 338],⟨areaIndex (1,4,7),true,(118727/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 379, 22, 410, 420, 384, 374],⟨areaIndex (1,4,8),true,(121679/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[58, 380, 22, 411, 50, 385, 375],⟨areaIndex (2,4,8),true,(4243/31250)⟩⟩, .regular ⟨.polynomial 38,[5, 415, 10],⟨areaIndex (0,2,3),true,(29439/100000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 9, 384],⟨areaIndex (0,3,5),true,(180349/500000)⟩⟩, .regular ⟨.polynomial 47,[414, 10, 383],⟨areaIndex (0,4,5),true,(288507/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[403, 5, 43],⟨areaIndex (1,3,4),true,(166079/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 11, 385],⟨areaIndex (1,4,5),true,(358559/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 398, 45],⟨areaIndex (2,3,4),true,(308367/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 12, 387],⟨areaIndex (2,4,5),true,(356201/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(643799/1000000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (0,2,5),true,(288507/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(288507/1000000)⟩, ⟨areaIndex (2,4,9),false,(643799/1000000)⟩, ⟨areaIndex (2,4,5),true,(356201/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(308367/1000000)⟩, ⟨areaIndex (1,4,5),true,(358559/1000000)⟩, ⟨areaIndex (1,3,4),true,(166079/500000)⟩,
   ⟨areaIndex (0,4,5),true,(288507/1000000)⟩, ⟨areaIndex (0,3,5),true,(180349/500000)⟩, ⟨areaIndex (0,2,3),true,(29439/100000)⟩,
   ⟨areaIndex (2,4,8),true,(4243/31250)⟩, ⟨areaIndex (1,4,8),true,(121679/1000000)⟩, ⟨areaIndex (1,4,7),true,(118727/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 21,[32],⟨areaIndex (3,4,5),false,(74413/250000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(691633/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(643799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[389, 22, 427, 17, 424, 12, 398],⟨areaIndex (4,7,8),true,(97517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[388, 394, 21, 425, 35, 9, 37],⟨areaIndex (1,3,8),true,(92889/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[389, 395, 22, 426, 13, 8, 37],⟨areaIndex (2,3,8),true,(172567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[390, 396, 23, 427, 20, 408, 19],⟨areaIndex (2,7,8),true,(2563/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[391, 397, 24, 428, 431, 56, 30],⟨areaIndex (3,7,8),true,(24489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[49, 395, 427, 47, 442, 46, 420],⟨areaIndex (1,2,7),true,(18657/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[51, 1, 54, 418, 421, 413, 33],⟨areaIndex (2,7,9),true,(24219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[50, 397, 418, 55, 15, 405, 404],⟨areaIndex (3,4,7),true,(120437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 413, 30, 445, 42, 32],⟨areaIndex (0,1,7),true,(66847/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(66847/500000)⟩, ⟨areaIndex (3,4,7),true,(120437/1000000)⟩, ⟨areaIndex (2,7,9),true,(24219/200000)⟩,
   ⟨areaIndex (1,2,7),true,(18657/200000)⟩, ⟨areaIndex (3,7,8),true,(24489/200000)⟩, ⟨areaIndex (2,7,8),true,(2563/25000)⟩,
   ⟨areaIndex (2,3,8),true,(172567/500000)⟩, ⟨areaIndex (1,3,8),true,(92889/250000)⟩, ⟨areaIndex (4,7,8),true,(97517/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(643799/1000000)⟩, ⟨areaIndex (2,4,5),false,(691633/1000000)⟩, ⟨areaIndex (3,4,5),false,(74413/250000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 414, 31, 12, 19, 18],⟨areaIndex (0,5,7),true,(59787/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[10, 2, 415, 32, 33, 46, 17],⟨areaIndex (1,5,7),true,(233703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[11, 3, 416, 33, 52, 9, 24],⟨areaIndex (1,7,8),true,(27819/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 4, 417, 34, 365, 412],⟨areaIndex (3,5,7),false,(314259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 5, 418, 35, 14, 15],⟨areaIndex (4,5,7),false,(532731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[367, 409, 32, 11, 434, 397],⟨areaIndex (1,3,8),false,(739997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[16, 408, 33, 27, 443, 401, 400],⟨areaIndex (0,8,9),false,(149857/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[17, 409, 34, 28, 431, 397, 396],⟨areaIndex (1,8,9),false,(810621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[21, 409, 10, 422, 55, 441, 49],⟨areaIndex (0,7,8),true,(138987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 409, 13, 413, 438, 41, 12],⟨areaIndex (1,2,8),true,(95309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 410, 14, 414, 55, 8],⟨areaIndex (1,5,8),true,(143913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[7, 411, 15, 415, 55, 36],⟨areaIndex (2,5,8),true,(127447/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127447/1000000)⟩, ⟨areaIndex (1,5,8),true,(143913/1000000)⟩, ⟨areaIndex (1,2,8),true,(95309/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(138987/1000000)⟩, ⟨areaIndex (1,8,9),false,(810621/1000000)⟩, ⟨areaIndex (0,8,9),false,(149857/200000)⟩,
   ⟨areaIndex (1,3,8),false,(739997/1000000)⟩, ⟨areaIndex (4,5,7),false,(532731/1000000)⟩, ⟨areaIndex (3,5,7),false,(314259/500000)⟩,
   ⟨areaIndex (1,7,8),true,(27819/200000)⟩, ⟨areaIndex (1,5,7),true,(233703/1000000)⟩, ⟨areaIndex (0,5,7),true,(59787/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 412, 20, 414, 452, 24, 38],⟨areaIndex (0,2,8),true,(44893/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 413, 21, 415, 31, 12],⟨areaIndex (0,5,8),true,(102551/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 414],⟨areaIndex (1,3,5),true,(147789/200000)⟩⟩, .regular ⟨.polynomial 23,[20, 415],⟨areaIndex (2,3,5),true,(70237/100000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 452, 437],⟨areaIndex (0,1,3),true,(159847/500000)⟩⟩, .regular ⟨.polynomial 42,[450, 3, 419],⟨areaIndex (0,4,5),true,(288551/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 449, 417],⟨areaIndex (0,8,9),true,(324987/1000000)⟩⟩, .regular ⟨.polynomial 43,[440, 42, 20],⟨areaIndex (1,3,4),true,(83041/250000)⟩⟩,
   .regular ⟨.polynomial 44,[42, 9, 422],⟨areaIndex (1,4,5),true,(5603/15625)⟩⟩, .regular ⟨.polynomial 26,[52, 435, 22],⟨areaIndex (2,3,4),true,(308373/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[43, 10, 424],⟨areaIndex (2,4,5),true,(356223/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 25, 422],⟨areaIndex (2,8,9),true,(63323/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(63323/200000)⟩, ⟨areaIndex (2,4,5),true,(356223/1000000)⟩, ⟨areaIndex (2,3,4),true,(308373/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(5603/15625)⟩, ⟨areaIndex (1,3,4),true,(83041/250000)⟩, ⟨areaIndex (0,8,9),true,(324987/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(288551/1000000)⟩, ⟨areaIndex (0,1,3),true,(159847/500000)⟩, ⟨areaIndex (2,3,5),true,(70237/100000)⟩,
   ⟨areaIndex (1,3,5),true,(147789/200000)⟩, ⟨areaIndex (0,5,8),true,(102551/1000000)⟩, ⟨areaIndex (0,2,8),true,(44893/250000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 29,[428, 28, 424],⟨areaIndex (3,5,7),true,(61689/200000)⟩⟩, .regular ⟨.polynomial 30,[427, 33, 425],⟨areaIndex (4,5,7),true,(283517/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 469, 6, 418],⟨areaIndex (0,1,4),true,(5879/40000)⟩⟩, .regular ⟨.polynomial 31,[473, 11, 39, 456, 425],⟨areaIndex (1,2,5),true,(52327/500000)⟩⟩,
   .regular ⟨.polynomial 32,[457, 3, 449, 12, 420],⟨areaIndex (2,3,7),true,(94939/1000000)⟩⟩, .regular ⟨.polynomial 33,[469, 438, 11, 7, 39],⟨areaIndex (0,3,4),true,(173619/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 430, 29, 432, 25],⟨areaIndex (0,5,8),true,(51279/500000)⟩⟩, .regular ⟨.polynomial 4,[15, 431, 56, 435, 27],⟨areaIndex (2,5,8),true,(127451/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[44, 453, 57, 15, 31, 461, 424],⟨areaIndex (0,2,7),true,(106503/1000000)⟩⟩, .regular ⟨.polynomial 6,[10, 454, 7, 462, 447, 18, 426],⟨areaIndex (2,5,7),true,(158997/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 2, 441, 46, 467, 18, 44],⟨areaIndex (0,3,8),true,(165231/1000000)⟩⟩, .regular ⟨.polynomial 36,[464, 9, 20, 449, 7, 36, 397],⟨areaIndex (1,4,7),true,(23747/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(23747/200000)⟩, ⟨areaIndex (0,3,8),true,(165231/1000000)⟩, ⟨areaIndex (2,5,7),true,(158997/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(106503/1000000)⟩, ⟨areaIndex (2,5,8),true,(127451/1000000)⟩, ⟨areaIndex (0,5,8),true,(51279/500000)⟩,
   ⟨areaIndex (0,3,4),true,(173619/1000000)⟩, ⟨areaIndex (2,3,7),true,(94939/1000000)⟩, ⟨areaIndex (1,2,5),true,(52327/500000)⟩,
   ⟨areaIndex (0,1,4),true,(5879/40000)⟩, ⟨areaIndex (4,5,7),true,(283517/1000000)⟩, ⟨areaIndex (3,5,7),true,(61689/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 12,[19, 438, 21, 469, 479, 443, 433],⟨areaIndex (1,4,8),true,(15211/125000)⟩⟩, .regular ⟨.polynomial 37,[57, 439, 21, 470, 49, 444, 434],⟨areaIndex (2,4,8),true,(2122/15625)⟩⟩,
   .regular ⟨.polynomial 38,[5, 474, 9],⟨areaIndex (0,2,3),true,(147221/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 8, 443],⟨areaIndex (0,3,5),true,(360789/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[473, 9, 442],⟨areaIndex (0,4,5),true,(144279/500000)⟩⟩, .regular ⟨.polynomial 16,[462, 5, 42],⟨areaIndex (1,3,4),true,(83043/250000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 456, 43],⟨areaIndex (2,3,4),true,(38547/125000)⟩⟩, .regular ⟨.polynomial 40,[5, 11, 445],⟨areaIndex (2,4,5),true,(356259/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(643741/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(144279/500000)⟩⟩,
   .regular ⟨.polynomial 21,[30],⟨areaIndex (3,4,5),false,(29763/100000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(86453/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(86453/125000)⟩, ⟨areaIndex (3,4,5),false,(29763/100000)⟩, ⟨areaIndex (0,2,5),true,(144279/500000)⟩,
   ⟨areaIndex (2,4,9),false,(643741/1000000)⟩, ⟨areaIndex (2,4,5),true,(356259/1000000)⟩, ⟨areaIndex (2,3,4),true,(38547/125000)⟩,
   ⟨areaIndex (1,3,4),true,(83043/250000)⟩, ⟨areaIndex (0,4,5),true,(144279/500000)⟩, ⟨areaIndex (0,3,5),true,(360789/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(147221/500000)⟩, ⟨areaIndex (2,4,8),true,(2122/15625)⟩, ⟨areaIndex (1,4,8),true,(15211/125000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(643741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[447, 20, 485, 16, 482, 11, 456],⟨areaIndex (4,7,8),true,(97521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[446, 452, 19, 483, 33, 8, 35],⟨areaIndex (1,3,8),true,(185797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[447, 453, 20, 484, 12, 8, 35],⟨areaIndex (2,3,8),true,(345177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[448, 454, 21, 485, 19, 466, 18],⟨areaIndex (2,7,8),true,(1602/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[449, 455, 22, 486, 489, 54, 28],⟨areaIndex (3,7,8),true,(122449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[47, 453, 485, 45, 500, 44, 478],⟨areaIndex (1,2,7),true,(46643/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[49, 1, 52, 476, 479, 471, 31],⟨areaIndex (2,7,9),true,(121103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 455, 476, 53, 14, 463, 462],⟨areaIndex (3,4,7),true,(120439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 471, 28, 503, 40, 30],⟨areaIndex (0,1,7),true,(13371/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[9, 1, 472, 29, 12, 18, 17],⟨areaIndex (0,5,7),true,(298993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[10, 2, 473, 30, 49, 8, 22],⟨areaIndex (1,7,8),true,(139113/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(139113/1000000)⟩, ⟨areaIndex (0,5,7),true,(298993/1000000)⟩, ⟨areaIndex (0,1,7),true,(13371/100000)⟩,
   ⟨areaIndex (3,4,7),true,(120439/1000000)⟩, ⟨areaIndex (2,7,9),true,(121103/1000000)⟩, ⟨areaIndex (1,2,7),true,(46643/500000)⟩,
   ⟨areaIndex (3,7,8),true,(122449/1000000)⟩, ⟨areaIndex (2,7,8),true,(1602/15625)⟩, ⟨areaIndex (2,3,8),true,(345177/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(185797/500000)⟩, ⟨areaIndex (4,7,8),true,(97521/1000000)⟩, ⟨areaIndex (2,3,4),false,(643741/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 3, 474, 31, 422, 469],⟨areaIndex (3,5,7),false,(78561/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 4, 475, 32, 13, 14],⟨areaIndex (4,5,7),false,(16647/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[424, 466, 30, 10, 491, 454],⟨areaIndex (1,3,8),false,(739969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,9, true⟩,[15, 465, 31, 25, 487, 453, 452],⟨areaIndex (1,8,9),false,(162123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[19, 465, 8, 478, 51, 497, 45],⟨areaIndex (0,7,8),true,(139021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 465, 11, 469, 494, 37, 10],⟨areaIndex (1,2,8),true,(5957/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 466, 12, 470, 50, 32],⟨areaIndex (2,5,8),true,(6373/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 467, 17, 469, 507, 21, 34],⟨areaIndex (0,2,8),true,(89809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[6, 468, 18, 470, 27, 9],⟨areaIndex (0,5,8),true,(4103/40000)⟩⟩, .regular ⟨.polynomial 22,[9, 469],⟨areaIndex (1,3,5),true,(738963/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 470],⟨areaIndex (2,3,5),true,(351189/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 507, 492],⟨areaIndex (0,1,3),true,(31971/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(31971/100000)⟩, ⟨areaIndex (2,3,5),true,(351189/500000)⟩, ⟨areaIndex (1,3,5),true,(738963/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4103/40000)⟩, ⟨areaIndex (0,2,8),true,(89809/500000)⟩, ⟨areaIndex (2,5,8),true,(6373/50000)⟩,
   ⟨areaIndex (1,2,8),true,(5957/62500)⟩, ⟨areaIndex (0,7,8),true,(139021/1000000)⟩, ⟨areaIndex (1,8,9),false,(162123/200000)⟩,
   ⟨areaIndex (1,3,8),false,(739969/1000000)⟩, ⟨areaIndex (4,5,7),false,(16647/31250)⟩, ⟨areaIndex (3,5,7),false,(78561/125000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 42,[505, 3, 474],⟨areaIndex (0,4,5),true,(11543/40000)⟩⟩, .regular ⟨.polynomial 25,[8, 504, 472],⟨areaIndex (0,8,9),true,(325021/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[45, 488, 17],⟨areaIndex (2,3,4),true,(154189/500000)⟩⟩, .regular ⟨.polynomial 27,[37, 8, 477],⟨areaIndex (2,4,5),true,(89067/250000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 20, 475],⟨areaIndex (2,8,9),true,(316631/1000000)⟩⟩, .regular ⟨.polynomial 29,[481, 23, 477],⟨areaIndex (3,5,7),true,(308449/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[480, 28, 478],⟨areaIndex (4,5,7),true,(283521/1000000)⟩⟩, .regular ⟨.polynomial 31,[525, 8, 33, 508, 477],⟨areaIndex (1,2,5),true,(5233/50000)⟩⟩,
   .regular ⟨.polynomial 32,[509, 2, 501, 9, 472],⟨areaIndex (2,3,7),true,(4747/50000)⟩⟩, .regular ⟨.polynomial 33,[521, 490, 8, 6, 33],⟨areaIndex (0,3,4),true,(86817/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 482, 23, 484, 20],⟨areaIndex (0,5,8),true,(51289/500000)⟩⟩, .regular ⟨.polynomial 4,[12, 483, 49, 487, 22],⟨areaIndex (2,5,8),true,(127461/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127461/1000000)⟩, ⟨areaIndex (0,5,8),true,(51289/500000)⟩, ⟨areaIndex (0,3,4),true,(86817/500000)⟩,
   ⟨areaIndex (2,3,7),true,(4747/50000)⟩, ⟨areaIndex (1,2,5),true,(5233/50000)⟩, ⟨areaIndex (4,5,7),true,(283521/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(308449/1000000)⟩, ⟨areaIndex (2,8,9),true,(316631/1000000)⟩, ⟨areaIndex (2,4,5),true,(89067/250000)⟩,
   ⟨areaIndex (2,3,4),true,(154189/500000)⟩, ⟨areaIndex (0,8,9),true,(325021/1000000)⟩, ⟨areaIndex (0,4,5),true,(11543/40000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 34,[38, 505, 50, 12, 25, 513, 476],⟨areaIndex (0,2,7),true,(53261/500000)⟩⟩, .regular ⟨.polynomial 6,[9, 506, 6, 514, 499, 15, 478],⟨areaIndex (2,5,7),true,(31801/200000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 2, 493, 40, 519, 15, 38],⟨areaIndex (0,3,8),true,(82623/500000)⟩⟩, .regular ⟨.polynomial 36,[516, 8, 17, 501, 7, 30, 449],⟨areaIndex (1,4,7),true,(59369/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 490, 18, 521, 531, 495, 485],⟨areaIndex (1,4,8),true,(121691/1000000)⟩⟩, .regular ⟨.polynomial 37,[50, 491, 18, 522, 43, 496, 486],⟨areaIndex (2,4,8),true,(135819/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 526, 9],⟨areaIndex (0,2,3),true,(147231/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 8, 495],⟨areaIndex (0,3,5),true,(45103/125000)⟩⟩,
   .regular ⟨.polynomial 47,[525, 9, 494],⟨areaIndex (0,4,5),true,(144289/500000)⟩⟩, .regular ⟨.polynomial 16,[514, 5, 36],⟨areaIndex (1,3,4),true,(332177/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 508, 37],⟨areaIndex (2,3,4),true,(308379/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 11, 497],⟨areaIndex (2,4,5),true,(8907/25000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(8907/25000)⟩, ⟨areaIndex (2,3,4),true,(308379/1000000)⟩, ⟨areaIndex (1,3,4),true,(332177/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(144289/500000)⟩, ⟨areaIndex (0,3,5),true,(45103/125000)⟩, ⟨areaIndex (0,2,3),true,(147231/500000)⟩,
   ⟨areaIndex (2,4,8),true,(135819/1000000)⟩, ⟨areaIndex (1,4,8),true,(121691/1000000)⟩, ⟨areaIndex (1,4,7),true,(59369/500000)⟩,
   ⟨areaIndex (0,3,8),true,(82623/500000)⟩, ⟨areaIndex (2,5,7),true,(31801/200000)⟩, ⟨areaIndex (0,2,7),true,(53261/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 19,[0],⟨areaIndex (2,4,9),false,(16093/25000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(144289/500000)⟩⟩,
   .regular ⟨.polynomial 21,[27],⟨areaIndex (3,4,5),false,(148811/500000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(691621/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,3,4),false,(16093/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[499, 20, 537, 16, 534, 11, 508],⟨areaIndex (4,7,8),true,(48761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[498, 504, 19, 535, 30, 8, 32],⟨areaIndex (1,3,8),true,(371609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[499, 505, 20, 536, 18, 517, 17],⟨areaIndex (2,7,8),true,(25633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[500, 506, 21, 537, 540, 47, 26],⟨areaIndex (3,7,8),true,(122451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[42, 0, 45, 526, 529, 521, 28],⟨areaIndex (2,7,9),true,(60553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[42, 505, 526, 46, 12, 513, 512],⟨areaIndex (3,4,7),true,(3011/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[6, 0, 521, 26, 9, 15, 14],⟨areaIndex (0,5,7),true,(59803/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(59803/200000)⟩, ⟨areaIndex (3,4,7),true,(3011/25000)⟩, ⟨areaIndex (2,7,9),true,(60553/500000)⟩,
   ⟨areaIndex (3,7,8),true,(122451/1000000)⟩, ⟨areaIndex (2,7,8),true,(25633/250000)⟩, ⟨areaIndex (1,3,8),true,(371609/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48761/500000)⟩, ⟨areaIndex (2,3,4),false,(16093/25000)⟩, ⟨areaIndex (2,4,5),false,(691621/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(148811/500000)⟩, ⟨areaIndex (0,2,5),true,(144289/500000)⟩, ⟨areaIndex (2,4,9),false,(16093/25000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 1, 522, 27, 42, 5, 19],⟨areaIndex (1,7,8),true,(139119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 2, 523, 28, 471, 518],⟨areaIndex (3,5,7),false,(628477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 3, 524, 29, 10, 11],⟨areaIndex (4,5,7),false,(106539/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[11, 513, 27, 21, 548, 506, 505],⟨areaIndex (0,8,9),false,(749283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[15, 513, 6, 526, 44, 545, 38],⟨areaIndex (0,7,8),true,(69517/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 513, 8, 517, 542, 33, 58],⟨areaIndex (1,2,8),true,(47657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[3, 514, 12, 516, 21, 6],⟨areaIndex (0,5,8),true,(12823/125000)⟩⟩, .regular ⟨.polynomial 22,[6, 515],⟨areaIndex (1,3,5),true,(738969/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 516],⟨areaIndex (2,3,5),true,(351191/500000)⟩⟩, .regular ⟨.polynomial 42,[550, 2, 519],⟨areaIndex (0,4,5),true,(36073/125000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 549, 517],⟨areaIndex (0,8,9),true,(162517/500000)⟩⟩, .regular ⟨.polynomial 26,[38, 533, 12],⟨areaIndex (2,3,4),true,(15419/50000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15419/50000)⟩, ⟨areaIndex (0,8,9),true,(162517/500000)⟩, ⟨areaIndex (0,4,5),true,(36073/125000)⟩,
   ⟨areaIndex (2,3,5),true,(351191/500000)⟩, ⟨areaIndex (1,3,5),true,(738969/1000000)⟩, ⟨areaIndex (0,5,8),true,(12823/125000)⟩,
   ⟨areaIndex (1,2,8),true,(47657/500000)⟩, ⟨areaIndex (0,7,8),true,(69517/500000)⟩, ⟨areaIndex (0,8,9),false,(749283/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(106539/200000)⟩, ⟨areaIndex (3,5,7),false,(628477/1000000)⟩, ⟨areaIndex (1,7,8),true,(139119/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 29,[524, 15, 520],⟨areaIndex (3,5,7),true,(308451/1000000)⟩⟩, .regular ⟨.polynomial 33,[561, 530, 3, 1, 21],⟨areaIndex (0,3,4),true,(173639/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 522, 14, 524, 11],⟨areaIndex (0,5,8),true,(20517/200000)⟩⟩, .regular ⟨.polynomial 4,[6, 523, 37, 527, 13],⟨areaIndex (2,5,8),true,(25493/200000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 0, 531, 26, 557, 7, 24],⟨areaIndex (0,3,8),true,(41313/250000)⟩⟩, .regular ⟨.polynomial 37,[34, 527, 8, 558, 27, 532, 522],⟨areaIndex (2,4,8),true,(8489/62500)⟩⟩,
   .regular ⟨.polynomial 14,[1, 3, 530],⟨areaIndex (0,3,5),true,(360837/1000000)⟩⟩, .regular ⟨.polynomial 47,[560, 4, 529],⟨areaIndex (0,4,5),true,(57717/200000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 4, 530],⟨areaIndex (2,4,5),true,(356289/1000000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (0,2,5),true,(57717/200000)⟩⟩,
   .regular ⟨.polynomial 21,[13],⟨areaIndex (3,4,5),false,(148809/500000)⟩⟩, .regular ⟨.polynomial 41,[11],⟨areaIndex (2,4,5),false,(34581/50000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(34581/50000)⟩, ⟨areaIndex (3,4,5),false,(148809/500000)⟩, ⟨areaIndex (0,2,5),true,(57717/200000)⟩,
   ⟨areaIndex (2,4,5),true,(356289/1000000)⟩, ⟨areaIndex (0,4,5),true,(57717/200000)⟩, ⟨areaIndex (0,3,5),true,(360837/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(8489/62500)⟩, ⟨areaIndex (0,3,8),true,(41313/250000)⟩, ⟨areaIndex (2,5,8),true,(25493/200000)⟩,
   ⟨areaIndex (0,5,8),true,(20517/200000)⟩, ⟨areaIndex (0,3,4),true,(173639/1000000)⟩, ⟨areaIndex (3,5,7),true,(308451/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 41,[3],⟨areaIndex (2,3,4),false,(643711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[21, 532, 564, 20, 579, 19, 557],⟨areaIndex (1,2,7),true,(93287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 27, 548, 53, 4, 7, 6],⟨areaIndex (0,5,7),true,(299023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[2, 28, 549, 54, 3, 4],⟨areaIndex (4,5,7),false,(532691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[0, 536, 34, 538, 8, 1],⟨areaIndex (0,5,8),true,(102587/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(102587/1000000)⟩, ⟨areaIndex (4,5,7),false,(532691/1000000)⟩, ⟨areaIndex (0,5,7),true,(299023/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93287/1000000)⟩, ⟨areaIndex (2,3,4),false,(643711/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(57717/200000)⟩, ⟨areaIndex (0,3,5),true,(360837/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(57717/200000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(102587/1000000)⟩, ⟨areaIndex (0,8,9),true,(162517/500000)⟩, ⟨areaIndex (1,2,7),true,(93287/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(738969/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(308451/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmpmStage0
