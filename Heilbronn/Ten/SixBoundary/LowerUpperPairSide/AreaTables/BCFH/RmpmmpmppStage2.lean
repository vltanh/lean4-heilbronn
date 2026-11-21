module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmpmpp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmppStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(651471/1000000)), ((21139/200000),(201211/500000)), ((584171/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((584171/1000000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(147767/200000)), ((212863/1000000),(538137/1000000)), ((31419/125000),(365773/500000)), ((474003/1000000),(441813/500000)), ((37083/50000),(1)), ((119863/1000000),(404421/1000000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(652080019991/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(945672097/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(187410055519/200000000000)⟩, ⟨areaIndex (1,4,9),false,(209238357803/250000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(298057114071/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(876739489233/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(2501436201/4000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(142915517401/200000000000)⟩, ⟨areaIndex (0,1,2),false,(252732311211/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(110150980689/1000000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(201942885929/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (652080019991/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945672097/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (187410055519/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (209238357803/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (298057114071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (876739489233/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (2501436201/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (142915517401/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (252732311211/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (110150980689/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (201942885929/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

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

def relation13 : Relation := .six 0 9 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 0 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 7 0 3 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 8 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 1 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 8 0 4 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 7 0 1 2 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 2 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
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

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,4,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 0 1 4 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 2 5 1 3 4 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 1 3 4 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 7 9 0 1 2 4

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,3,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 3 5 2 4 7 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,7,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,4,5,8)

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

def relation67 : Relation := .fan (0,2,3) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,4,7) 8

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (3,5,9) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 0 4 1 2 5 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,2,3,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,2,4,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,2,4,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,7,8,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def terms75 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hbox hs,
   clause36_holds S hbox hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   clause66_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   clause75_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 61, 47],⟨areaIndex (0,1,8),false,(264289/500000)⟩⟩, .regular ⟨.polynomial 1,[18, 62, 42],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 63, 27],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 50, 30],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[79, 64, 77, 71, 21],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[74, 62, 72, 67, 16],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[81, 46, 75, 58, 15],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[52, 44, 50, 49, 9],⟨areaIndex (2,4,9),true,(25797/250000)⟩⟩,
   .regular ⟨.polynomial 8,[77, 55, 69, 64, 29],⟨areaIndex (2,4,8),true,(15829/125000)⟩⟩, .regular ⟨.polynomial 9,[64, 38, 59, 47, 11],⟨areaIndex (1,5,8),true,(189637/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 39, 48, 43, 12],⟨areaIndex (4,5,8),true,(95687/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 86, 49, 84, 2, 83, 12],⟨areaIndex (0,1,8),true,(447/4000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(447/4000)⟩, ⟨areaIndex (4,5,8),true,(95687/1000000)⟩, ⟨areaIndex (1,5,8),true,(189637/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(15829/125000)⟩, ⟨areaIndex (2,4,9),true,(25797/250000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩, ⟨areaIndex (1,5,8),false,(695577/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (0,1,8),false,(264289/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 80, 43, 87, 59, 82, 29],⟨areaIndex (1,3,8),true,(51999/500000)⟩⟩, .regular ⟨.polynomial 13,[39, 6, 49, 73, 4, 70, 10],⟨areaIndex (2,4,7),true,(61293/500000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 88, 71, 64, 73, 63, 20],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 15,[54, 2, 51, 65, 53, 64, 25],⟨areaIndex (5,7,8),true,(132539/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[82, 62, 46, 87, 76, 65, 29],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 17,[87, 64, 62, 5, 83, 70, 34],⟨areaIndex (1,3,8),true,(29183/200000)⟩⟩,
   .regular ⟨.polynomial 18,[68, 54, 47, 72, 0, 57, 14],⟨areaIndex (2,3,7),true,(56487/500000)⟩⟩, .regular ⟨.polynomial 19,[81, 53, 76, 10, 79, 55, 17],⟨areaIndex (4,7,9),true,(73511/500000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 52, 89, 69, 93, 1, 29],⟨areaIndex (0,3,7),true,(134957/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 79, 81, 57, 14, 47, 38],⟨areaIndex (7,8,9),true,(2939/31250)⟩⟩,
   .regular ⟨.polynomial 22,[67, 6, 55, 58, 66, 48, 23],⟨areaIndex (3,7,8),true,(50413/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 84, 70],⟨areaIndex (0,1,4),true,(1191/4000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(1191/4000)⟩, ⟨areaIndex (3,7,8),true,(50413/500000)⟩, ⟨areaIndex (7,8,9),true,(2939/31250)⟩,
   ⟨areaIndex (0,3,7),true,(134957/1000000)⟩, ⟨areaIndex (4,7,9),true,(73511/500000)⟩, ⟨areaIndex (2,3,7),true,(56487/500000)⟩,
   ⟨areaIndex (1,3,8),true,(29183/200000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩, ⟨areaIndex (5,7,8),true,(132539/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (2,4,7),true,(61293/500000)⟩, ⟨areaIndex (1,3,8),true,(51999/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 82, 60],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 25,[4, 82, 53],⟨areaIndex (0,3,9),true,(320957/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 83, 50],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 27,[81, 76, 8],⟨areaIndex (1,2,3),true,(149487/500000)⟩⟩,
   .regular ⟨.polynomial 28,[82, 11, 14],⟨areaIndex (1,2,4),true,(341533/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 75, 9],⟨areaIndex (1,4,9),true,(365969/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[31, 16, 69],⟨areaIndex (4,5,7),false,(665991/1000000)⟩⟩, .regular ⟨.polynomial 31,[70, 67, 15],⟨areaIndex (2,5,8),true,(318539/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[61, 9, 16],⟨areaIndex (3,5,7),true,(65273/200000)⟩⟩, .regular ⟨.polynomial 33,[22, 59, 17],⟨areaIndex (4,5,7),true,(160613/500000)⟩⟩,
   .regular ⟨.polynomial 34,[100],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 35,[72],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(160613/500000)⟩,
   ⟨areaIndex (3,5,7),true,(65273/200000)⟩, ⟨areaIndex (2,5,8),true,(318539/1000000)⟩, ⟨areaIndex (4,5,7),false,(665991/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(365969/1000000)⟩, ⟨areaIndex (1,2,4),true,(341533/1000000)⟩, ⟨areaIndex (1,2,3),true,(149487/500000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,9),true,(320957/1000000)⟩, ⟨areaIndex (0,2,8),true,(72203/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[69],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 37 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [10, 37] ⟨areaIndex (0,2,5),true,(118039/1000000)⟩,
   .regular ⟨.polynomial 38,[10],⟨areaIndex (1,2,5),true,(149487/500000)⟩⟩, .regular ⟨.polynomial 39,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[61, 87, 101, 28, 115, 57],⟨areaIndex (0,2,8),false,(128001/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[62, 88, 102, 29, 61, 53],⟨areaIndex (0,5,8),false,(620041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[63, 89, 103, 30, 37, 53],⟨areaIndex (0,8,9),false,(127537/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[64, 90, 104, 31, 65, 52],⟨areaIndex (1,2,8),false,(63971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[65, 91, 105, 32, 116, 49],⟨areaIndex (1,5,8),false,(128001/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,9, true⟩,[66, 92, 106, 33, 64, 49],⟨areaIndex (1,8,9),false,(700489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[67, 93, 107, 34, 115, 17],⟨areaIndex (2,4,8),true,(134771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[68, 94, 108, 35, 9, 8, 48],⟨areaIndex (2,5,8),false,(149459/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(149459/250000)⟩, ⟨areaIndex (2,4,8),true,(134771/1000000)⟩, ⟨areaIndex (1,8,9),false,(700489/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(128001/200000)⟩, ⟨areaIndex (1,2,8),false,(63971/100000)⟩, ⟨areaIndex (0,8,9),false,(127537/200000)⟩,
   ⟨areaIndex (0,5,8),false,(620041/1000000)⟩, ⟨areaIndex (0,2,8),false,(128001/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(149487/500000)⟩, ⟨areaIndex (0,2,5),true,(118039/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[69, 95, 109, 36, 22, 96, 78],⟨areaIndex (3,8,9),true,(47/320)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[70, 96, 110, 37, 109, 19],⟨areaIndex (4,8,9),true,(137951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[9, 86, 108, 44, 116, 95, 81],⟨areaIndex (3,4,7),true,(61861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[10, 87, 109, 45, 25, 94, 2],⟨areaIndex (3,7,9),true,(134779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[11, 88, 110, 46, 112, 44, 2],⟨areaIndex (4,7,9),true,(3041/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[68, 84, 114, 117, 124, 102, 36],⟨areaIndex (1,7,8),true,(4907/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[65, 1, 111, 116, 65],⟨areaIndex (0,4,7),false,(592513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[12, 33, 112, 113, 130, 108, 107],⟨areaIndex (1,2,7),true,(60063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[66, 37, 105, 0, 32, 125, 122],⟨areaIndex (0,4,7),true,(5276/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[67, 38, 106, 1, 45, 32, 121],⟨areaIndex (0,7,8),true,(30573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[64, 6, 104, 107, 130, 123, 31],⟨areaIndex (0,5,7),true,(18537/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[65, 7, 105, 108, 106, 90, 9],⟨areaIndex (4,7,8),true,(49469/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49469/500000)⟩, ⟨areaIndex (0,5,7),true,(18537/125000)⟩, ⟨areaIndex (0,7,8),true,(30573/250000)⟩,
   ⟨areaIndex (0,4,7),true,(5276/15625)⟩, ⟨areaIndex (1,2,7),true,(60063/500000)⟩, ⟨areaIndex (0,4,7),false,(592513/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4907/50000)⟩, ⟨areaIndex (4,7,9),true,(3041/15625)⟩, ⟨areaIndex (3,7,9),true,(134779/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(61861/500000)⟩, ⟨areaIndex (4,8,9),true,(137951/1000000)⟩, ⟨areaIndex (3,8,9),true,(47/320)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[65, 49, 50, 107, 32, 105, 104],⟨areaIndex (2,3,8),true,(198739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[66, 50, 51, 108, 110, 10, 28],⟨areaIndex (3,7,8),true,(62113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[22, 91, 30, 1, 24, 127],⟨areaIndex (0,5,8),true,(13761/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[23, 92, 31, 2, 24, 113],⟨areaIndex (1,5,8),true,(15219/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[24, 93, 32, 3, 106, 97],⟨areaIndex (4,5,8),true,(103821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[66, 31, 104, 51, 140, 41, 137],⟨areaIndex (0,1,7),true,(114599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[67, 1, 34, 19, 141, 42, 138],⟨areaIndex (0,1,8),true,(83491/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 51, 103, 106, 111, 6],⟨areaIndex (2,3,7),true,(1111/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 52, 104, 107, 110, 21],⟨areaIndex (2,4,7),true,(32231/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[38, 53, 9, 4, 114, 113, 1],⟨areaIndex (2,3,8),true,(207117/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[106, 10],⟨areaIndex (0,2,4),true,(174697/250000)⟩⟩, .regular ⟨.polynomial 41,[11, 49],⟨areaIndex (0,4,9),true,(174959/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(174959/250000)⟩, ⟨areaIndex (0,2,4),true,(174697/250000)⟩, ⟨areaIndex (2,3,8),true,(207117/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(32231/250000)⟩, ⟨areaIndex (2,3,7),true,(1111/8000)⟩, ⟨areaIndex (0,1,8),true,(83491/500000)⟩,
   ⟨areaIndex (0,1,7),true,(114599/1000000)⟩, ⟨areaIndex (4,5,8),true,(103821/1000000)⟩, ⟨areaIndex (1,5,8),true,(15219/62500)⟩,
   ⟨areaIndex (0,5,8),true,(13761/125000)⟩, ⟨areaIndex (3,7,8),true,(62113/500000)⟩, ⟨areaIndex (2,3,8),true,(198739/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[108, 10],⟨areaIndex (2,3,5),true,(181019/250000)⟩⟩, .regular ⟨.polynomial 42,[33, 109],⟨areaIndex (3,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 43,[110, 14],⟨areaIndex (2,4,5),true,(174697/250000)⟩⟩, .regular ⟨.polynomial 0,[8, 136, 122],⟨areaIndex (0,1,4),true,(176491/500000)⟩⟩,
   .regular ⟨.polynomial 44,[140, 13, 105],⟨areaIndex (0,3,5),true,(37011/125000)⟩⟩, .regular ⟨.polynomial 45,[18, 134, 101],⟨areaIndex (0,5,9),true,(41787/125000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 61, 9],⟨areaIndex (1,2,4),true,(374997/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 25, 115],⟨areaIndex (1,2,8),true,(155633/500000)⟩⟩,
   .regular ⟨.polynomial 48,[63, 126, 27],⟨areaIndex (1,4,9),true,(413571/1000000)⟩⟩, .regular ⟨.polynomial 49,[110, 19, 65],⟨areaIndex (3,5,7),true,(69953/200000)⟩⟩,
   .regular ⟨.polynomial 50,[157, 148, 6, 152, 99],⟨areaIndex (0,1,3),true,(191147/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 140, 76, 26, 94],⟨areaIndex (0,2,7),true,(27507/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(27507/250000)⟩, ⟨areaIndex (0,1,3),true,(191147/1000000)⟩, ⟨areaIndex (3,5,7),true,(69953/200000)⟩,
   ⟨areaIndex (1,4,9),true,(413571/1000000)⟩, ⟨areaIndex (1,2,8),true,(155633/500000)⟩, ⟨areaIndex (1,2,4),true,(374997/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(41787/125000)⟩, ⟨areaIndex (0,3,5),true,(37011/125000)⟩, ⟨areaIndex (0,1,4),true,(176491/500000)⟩,
   ⟨areaIndex (2,4,5),true,(174697/250000)⟩, ⟨areaIndex (3,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(181019/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[159, 76, 13, 136, 93],⟨areaIndex (0,2,9),true,(96127/1000000)⟩⟩, .regular ⟨.polynomial 7,[130, 122, 128, 10, 45],⟨areaIndex (2,4,9),true,(54039/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 122, 16, 125, 38],⟨areaIndex (2,3,7),true,(144857/1000000)⟩⟩, .regular ⟨.polynomial 8,[16, 134, 148, 8, 108],⟨areaIndex (2,4,8),true,(139749/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 118, 154, 7, 99],⟨areaIndex (1,3,4),true,(84199/500000)⟩⟩, .regular ⟨.polynomial 53,[150, 36, 17, 29, 34],⟨areaIndex (4,8,9),true,(73703/500000)⟩⟩,
   .regular ⟨.polynomial 54,[162, 17, 13, 51, 97],⟨areaIndex (0,2,5),true,(4919/31250)⟩⟩, .regular ⟨.polynomial 55,[0, 120, 14, 59, 51],⟨areaIndex (0,5,8),true,(60063/500000)⟩⟩,
   .regular ⟨.polynomial 56,[53, 10, 142, 131, 52],⟨areaIndex (1,5,7),true,(35487/200000)⟩⟩, .regular ⟨.polynomial 10,[18, 122, 61, 126, 53],⟨areaIndex (4,5,8),true,(13039/125000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 9, 130, 22, 6, 151, 51],⟨areaIndex (2,4,7),true,(137359/1000000)⟩⟩, .regular ⟨.polynomial 14,[119, 12, 152, 145, 17, 144, 101],⟨areaIndex (0,5,7),true,(74743/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(74743/500000)⟩, ⟨areaIndex (2,4,7),true,(137359/1000000)⟩, ⟨areaIndex (4,5,8),true,(13039/125000)⟩,
   ⟨areaIndex (1,5,7),true,(35487/200000)⟩, ⟨areaIndex (0,5,8),true,(60063/500000)⟩, ⟨areaIndex (0,2,5),true,(4919/31250)⟩,
   ⟨areaIndex (4,8,9),true,(73703/500000)⟩, ⟨areaIndex (1,3,4),true,(84199/500000)⟩, ⟨areaIndex (2,4,8),true,(139749/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(144857/1000000)⟩, ⟨areaIndex (2,4,9),true,(54039/500000)⟩, ⟨areaIndex (0,2,9),true,(96127/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 15,[135, 78, 132, 146, 64, 145, 106],⟨areaIndex (5,7,8),true,(28691/200000)⟩⟩, .regular ⟨.polynomial 57,[21, 65, 144, 6, 158, 58, 98],⟨areaIndex (0,1,8),true,(175687/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 137, 47, 59, 147, 23, 58],⟨areaIndex (1,4,7),true,(1297/10000)⟩⟩, .regular ⟨.polynomial 59,[10, 67, 130, 60, 146, 26, 100],⟨areaIndex (1,3,8),true,(168771/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[175, 49, 29, 149, 24, 13, 109],⟨areaIndex (0,3,7),true,(16449/100000)⟩⟩, .regular ⟨.polynomial 21,[15, 43, 29, 137, 16, 41, 118],⟨areaIndex (7,8,9),true,(12451/125000)⟩⟩,
   .regular ⟨.polynomial 60,[177, 49, 23, 159, 26, 137, 119],⟨areaIndex (1,7,9),true,(97327/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 164, 150],⟨areaIndex (0,1,4),true,(361687/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 46, 140],⟨areaIndex (0,2,8),true,(8133/25000)⟩⟩, .regular ⟨.polynomial 61,[169, 13, 134],⟨areaIndex (0,3,5),true,(153063/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 163, 54],⟨areaIndex (0,3,9),true,(392269/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 164, 131],⟨areaIndex (0,5,9),true,(167743/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(167743/500000)⟩, ⟨areaIndex (0,3,9),true,(392269/1000000)⟩, ⟨areaIndex (0,3,5),true,(153063/500000)⟩,
   ⟨areaIndex (0,2,8),true,(8133/25000)⟩, ⟨areaIndex (0,1,4),true,(361687/1000000)⟩, ⟨areaIndex (1,7,9),true,(97327/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(12451/125000)⟩, ⟨areaIndex (0,3,7),true,(16449/100000)⟩, ⟨areaIndex (1,3,8),true,(168771/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(1297/10000)⟩, ⟨areaIndex (0,1,8),true,(175687/1000000)⟩, ⟨areaIndex (5,7,8),true,(28691/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[52, 157, 21],⟨areaIndex (1,2,3),true,(357983/1000000)⟩⟩, .regular ⟨.polynomial 28,[53, 10, 14],⟨areaIndex (1,2,4),true,(77437/200000)⟩⟩,
   .regular ⟨.polynomial 62,[159, 7, 58],⟨areaIndex (1,3,9),true,(162553/500000)⟩⟩, .regular ⟨.polynomial 30,[112, 16, 150],⟨areaIndex (4,5,7),false,(325609/500000)⟩⟩,
   .regular ⟨.polynomial 31,[151, 148, 15],⟨areaIndex (2,5,8),true,(65891/200000)⟩⟩, .regular ⟨.polynomial 32,[142, 51, 16],⟨areaIndex (3,5,7),true,(360681/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 54, 17],⟨areaIndex (4,5,7),true,(69341/200000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(357983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[137, 163, 177, 18, 45, 6],⟨areaIndex (2,4,8),true,(28267/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[138, 164, 178, 19, 26, 1, 118],⟨areaIndex (2,5,8),false,(73129/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[139, 165, 179, 20, 11, 7, 148],⟨areaIndex (3,8,9),true,(40539/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[136, 2, 180, 14, 34, 130],⟨areaIndex (0,8,9),false,(127209/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(127209/200000)⟩, ⟨areaIndex (3,8,9),true,(40539/250000)⟩, ⟨areaIndex (2,5,8),false,(73129/125000)⟩,
   ⟨areaIndex (2,4,8),true,(28267/200000)⟩, ⟨areaIndex (1,2,5),true,(357983/1000000)⟩, ⟨areaIndex (4,5,7),true,(69341/200000)⟩,
   ⟨areaIndex (3,5,7),true,(360681/1000000)⟩, ⟨areaIndex (2,5,8),true,(65891/200000)⟩, ⟨areaIndex (4,5,7),false,(325609/500000)⟩,
   ⟨areaIndex (1,3,9),true,(162553/500000)⟩, ⟨areaIndex (1,2,4),true,(77437/200000)⟩, ⟨areaIndex (1,2,3),true,(357983/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[79, 156, 62, 36, 186, 165, 151],⟨areaIndex (3,4,7),true,(24977/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[80, 157, 63, 37, 14, 164, 2],⟨areaIndex (3,7,9),true,(18547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[81, 158, 64, 38, 50, 36, 32],⟨areaIndex (4,7,9),true,(50207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[137, 152, 31, 187, 57, 172, 30],⟨areaIndex (1,7,8),true,(26051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[69, 64, 66, 185, 52, 1],⟨areaIndex (4,8,9),true,(7419/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[136, 2, 182, 68, 136],⟨areaIndex (0,4,7),false,(586309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 24, 183, 68, 201, 46, 178],⟨areaIndex (1,2,7),true,(124913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[137, 40, 176, 0, 23, 56, 193],⟨areaIndex (0,4,7),true,(352513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[138, 41, 177, 1, 30, 23, 192],⟨areaIndex (0,7,8),true,(141391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[135, 7, 26, 178, 201, 23, 21],⟨areaIndex (0,5,7),true,(77251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[136, 8, 27, 179, 177, 161, 5],⟨areaIndex (4,7,8),true,(25079/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[136, 37, 67, 178, 22, 176, 58],⟨areaIndex (2,3,8),true,(10533/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(10533/50000)⟩, ⟨areaIndex (4,7,8),true,(25079/250000)⟩, ⟨areaIndex (0,5,7),true,(77251/500000)⟩,
   ⟨areaIndex (0,7,8),true,(141391/1000000)⟩, ⟨areaIndex (0,4,7),true,(352513/1000000)⟩, ⟨areaIndex (1,2,7),true,(124913/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(586309/1000000)⟩, ⟨areaIndex (4,8,9),true,(7419/50000)⟩, ⟨areaIndex (1,7,8),true,(26051/250000)⟩,
   ⟨areaIndex (4,7,9),true,(50207/250000)⟩, ⟨areaIndex (3,7,9),true,(18547/125000)⟩, ⟨areaIndex (3,4,7),true,(24977/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[137, 38, 68, 179, 181, 11, 18],⟨areaIndex (3,7,8),true,(26009/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[93, 162, 20, 1, 42, 27],⟨areaIndex (0,5,8),true,(25467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[94, 163, 21, 2, 18, 184],⟨areaIndex (1,5,8),true,(256849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[95, 164, 22, 3, 60, 168],⟨areaIndex (4,5,8),true,(105431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[137, 21, 175, 41, 211, 32, 208],⟨areaIndex (0,1,7),true,(1896/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[138, 22, 176, 42, 97, 170],⟨areaIndex (3,5,7),false,(165047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[139, 2, 25, 21, 213, 34, 210],⟨areaIndex (0,1,8),true,(193411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[21, 42, 175, 178, 155, 97],⟨areaIndex (0,5,7),false,(627789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[22, 43, 176, 179, 67, 8],⟨areaIndex (2,3,7),true,(14859/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[29, 44, 10, 5, 186, 68, 0],⟨areaIndex (2,3,8),true,(216603/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[178, 11],⟨areaIndex (0,2,4),true,(350083/500000)⟩⟩, .regular ⟨.polynomial 41,[12, 41],⟨areaIndex (0,4,9),true,(353387/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(353387/500000)⟩, ⟨areaIndex (0,2,4),true,(350083/500000)⟩, ⟨areaIndex (2,3,8),true,(216603/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14859/100000)⟩, ⟨areaIndex (0,5,7),false,(627789/1000000)⟩, ⟨areaIndex (0,1,8),true,(193411/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(165047/250000)⟩, ⟨areaIndex (0,1,7),true,(1896/15625)⟩, ⟨areaIndex (4,5,8),true,(105431/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(256849/1000000)⟩, ⟨areaIndex (0,5,8),true,(25467/200000)⟩, ⟨areaIndex (3,7,8),true,(26009/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[180, 11],⟨areaIndex (2,3,5),true,(145979/200000)⟩⟩, .regular ⟨.polynomial 43,[181, 14],⟨areaIndex (2,4,5),true,(350083/500000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 207, 193],⟨areaIndex (0,1,4),true,(379411/1000000)⟩⟩, .regular ⟨.polynomial 44,[211, 13, 176],⟨areaIndex (0,3,5),true,(62667/200000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 205, 172],⟨areaIndex (0,5,9),true,(170251/500000)⟩⟩, .regular ⟨.polynomial 46,[22, 50, 54],⟨areaIndex (1,2,4),true,(97993/250000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 26, 186],⟨areaIndex (1,2,8),true,(322117/1000000)⟩⟩, .regular ⟨.polynomial 48,[52, 48, 28],⟨areaIndex (1,4,9),true,(85571/200000)⟩⟩,
   .regular ⟨.polynomial 49,[181, 19, 55],⟨areaIndex (3,5,7),true,(733/2000)⟩⟩, .regular ⟨.polynomial 5,[10, 210, 68, 25, 164],⟨areaIndex (0,2,7),true,(28121/250000)⟩⟩,
   .regular ⟨.polynomial 6,[229, 68, 11, 206, 163],⟨areaIndex (0,2,9),true,(96879/1000000)⟩⟩, .regular ⟨.polynomial 7,[200, 192, 198, 9, 115],⟨areaIndex (2,4,9),true,(108219/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(108219/1000000)⟩, ⟨areaIndex (0,2,9),true,(96879/1000000)⟩, ⟨areaIndex (0,2,7),true,(28121/250000)⟩,
   ⟨areaIndex (3,5,7),true,(733/2000)⟩, ⟨areaIndex (1,4,9),true,(85571/200000)⟩, ⟨areaIndex (1,2,8),true,(322117/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(97993/250000)⟩, ⟨areaIndex (0,5,9),true,(170251/500000)⟩, ⟨areaIndex (0,3,5),true,(62667/200000)⟩,
   ⟨areaIndex (0,1,4),true,(379411/1000000)⟩, ⟨areaIndex (2,4,5),true,(350083/500000)⟩, ⟨areaIndex (2,3,5),true,(145979/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 51,[11, 192, 14, 195, 38],⟨areaIndex (2,3,7),true,(7523/50000)⟩⟩, .regular ⟨.polynomial 8,[14, 204, 218, 7, 178],⟨areaIndex (2,4,8),true,(71069/500000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 188, 224, 6, 169],⟨areaIndex (1,3,4),true,(87859/500000)⟩⟩, .regular ⟨.polynomial 53,[220, 36, 15, 28, 33],⟨areaIndex (4,8,9),true,(76391/500000)⟩⟩,
   .regular ⟨.polynomial 54,[232, 15, 12, 44, 167],⟨areaIndex (0,2,5),true,(45459/250000)⟩⟩, .regular ⟨.polynomial 55,[0, 190, 13, 48, 121],⟨areaIndex (0,5,8),true,(132459/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[46, 9, 212, 201, 122],⟨areaIndex (1,5,7),true,(51699/250000)⟩⟩, .regular ⟨.polynomial 10,[17, 192, 50, 196, 123],⟨areaIndex (4,5,8),true,(105573/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[33, 9, 200, 20, 6, 221, 44],⟨areaIndex (2,4,7),true,(34851/250000)⟩⟩, .regular ⟨.polynomial 15,[204, 65, 201, 215, 52, 214, 175],⟨areaIndex (5,7,8),true,(7399/50000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 53, 213, 5, 227, 50, 167],⟨areaIndex (0,1,8),true,(198737/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 206, 46, 51, 216, 21, 127],⟨areaIndex (1,4,7),true,(1391/10000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(1391/10000)⟩, ⟨areaIndex (0,1,8),true,(198737/1000000)⟩, ⟨areaIndex (5,7,8),true,(7399/50000)⟩,
   ⟨areaIndex (2,4,7),true,(34851/250000)⟩, ⟨areaIndex (4,5,8),true,(105573/1000000)⟩, ⟨areaIndex (1,5,7),true,(51699/250000)⟩,
   ⟨areaIndex (0,5,8),true,(132459/1000000)⟩, ⟨areaIndex (0,2,5),true,(45459/250000)⟩, ⟨areaIndex (4,8,9),true,(76391/500000)⟩,
   ⟨areaIndex (1,3,4),true,(87859/500000)⟩, ⟨areaIndex (2,4,8),true,(71069/500000)⟩, ⟨areaIndex (2,3,7),true,(7523/50000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[9, 55, 199, 52, 215, 23, 169],⟨areaIndex (1,3,8),true,(180431/1000000)⟩⟩, .regular ⟨.polynomial 63,[4, 198, 38, 24, 205, 202, 31],⟨areaIndex (2,4,8),true,(71823/500000)⟩⟩,
   .regular ⟨.polynomial 20,[245, 49, 27, 219, 23, 13, 179],⟨areaIndex (0,3,7),true,(172469/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 42, 27, 207, 16, 40, 188],⟨areaIndex (7,8,9),true,(5147/50000)⟩⟩,
   .regular ⟨.polynomial 60,[247, 49, 22, 229, 25, 207, 189],⟨areaIndex (1,7,9),true,(102561/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 234, 220],⟨areaIndex (0,1,4),true,(384737/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 45, 210],⟨areaIndex (0,2,8),true,(111/320)⟩⟩, .regular ⟨.polynomial 61,[239, 13, 204],⟨areaIndex (0,3,5),true,(318459/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 233, 54],⟨areaIndex (0,3,9),true,(82769/200000)⟩⟩, .regular ⟨.polynomial 27,[50, 226, 20],⟨areaIndex (1,2,3),true,(368373/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[227, 5, 56],⟨areaIndex (1,3,9),true,(343937/1000000)⟩⟩, .regular ⟨.polynomial 30,[180, 14, 218],⟨areaIndex (4,5,7),false,(649173/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(649173/1000000)⟩, ⟨areaIndex (1,3,9),true,(343937/1000000)⟩, ⟨areaIndex (1,2,3),true,(368373/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(82769/200000)⟩, ⟨areaIndex (0,3,5),true,(318459/1000000)⟩, ⟨areaIndex (0,2,8),true,(111/320)⟩,
   ⟨areaIndex (0,1,4),true,(384737/1000000)⟩, ⟨areaIndex (1,7,9),true,(102561/1000000)⟩, ⟨areaIndex (7,8,9),true,(5147/50000)⟩,
   ⟨areaIndex (0,3,7),true,(172469/1000000)⟩, ⟨areaIndex (2,4,8),true,(71823/500000)⟩, ⟨areaIndex (1,3,8),true,(180431/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[219, 216, 14],⟨areaIndex (2,5,8),true,(16699/50000)⟩⟩, .regular ⟨.polynomial 32,[210, 48, 15],⟨areaIndex (3,5,7),true,(14841/40000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 51, 16],⟨areaIndex (4,5,7),true,(353869/1000000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(368373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[205, 231, 245, 17, 23, 0, 185],⟨areaIndex (2,5,8),false,(580501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[206, 232, 246, 18, 8, 6, 215],⟨areaIndex (3,8,9),true,(33483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[203, 16, 247, 11, 31, 197],⟨areaIndex (0,8,9),false,(316829/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[146, 223, 58, 33, 253, 232, 218],⟨areaIndex (3,4,7),true,(31411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[147, 224, 59, 34, 11, 231, 2],⟨areaIndex (3,7,9),true,(152701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[148, 225, 60, 35, 45, 33, 29],⟨areaIndex (4,7,9),true,(50757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[204, 219, 28, 254, 53, 239, 27],⟨areaIndex (1,7,8),true,(108019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[65, 60, 62, 252, 203, 51],⟨areaIndex (0,5,8),false,(309829/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(309829/500000)⟩, ⟨areaIndex (1,7,8),true,(108019/1000000)⟩, ⟨areaIndex (4,7,9),true,(50757/250000)⟩,
   ⟨areaIndex (3,7,9),true,(152701/1000000)⟩, ⟨areaIndex (3,4,7),true,(31411/250000)⟩, ⟨areaIndex (0,8,9),false,(316829/500000)⟩,
   ⟨areaIndex (3,8,9),true,(33483/200000)⟩, ⟨areaIndex (2,5,8),false,(580501/1000000)⟩, ⟨areaIndex (1,2,5),true,(368373/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(353869/1000000)⟩, ⟨areaIndex (3,5,7),true,(14841/40000)⟩, ⟨areaIndex (2,5,8),true,(16699/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[66, 61, 63, 253, 48, 2],⟨areaIndex (4,8,9),true,(153131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[204, 3, 250, 65, 204],⟨areaIndex (0,4,7),false,(584109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[7, 22, 251, 65, 269, 43, 246],⟨areaIndex (1,2,7),true,(63313/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[205, 38, 244, 0, 28, 20, 259],⟨areaIndex (0,7,8),true,(18743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[202, 7, 23, 245, 22, 262, 52],⟨areaIndex (0,4,7),true,(358451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[203, 8, 24, 246, 269, 21, 48],⟨areaIndex (0,5,7),true,(79273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[204, 9, 25, 247, 245, 229, 5],⟨areaIndex (4,7,8),true,(6309/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[204, 35, 64, 246, 248, 11, 17],⟨areaIndex (3,7,8),true,(412/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[160, 229, 19, 58, 39, 24],⟨areaIndex (0,5,8),true,(135909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[161, 230, 20, 59, 17, 251],⟨areaIndex (1,5,8),true,(130469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[162, 231, 21, 60, 56, 235],⟨areaIndex (4,5,8),true,(106037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[204, 20, 242, 38, 278, 29, 275],⟨areaIndex (0,1,7),true,(1934/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1934/15625)⟩, ⟨areaIndex (4,5,8),true,(106037/1000000)⟩, ⟨areaIndex (1,5,8),true,(130469/500000)⟩,
   ⟨areaIndex (0,5,8),true,(135909/1000000)⟩, ⟨areaIndex (3,7,8),true,(412/3125)⟩, ⟨areaIndex (4,7,8),true,(6309/62500)⟩,
   ⟨areaIndex (0,5,7),true,(79273/500000)⟩, ⟨areaIndex (0,4,7),true,(358451/1000000)⟩, ⟨areaIndex (0,7,8),true,(18743/125000)⟩,
   ⟨areaIndex (1,2,7),true,(63313/500000)⟩, ⟨areaIndex (0,4,7),false,(584109/1000000)⟩, ⟨areaIndex (4,8,9),true,(153131/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[205, 21, 243, 39, 164, 237],⟨areaIndex (3,5,7),false,(164521/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[206, 2, 24, 35, 280, 31, 277],⟨areaIndex (0,1,8),true,(101761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[21, 40, 242, 245, 222, 14],⟨areaIndex (0,5,7),false,(626571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[22, 41, 243, 246, 62, 65],⟨areaIndex (2,3,7),true,(30327/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[28, 42, 9, 5, 253, 63, 0],⟨areaIndex (2,3,8),true,(218929/1000000)⟩⟩, .regular ⟨.polynomial 40,[245, 10],⟨areaIndex (0,2,4),true,(350397/500000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 38],⟨areaIndex (0,4,9),true,(355367/500000)⟩⟩, .regular ⟨.polynomial 42,[247, 11],⟨areaIndex (2,3,5),true,(73169/100000)⟩⟩,
   .regular ⟨.polynomial 43,[248, 13],⟨areaIndex (2,4,5),true,(350397/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 274, 260],⟨areaIndex (0,1,4),true,(194761/500000)⟩⟩,
   .regular ⟨.polynomial 44,[278, 13, 243],⟨areaIndex (0,3,5),true,(321909/1000000)⟩⟩, .regular ⟨.polynomial 45,[17, 272, 239],⟨areaIndex (0,5,9),true,(172273/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(172273/500000)⟩, ⟨areaIndex (0,3,5),true,(321909/1000000)⟩, ⟨areaIndex (0,1,4),true,(194761/500000)⟩,
   ⟨areaIndex (2,4,5),true,(350397/500000)⟩, ⟨areaIndex (2,3,5),true,(73169/100000)⟩, ⟨areaIndex (0,4,9),true,(355367/500000)⟩,
   ⟨areaIndex (0,2,4),true,(350397/500000)⟩, ⟨areaIndex (2,3,8),true,(218929/1000000)⟩, ⟨areaIndex (2,3,7),true,(30327/200000)⟩,
   ⟨areaIndex (0,5,7),false,(626571/1000000)⟩, ⟨areaIndex (0,1,8),true,(101761/500000)⟩, ⟨areaIndex (3,5,7),false,(164521/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 46,[21, 48, 51],⟨areaIndex (1,2,4),true,(40513/100000)⟩⟩, .regular ⟨.polynomial 47,[22, 26, 253],⟨areaIndex (1,2,8),true,(65529/200000)⟩⟩,
   .regular ⟨.polynomial 48,[50, 45, 28],⟨areaIndex (1,4,9),true,(444689/1000000)⟩⟩, .regular ⟨.polynomial 49,[248, 19, 53],⟨areaIndex (3,5,7),true,(18641/50000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 277, 65, 23, 231],⟨areaIndex (0,2,7),true,(22701/200000)⟩⟩, .regular ⟨.polynomial 6,[296, 65, 11, 273, 230],⟨areaIndex (0,2,9),true,(96971/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[267, 259, 265, 9, 182],⟨areaIndex (2,4,9),true,(27071/250000)⟩⟩, .regular ⟨.polynomial 51,[11, 259, 14, 262, 38],⟨areaIndex (2,3,7),true,(30459/200000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 271, 285, 7, 245],⟨areaIndex (2,4,8),true,(35983/250000)⟩⟩, .regular ⟨.polynomial 52,[11, 255, 291, 6, 236],⟨areaIndex (1,3,4),true,(182123/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[287, 36, 15, 27, 32],⟨areaIndex (4,8,9),true,(9697/62500)⟩⟩, .regular ⟨.polynomial 54,[299, 15, 12, 43, 234],⟨areaIndex (0,2,5),true,(94241/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(94241/500000)⟩, ⟨areaIndex (4,8,9),true,(9697/62500)⟩, ⟨areaIndex (1,3,4),true,(182123/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(35983/250000)⟩, ⟨areaIndex (2,3,7),true,(30459/200000)⟩, ⟨areaIndex (2,4,9),true,(27071/250000)⟩,
   ⟨areaIndex (0,2,9),true,(96971/1000000)⟩, ⟨areaIndex (0,2,7),true,(22701/200000)⟩, ⟨areaIndex (3,5,7),true,(18641/50000)⟩,
   ⟨areaIndex (1,4,9),true,(444689/1000000)⟩, ⟨areaIndex (1,2,8),true,(65529/200000)⟩, ⟨areaIndex (1,2,4),true,(40513/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 55,[0, 257, 13, 47, 188],⟨areaIndex (0,5,8),true,(137861/1000000)⟩⟩, .regular ⟨.polynomial 56,[45, 9, 279, 268, 189],⟨areaIndex (1,5,7),true,(213561/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[17, 259, 49, 263, 190],⟨areaIndex (4,5,8),true,(106101/1000000)⟩⟩, .regular ⟨.polynomial 13,[32, 9, 267, 20, 6, 288, 44],⟨areaIndex (2,4,7),true,(35221/250000)⟩⟩,
   .regular ⟨.polynomial 15,[271, 63, 268, 282, 51, 281, 242],⟨areaIndex (5,7,8),true,(150149/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 52, 280, 5, 294, 49, 234],⟨areaIndex (0,1,8),true,(25789/125000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 273, 46, 50, 283, 21, 194],⟨areaIndex (1,4,7),true,(3539/25000)⟩⟩, .regular ⟨.polynomial 59,[9, 54, 266, 51, 282, 23, 236],⟨areaIndex (1,3,8),true,(46261/250000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 265, 37, 24, 272, 269, 31],⟨areaIndex (2,4,8),true,(72643/500000)⟩⟩, .regular ⟨.polynomial 20,[312, 49, 27, 286, 23, 13, 246],⟨areaIndex (0,3,7),true,(175517/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 42, 27, 274, 16, 39, 255],⟨areaIndex (7,8,9),true,(52249/500000)⟩⟩, .regular ⟨.polynomial 60,[314, 49, 22, 296, 25, 274, 256],⟨areaIndex (1,7,9),true,(3289/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3289/31250)⟩, ⟨areaIndex (7,8,9),true,(52249/500000)⟩, ⟨areaIndex (0,3,7),true,(175517/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(72643/500000)⟩, ⟨areaIndex (1,3,8),true,(46261/250000)⟩, ⟨areaIndex (1,4,7),true,(3539/25000)⟩,
   ⟨areaIndex (0,1,8),true,(25789/125000)⟩, ⟨areaIndex (5,7,8),true,(150149/1000000)⟩, ⟨areaIndex (2,4,7),true,(35221/250000)⟩,
   ⟨areaIndex (4,5,8),true,(106101/1000000)⟩, ⟨areaIndex (1,5,7),true,(213561/1000000)⟩, ⟨areaIndex (0,5,8),true,(137861/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 23,[6, 301, 287],⟨areaIndex (0,1,4),true,(49039/125000)⟩⟩, .regular ⟨.polynomial 24,[20, 45, 277],⟨areaIndex (0,2,8),true,(356449/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[306, 13, 271],⟨areaIndex (0,3,5),true,(323861/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 300, 54],⟨areaIndex (0,3,9),true,(210609/500000)⟩⟩,
   .regular ⟨.polynomial 64,[48, 301, 5],⟨areaIndex (0,8,9),true,(173721/500000)⟩⟩, .regular ⟨.polynomial 27,[50, 294, 21],⟨areaIndex (1,2,3),true,(371921/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[295, 6, 57],⟨areaIndex (1,3,9),true,(350949/1000000)⟩⟩, .regular ⟨.polynomial 30,[248, 15, 286],⟨areaIndex (4,5,7),false,(647693/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[287, 284, 15],⟨areaIndex (2,5,8),true,(336149/1000000)⟩⟩, .regular ⟨.polynomial 32,[278, 49, 16],⟨areaIndex (3,5,7),true,(374989/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 51, 17],⟨areaIndex (4,5,7),true,(178597/500000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(371921/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(371921/1000000)⟩, ⟨areaIndex (4,5,7),true,(178597/500000)⟩, ⟨areaIndex (3,5,7),true,(374989/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(336149/1000000)⟩, ⟨areaIndex (4,5,7),false,(647693/1000000)⟩, ⟨areaIndex (1,3,9),true,(350949/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(371921/1000000)⟩, ⟨areaIndex (0,8,9),true,(173721/500000)⟩, ⟨areaIndex (0,3,9),true,(210609/500000)⟩,
   ⟨areaIndex (0,3,5),true,(323861/1000000)⟩, ⟨areaIndex (0,2,8),true,(356449/1000000)⟩, ⟨areaIndex (0,1,4),true,(49039/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[273, 299, 313, 18, 24, 0, 253],⟨areaIndex (2,5,8),false,(289587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[274, 300, 314, 19, 9, 6, 283],⟨areaIndex (3,8,9),true,(169287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[213, 290, 58, 33, 320, 299, 285],⟨areaIndex (3,4,7),true,(3937/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[214, 291, 59, 34, 11, 298, 1],⟨areaIndex (3,7,9),true,(154223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[215, 292, 60, 35, 45, 33, 29],⟨areaIndex (4,7,9),true,(102069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[271, 286, 28, 321, 53, 306, 27],⟨areaIndex (1,7,8),true,(108991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[64, 59, 62, 319, 270, 51],⟨areaIndex (0,5,8),false,(309021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[65, 60, 63, 320, 48, 2],⟨areaIndex (4,8,9),true,(155329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[271, 3, 317, 63, 271],⟨areaIndex (0,4,7),false,(582999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[272, 1, 16, 322, 272],⟨areaIndex (0,8,9),false,(9872/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 319, 66, 337, 44, 314],⟨areaIndex (1,2,7),true,(63769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[273, 39, 312, 0, 29, 21, 327],⟨areaIndex (0,7,8),true,(153169/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(153169/1000000)⟩, ⟨areaIndex (1,2,7),true,(63769/500000)⟩, ⟨areaIndex (0,8,9),false,(9872/15625)⟩,
   ⟨areaIndex (0,4,7),false,(582999/1000000)⟩, ⟨areaIndex (4,8,9),true,(155329/1000000)⟩, ⟨areaIndex (0,5,8),false,(309021/500000)⟩,
   ⟨areaIndex (1,7,8),true,(108991/1000000)⟩, ⟨areaIndex (4,7,9),true,(102069/500000)⟩, ⟨areaIndex (3,7,9),true,(154223/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3937/31250)⟩, ⟨areaIndex (3,8,9),true,(169287/1000000)⟩, ⟨areaIndex (2,5,8),false,(289587/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[270, 8, 24, 313, 23, 330, 53],⟨areaIndex (0,4,7),true,(180431/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[271, 9, 25, 314, 337, 22, 49],⟨areaIndex (0,5,7),true,(160749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[272, 10, 26, 315, 313, 297, 6],⟨areaIndex (4,7,8),true,(50617/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[272, 36, 65, 314, 316, 12, 17],⟨areaIndex (3,7,8),true,(13251/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[228, 297, 19, 59, 40, 25],⟨areaIndex (0,5,8),true,(69677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[229, 298, 20, 60, 17, 319],⟨areaIndex (1,5,8),true,(262751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[230, 299, 21, 61, 57, 303],⟨areaIndex (4,5,8),true,(106323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[272, 20, 310, 39, 346, 30, 343],⟨areaIndex (0,1,7),true,(4983/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[273, 21, 311, 40, 232, 305],⟨areaIndex (3,5,7),false,(656561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[274, 2, 24, 36, 348, 32, 345],⟨areaIndex (0,1,8),true,(25891/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[21, 41, 310, 313, 290, 15],⟨areaIndex (0,5,7),false,(625969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[22, 42, 311, 314, 63, 66],⟨areaIndex (2,3,7),true,(38161/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(38161/250000)⟩, ⟨areaIndex (0,5,7),false,(625969/1000000)⟩, ⟨areaIndex (0,1,8),true,(25891/125000)⟩,
   ⟨areaIndex (3,5,7),false,(656561/1000000)⟩, ⟨areaIndex (0,1,7),true,(4983/40000)⟩, ⟨areaIndex (4,5,8),true,(106323/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(262751/1000000)⟩, ⟨areaIndex (0,5,8),true,(69677/500000)⟩, ⟨areaIndex (3,7,8),true,(13251/100000)⟩,
   ⟨areaIndex (4,7,8),true,(50617/500000)⟩, ⟨areaIndex (0,5,7),true,(160749/1000000)⟩, ⟨areaIndex (0,4,7),true,(180431/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[28, 43, 9, 5, 321, 64, 0],⟨areaIndex (2,3,8),true,(219893/1000000)⟩⟩, .regular ⟨.polynomial 40,[313, 10],⟨areaIndex (0,2,4),true,(175271/250000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 39],⟨areaIndex (0,4,9),true,(356291/500000)⟩⟩, .regular ⟨.polynomial 42,[315, 11],⟨areaIndex (2,3,5),true,(18309/25000)⟩⟩,
   .regular ⟨.polynomial 43,[316, 13],⟨areaIndex (2,4,5),true,(175271/250000)⟩⟩, .regular ⟨.polynomial 0,[7, 342, 328],⟨areaIndex (0,1,4),true,(49141/125000)⟩⟩,
   .regular ⟨.polynomial 44,[346, 13, 311],⟨areaIndex (0,3,5),true,(162677/500000)⟩⟩, .regular ⟨.polynomial 45,[17, 340, 307],⟨areaIndex (0,5,9),true,(346749/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 49, 52],⟨areaIndex (1,2,4),true,(204991/500000)⟩⟩, .regular ⟨.polynomial 47,[22, 27, 321],⟨areaIndex (1,2,8),true,(329529/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 46, 29],⟨areaIndex (1,4,9),true,(225473/500000)⟩⟩, .regular ⟨.polynomial 49,[316, 19, 54],⟨areaIndex (3,5,7),true,(375659/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(375659/1000000)⟩, ⟨areaIndex (1,4,9),true,(225473/500000)⟩, ⟨areaIndex (1,2,8),true,(329529/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(204991/500000)⟩, ⟨areaIndex (0,5,9),true,(346749/1000000)⟩, ⟨areaIndex (0,3,5),true,(162677/500000)⟩,
   ⟨areaIndex (0,1,4),true,(49141/125000)⟩, ⟨areaIndex (2,4,5),true,(175271/250000)⟩, ⟨areaIndex (2,3,5),true,(18309/25000)⟩,
   ⟨areaIndex (0,4,9),true,(356291/500000)⟩, ⟨areaIndex (0,2,4),true,(175271/250000)⟩, ⟨areaIndex (2,3,8),true,(219893/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 5,[10, 345, 66, 23, 299],⟨areaIndex (0,2,7),true,(113839/1000000)⟩⟩, .regular ⟨.polynomial 6,[364, 66, 11, 341, 298],⟨areaIndex (0,2,9),true,(97013/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[335, 327, 333, 9, 250],⟨areaIndex (2,4,9),true,(54157/500000)⟩⟩, .regular ⟨.polynomial 51,[11, 327, 14, 330, 38],⟨areaIndex (2,3,7),true,(76453/500000)⟩⟩,
   .regular ⟨.polynomial 52,[10, 322, 358, 5, 303],⟨areaIndex (1,3,4),true,(23061/125000)⟩⟩, .regular ⟨.polynomial 53,[354, 36, 14, 26, 32],⟨areaIndex (4,8,9),true,(156299/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[366, 14, 11, 42, 301],⟨areaIndex (0,2,5),true,(11937/62500)⟩⟩, .regular ⟨.polynomial 55,[0, 324, 12, 46, 255],⟨areaIndex (0,5,8),true,(28033/200000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 8, 346, 335, 256],⟨areaIndex (1,5,7),true,(27023/125000)⟩⟩, .regular ⟨.polynomial 10,[16, 326, 48, 330, 257],⟨areaIndex (4,5,8),true,(106353/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 8, 334, 19, 61, 355, 36],⟨areaIndex (2,4,7),true,(141819/1000000)⟩⟩, .regular ⟨.polynomial 15,[338, 63, 335, 349, 50, 348, 309],⟨areaIndex (5,7,8),true,(75529/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(75529/500000)⟩, ⟨areaIndex (2,4,7),true,(141819/1000000)⟩, ⟨areaIndex (4,5,8),true,(106353/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(27023/125000)⟩, ⟨areaIndex (0,5,8),true,(28033/200000)⟩, ⟨areaIndex (0,2,5),true,(11937/62500)⟩,
   ⟨areaIndex (4,8,9),true,(156299/1000000)⟩, ⟨areaIndex (1,3,4),true,(23061/125000)⟩, ⟨areaIndex (2,3,7),true,(76453/500000)⟩,
   ⟨areaIndex (2,4,9),true,(54157/500000)⟩, ⟨areaIndex (0,2,9),true,(97013/1000000)⟩, ⟨areaIndex (0,2,7),true,(113839/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[18, 51, 347, 5, 361, 48, 301],⟨areaIndex (0,1,8),true,(52321/250000)⟩⟩, .regular ⟨.polynomial 58,[8, 340, 46, 49, 350, 20, 261],⟨areaIndex (1,4,7),true,(142463/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 53, 333, 50, 349, 22, 303],⟨areaIndex (1,3,8),true,(186839/1000000)⟩⟩, .regular ⟨.polynomial 63,[4, 332, 36, 23, 339, 336, 30],⟨areaIndex (2,4,8),true,(73091/500000)⟩⟩,
   .regular ⟨.polynomial 20,[379, 49, 26, 353, 22, 12, 313],⟨areaIndex (0,3,7),true,(17661/100000)⟩⟩, .regular ⟨.polynomial 21,[14, 41, 26, 341, 15, 38, 322],⟨areaIndex (7,8,9),true,(105131/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[381, 49, 21, 363, 24, 341, 323],⟨areaIndex (1,7,9),true,(106257/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 368, 354],⟨areaIndex (0,1,4),true,(98821/250000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 44, 344],⟨areaIndex (0,2,8),true,(45001/125000)⟩⟩, .regular ⟨.polynomial 61,[373, 13, 338],⟨areaIndex (0,3,5),true,(65233/200000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 367, 54],⟨areaIndex (0,3,9),true,(423833/1000000)⟩⟩, .regular ⟨.polynomial 64,[47, 368, 5],⟨areaIndex (0,8,9),true,(3513/10000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(3513/10000)⟩, ⟨areaIndex (0,3,9),true,(423833/1000000)⟩, ⟨areaIndex (0,3,5),true,(65233/200000)⟩,
   ⟨areaIndex (0,2,8),true,(45001/125000)⟩, ⟨areaIndex (0,1,4),true,(98821/250000)⟩, ⟨areaIndex (1,7,9),true,(106257/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(105131/1000000)⟩, ⟨areaIndex (0,3,7),true,(17661/100000)⟩, ⟨areaIndex (2,4,8),true,(73091/500000)⟩,
   ⟨areaIndex (1,3,8),true,(186839/1000000)⟩, ⟨areaIndex (1,4,7),true,(142463/1000000)⟩, ⟨areaIndex (0,1,8),true,(52321/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 27,[49, 361, 20],⟨areaIndex (1,2,3),true,(93361/250000)⟩⟩, .regular ⟨.polynomial 62,[362, 6, 57],⟨areaIndex (1,3,9),true,(8837/25000)⟩⟩,
   .regular ⟨.polynomial 30,[315, 15, 353],⟨areaIndex (4,5,7),false,(323379/500000)⟩⟩, .regular ⟨.polynomial 31,[354, 351, 15],⟨areaIndex (2,5,8),true,(168529/500000)⟩⟩,
   .regular ⟨.polynomial 32,[345, 48, 16],⟨areaIndex (3,5,7),true,(47071/125000)⟩⟩, .regular ⟨.polynomial 33,[19, 50, 17],⟨areaIndex (4,5,7),true,(71729/200000)⟩⟩,
   .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(93361/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[340, 366, 380, 18, 24, 0, 320],⟨areaIndex (2,5,8),false,(578649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[341, 367, 381, 19, 9, 6, 350],⟨areaIndex (3,8,9),true,(169957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[280, 357, 57, 32, 387, 366, 352],⟨areaIndex (3,4,7),true,(3941/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[281, 358, 58, 33, 11, 365, 1],⟨areaIndex (3,7,9),true,(77381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[282, 359, 59, 34, 44, 32, 29],⟨areaIndex (4,7,9),true,(12791/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(12791/62500)⟩, ⟨areaIndex (3,7,9),true,(77381/500000)⟩, ⟨areaIndex (3,4,7),true,(3941/31250)⟩,
   ⟨areaIndex (3,8,9),true,(169957/1000000)⟩, ⟨areaIndex (2,5,8),false,(578649/1000000)⟩, ⟨areaIndex (1,2,5),true,(93361/250000)⟩,
   ⟨areaIndex (4,5,7),true,(71729/200000)⟩, ⟨areaIndex (3,5,7),true,(47071/125000)⟩, ⟨areaIndex (2,5,8),true,(168529/500000)⟩,
   ⟨areaIndex (4,5,7),false,(323379/500000)⟩, ⟨areaIndex (1,3,9),true,(8837/25000)⟩, ⟨areaIndex (1,2,3),true,(93361/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[338, 353, 28, 388, 52, 373, 27],⟨areaIndex (1,7,8),true,(13669/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[64, 58, 61, 386, 337, 50],⟨areaIndex (0,5,8),false,(617259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[65, 59, 62, 387, 47, 2],⟨areaIndex (4,8,9),true,(156381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[338, 3, 384, 62, 338],⟨areaIndex (0,4,7),false,(582481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[339, 1, 16, 389, 339],⟨areaIndex (0,8,9),false,(157689/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 386, 65, 404, 43, 381],⟨areaIndex (1,2,7),true,(63937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[340, 38, 379, 0, 29, 21, 394],⟨areaIndex (0,7,8),true,(193/1250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[337, 8, 24, 380, 23, 397, 52],⟨areaIndex (0,4,7),true,(361847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[338, 9, 25, 381, 404, 22, 48],⟨areaIndex (0,5,7),true,(80859/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[339, 10, 26, 382, 380, 364, 6],⟨areaIndex (4,7,8),true,(101373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[339, 36, 64, 381, 383, 12, 17],⟨areaIndex (3,7,8),true,(132783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[295, 364, 19, 58, 40, 25],⟨areaIndex (0,5,8),true,(17599/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17599/125000)⟩, ⟨areaIndex (3,7,8),true,(132783/1000000)⟩, ⟨areaIndex (4,7,8),true,(101373/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(80859/500000)⟩, ⟨areaIndex (0,4,7),true,(361847/1000000)⟩, ⟨areaIndex (0,7,8),true,(193/1250)⟩,
   ⟨areaIndex (1,2,7),true,(63937/500000)⟩, ⟨areaIndex (0,8,9),false,(157689/250000)⟩, ⟨areaIndex (0,4,7),false,(582481/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(156381/1000000)⟩, ⟨areaIndex (0,5,8),false,(617259/1000000)⟩, ⟨areaIndex (1,7,8),true,(13669/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[296, 365, 20, 59, 17, 386],⟨areaIndex (1,5,8),true,(131757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[297, 366, 21, 60, 56, 370],⟨areaIndex (4,5,8),true,(53223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[339, 20, 377, 39, 413, 30, 410],⟨areaIndex (0,1,7),true,(15611/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[340, 21, 378, 40, 299, 372],⟨areaIndex (3,5,7),false,(655599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[20, 40, 376, 379, 356, 14],⟨areaIndex (0,5,7),false,(156427/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[21, 41, 377, 380, 61, 64],⟨areaIndex (2,3,7),true,(30609/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[27, 42, 8, 4, 387, 62, 0],⟨areaIndex (2,3,8),true,(220349/1000000)⟩⟩, .regular ⟨.polynomial 40,[379, 9],⟨areaIndex (0,2,4),true,(701223/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 38],⟨areaIndex (0,4,9),true,(356677/500000)⟩⟩, .regular ⟨.polynomial 42,[381, 10],⟨areaIndex (2,3,5),true,(732633/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[382, 12],⟨areaIndex (2,4,5),true,(701223/1000000)⟩⟩, .regular ⟨.polynomial 44,[411, 11, 376],⟨areaIndex (0,3,5),true,(40849/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(40849/125000)⟩, ⟨areaIndex (2,4,5),true,(701223/1000000)⟩, ⟨areaIndex (2,3,5),true,(732633/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(356677/500000)⟩, ⟨areaIndex (0,2,4),true,(701223/1000000)⟩, ⟨areaIndex (2,3,8),true,(220349/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(30609/200000)⟩, ⟨areaIndex (0,5,7),false,(156427/250000)⟩, ⟨areaIndex (3,5,7),false,(655599/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15611/125000)⟩, ⟨areaIndex (4,5,8),true,(53223/500000)⟩, ⟨areaIndex (1,5,8),true,(131757/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 45,[15, 405, 372],⟨areaIndex (0,5,9),true,(173859/500000)⟩⟩, .regular ⟨.polynomial 46,[19, 47, 50],⟨areaIndex (1,2,4),true,(103039/250000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 25, 386],⟨areaIndex (1,2,8),true,(165113/500000)⟩⟩, .regular ⟨.polynomial 48,[49, 44, 27],⟨areaIndex (1,4,9),true,(7084/15625)⟩⟩,
   .regular ⟨.polynomial 49,[381, 17, 52],⟨areaIndex (3,5,7),true,(376841/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 410, 63, 21, 364],⟨areaIndex (0,2,7),true,(113979/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[429, 63, 10, 406, 363],⟨areaIndex (0,2,9),true,(48517/500000)⟩⟩, .regular ⟨.polynomial 7,[400, 392, 398, 8, 315],⟨areaIndex (2,4,9),true,(13541/125000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 392, 13, 395, 36],⟨areaIndex (2,3,7),true,(76581/500000)⟩⟩, .regular ⟨.polynomial 52,[49, 387, 423, 5, 368],⟨areaIndex (1,3,4),true,(92743/500000)⟩⟩,
   .regular ⟨.polynomial 53,[419, 34, 13, 24, 30],⟨areaIndex (4,8,9),true,(6273/40000)⟩⟩, .regular ⟨.polynomial 54,[431, 13, 11, 40, 366],⟨areaIndex (0,2,5),true,(192061/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(192061/1000000)⟩, ⟨areaIndex (4,8,9),true,(6273/40000)⟩, ⟨areaIndex (1,3,4),true,(92743/500000)⟩,
   ⟨areaIndex (2,3,7),true,(76581/500000)⟩, ⟨areaIndex (2,4,9),true,(13541/125000)⟩, ⟨areaIndex (0,2,9),true,(48517/500000)⟩,
   ⟨areaIndex (0,2,7),true,(113979/1000000)⟩, ⟨areaIndex (3,5,7),true,(376841/1000000)⟩, ⟨areaIndex (1,4,9),true,(7084/15625)⟩,
   ⟨areaIndex (1,2,8),true,(165113/500000)⟩, ⟨areaIndex (1,2,4),true,(103039/250000)⟩, ⟨areaIndex (0,5,9),true,(173859/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[0, 389, 12, 44, 320],⟨areaIndex (0,5,8),true,(28227/200000)⟩⟩, .regular ⟨.polynomial 56,[42, 8, 411, 400, 321],⟨areaIndex (1,5,7),true,(217301/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 391, 46, 395, 322],⟨areaIndex (4,5,8),true,(106461/1000000)⟩⟩, .regular ⟨.polynomial 13,[29, 8, 399, 18, 59, 420, 34],⟨areaIndex (2,4,7),true,(71163/500000)⟩⟩,
   .regular ⟨.polynomial 15,[403, 61, 400, 414, 48, 413, 374],⟨areaIndex (5,7,8),true,(7571/50000)⟩⟩, .regular ⟨.polynomial 57,[57, 49, 412, 5, 426, 46, 366],⟨areaIndex (0,1,8),true,(210787/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 405, 44, 47, 415, 19, 326],⟨areaIndex (1,4,7),true,(35711/250000)⟩⟩, .regular ⟨.polynomial 59,[9, 51, 398, 48, 414, 21, 368],⟨areaIndex (1,3,8),true,(469/2500)⟩⟩,
   .regular ⟨.polynomial 63,[4, 397, 34, 22, 404, 401, 28],⟨areaIndex (2,4,8),true,(73333/500000)⟩⟩, .regular ⟨.polynomial 20,[444, 47, 25, 418, 61, 12, 378],⟨areaIndex (0,3,7),true,(177197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 39, 25, 406, 15, 36, 387],⟨areaIndex (7,8,9),true,(13173/125000)⟩⟩, .regular ⟨.polynomial 60,[446, 47, 21, 428, 63, 406, 388],⟨areaIndex (1,7,9),true,(6673/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(6673/62500)⟩, ⟨areaIndex (7,8,9),true,(13173/125000)⟩, ⟨areaIndex (0,3,7),true,(177197/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(73333/500000)⟩, ⟨areaIndex (1,3,8),true,(469/2500)⟩, ⟨areaIndex (1,4,7),true,(35711/250000)⟩,
   ⟨areaIndex (0,1,8),true,(210787/1000000)⟩, ⟨areaIndex (5,7,8),true,(7571/50000)⟩, ⟨areaIndex (2,4,7),true,(71163/500000)⟩,
   ⟨areaIndex (4,5,8),true,(106461/1000000)⟩, ⟨areaIndex (1,5,7),true,(217301/1000000)⟩, ⟨areaIndex (0,5,8),true,(28227/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 23,[6, 433, 419],⟨areaIndex (0,1,4),true,(396787/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 42, 409],⟨areaIndex (0,2,8),true,(361379/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[438, 13, 403],⟨areaIndex (0,3,5),true,(65427/200000)⟩⟩, .regular ⟨.polynomial 25,[5, 432, 52],⟨areaIndex (0,3,9),true,(424959/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[45, 433, 5],⟨areaIndex (0,8,9),true,(22049/62500)⟩⟩, .regular ⟨.polynomial 27,[47, 426, 20],⟨areaIndex (1,2,3),true,(93509/250000)⟩⟩,
   .regular ⟨.polynomial 62,[427, 6, 55],⟨areaIndex (1,3,9),true,(35453/100000)⟩⟩, .regular ⟨.polynomial 30,[380, 15, 418],⟨areaIndex (4,5,7),false,(646251/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[419, 416, 15],⟨areaIndex (2,5,8),true,(16871/50000)⟩⟩, .regular ⟨.polynomial 32,[410, 46, 16],⟨areaIndex (3,5,7),true,(377203/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 48, 17],⟨areaIndex (4,5,7),true,(179627/500000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(93509/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(93509/250000)⟩, ⟨areaIndex (4,5,7),true,(179627/500000)⟩, ⟨areaIndex (3,5,7),true,(377203/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(16871/50000)⟩, ⟨areaIndex (4,5,7),false,(646251/1000000)⟩, ⟨areaIndex (1,3,9),true,(35453/100000)⟩,
   ⟨areaIndex (1,2,3),true,(93509/250000)⟩, ⟨areaIndex (0,8,9),true,(22049/62500)⟩, ⟨areaIndex (0,3,9),true,(424959/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(65427/200000)⟩, ⟨areaIndex (0,2,8),true,(361379/1000000)⟩, ⟨areaIndex (0,1,4),true,(396787/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[405, 431, 445, 18, 24, 0, 385],⟨areaIndex (2,5,8),false,(578433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[406, 432, 446, 19, 9, 6, 415],⟨areaIndex (3,8,9),true,(532/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[345, 422, 55, 32, 452, 431, 417],⟨areaIndex (3,4,7),true,(126161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[346, 423, 56, 33, 11, 430, 1],⟨areaIndex (3,7,9),true,(154993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[347, 424, 57, 34, 43, 32, 29],⟨areaIndex (4,7,9),true,(102441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[403, 418, 28, 453, 50, 438, 27],⟨areaIndex (1,7,8),true,(109503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[62, 56, 59, 451, 402, 49],⟨areaIndex (0,5,8),false,(616891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[63, 57, 60, 452, 46, 2],⟨areaIndex (4,8,9),true,(156861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[403, 3, 449, 60, 403],⟨areaIndex (0,4,7),false,(116451/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[404, 1, 16, 454, 404],⟨areaIndex (0,8,9),false,(157569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 451, 63, 469, 43, 446],⟨areaIndex (1,2,7),true,(128003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[405, 38, 444, 0, 29, 21, 459],⟨areaIndex (0,7,8),true,(154959/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(154959/1000000)⟩, ⟨areaIndex (1,2,7),true,(128003/1000000)⟩, ⟨areaIndex (0,8,9),false,(157569/250000)⟩,
   ⟨areaIndex (0,4,7),false,(116451/200000)⟩, ⟨areaIndex (4,8,9),true,(156861/1000000)⟩, ⟨areaIndex (0,5,8),false,(616891/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(109503/1000000)⟩, ⟨areaIndex (4,7,9),true,(102441/500000)⟩, ⟨areaIndex (3,7,9),true,(154993/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(126161/1000000)⟩, ⟨areaIndex (3,8,9),true,(532/3125)⟩, ⟨areaIndex (2,5,8),false,(578433/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[402, 8, 24, 445, 23, 462, 51],⟨areaIndex (0,4,7),true,(181159/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[403, 9, 25, 446, 469, 22, 48],⟨areaIndex (0,5,7),true,(162163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[404, 10, 26, 447, 445, 429, 6],⟨areaIndex (4,7,8),true,(25359/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[404, 36, 62, 446, 448, 12, 17],⟨areaIndex (3,7,8),true,(132893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[360, 429, 19, 57, 40, 25],⟨areaIndex (0,5,8),true,(141393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[361, 430, 20, 58, 17, 451],⟨areaIndex (1,5,8),true,(263817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[362, 431, 21, 59, 55, 435],⟨areaIndex (4,5,8),true,(53249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[404, 20, 442, 39, 478, 30, 475],⟨areaIndex (0,1,7),true,(125047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[405, 21, 443, 40, 364, 437],⟨areaIndex (3,5,7),false,(655077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[20, 40, 441, 444, 421, 14],⟨areaIndex (0,5,7),false,(78199/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[21, 41, 442, 445, 60, 63],⟨areaIndex (2,3,7),true,(153219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[27, 42, 8, 4, 452, 61, 0],⟨areaIndex (2,3,8),true,(220563/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(220563/1000000)⟩, ⟨areaIndex (2,3,7),true,(153219/1000000)⟩, ⟨areaIndex (0,5,7),false,(78199/125000)⟩,
   ⟨areaIndex (3,5,7),false,(655077/1000000)⟩, ⟨areaIndex (0,1,7),true,(125047/1000000)⟩, ⟨areaIndex (4,5,8),true,(53249/500000)⟩,
   ⟨areaIndex (1,5,8),true,(263817/1000000)⟩, ⟨areaIndex (0,5,8),true,(141393/1000000)⟩, ⟨areaIndex (3,7,8),true,(132893/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(25359/250000)⟩, ⟨areaIndex (0,5,7),true,(162163/1000000)⟩, ⟨areaIndex (0,4,7),true,(181159/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 40,[444, 9],⟨areaIndex (0,2,4),true,(350643/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 38],⟨areaIndex (0,4,9),true,(71367/100000)⟩⟩,
   .regular ⟨.polynomial 42,[446, 10],⟨areaIndex (2,3,5),true,(732743/1000000)⟩⟩, .regular ⟨.polynomial 43,[447, 12],⟨areaIndex (2,4,5),true,(350643/500000)⟩⟩,
   .regular ⟨.polynomial 44,[476, 11, 441],⟨areaIndex (0,3,5),true,(327393/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 470, 437],⟨areaIndex (0,5,9),true,(348163/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 47, 50],⟨areaIndex (1,2,4),true,(413173/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 25, 451],⟨areaIndex (1,2,8),true,(165253/500000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 44, 27],⟨areaIndex (1,4,9),true,(227247/500000)⟩⟩, .regular ⟨.polynomial 49,[446, 17, 52],⟨areaIndex (3,5,7),true,(377313/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 475, 63, 21, 429],⟨areaIndex (0,2,7),true,(57023/500000)⟩⟩, .regular ⟨.polynomial 6,[494, 63, 10, 471, 428],⟨areaIndex (0,2,9),true,(97043/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(97043/1000000)⟩, ⟨areaIndex (0,2,7),true,(57023/500000)⟩, ⟨areaIndex (3,5,7),true,(377313/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(227247/500000)⟩, ⟨areaIndex (1,2,8),true,(165253/500000)⟩, ⟨areaIndex (1,2,4),true,(413173/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(348163/1000000)⟩, ⟨areaIndex (0,3,5),true,(327393/1000000)⟩, ⟨areaIndex (2,4,5),true,(350643/500000)⟩,
   ⟨areaIndex (2,3,5),true,(732743/1000000)⟩, ⟨areaIndex (0,4,9),true,(71367/100000)⟩, ⟨areaIndex (0,2,4),true,(350643/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 7,[465, 457, 463, 8, 380],⟨areaIndex (2,4,9),true,(54167/500000)⟩⟩, .regular ⟨.polynomial 51,[10, 457, 13, 460, 36],⟨areaIndex (2,3,7),true,(153271/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[49, 452, 488, 5, 433],⟨areaIndex (1,3,4),true,(185999/1000000)⟩⟩, .regular ⟨.polynomial 53,[484, 34, 13, 24, 30],⟨areaIndex (4,8,9),true,(78527/500000)⟩⟩,
   .regular ⟨.polynomial 54,[496, 13, 11, 40, 431],⟨areaIndex (0,2,5),true,(96247/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 454, 12, 44, 385],⟨areaIndex (0,5,8),true,(141533/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 8, 476, 465, 386],⟨areaIndex (1,5,7),true,(108871/500000)⟩⟩, .regular ⟨.polynomial 10,[15, 456, 46, 460, 387],⟨areaIndex (4,5,8),true,(13313/125000)⟩⟩,
   .regular ⟨.polynomial 13,[29, 8, 464, 18, 59, 485, 34],⟨areaIndex (2,4,7),true,(35641/250000)⟩⟩, .regular ⟨.polynomial 15,[468, 61, 465, 479, 48, 478, 439],⟨areaIndex (5,7,8),true,(151571/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[57, 49, 477, 5, 491, 46, 431],⟨areaIndex (0,1,8),true,(211633/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 470, 44, 47, 480, 19, 391],⟨areaIndex (1,4,7),true,(28601/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(28601/200000)⟩, ⟨areaIndex (0,1,8),true,(211633/1000000)⟩, ⟨areaIndex (5,7,8),true,(151571/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(35641/250000)⟩, ⟨areaIndex (4,5,8),true,(13313/125000)⟩, ⟨areaIndex (1,5,7),true,(108871/500000)⟩,
   ⟨areaIndex (0,5,8),true,(141533/1000000)⟩, ⟨areaIndex (0,2,5),true,(96247/500000)⟩, ⟨areaIndex (4,8,9),true,(78527/500000)⟩,
   ⟨areaIndex (1,3,4),true,(185999/1000000)⟩, ⟨areaIndex (2,3,7),true,(153271/1000000)⟩, ⟨areaIndex (2,4,9),true,(54167/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 59,[9, 51, 463, 48, 479, 21, 433],⟨areaIndex (1,3,8),true,(187947/1000000)⟩⟩, .regular ⟨.polynomial 63,[4, 462, 34, 22, 469, 466, 28],⟨areaIndex (2,4,8),true,(18363/125000)⟩⟩,
   .regular ⟨.polynomial 20,[509, 47, 25, 483, 61, 12, 443],⟨areaIndex (0,3,7),true,(177563/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 39, 25, 471, 15, 36, 452],⟨areaIndex (7,8,9),true,(21099/200000)⟩⟩,
   .regular ⟨.polynomial 60,[511, 47, 21, 493, 63, 471, 453],⟨areaIndex (1,7,9),true,(53529/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 498, 484],⟨areaIndex (0,1,4),true,(397633/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 42, 474],⟨areaIndex (0,2,8),true,(72401/200000)⟩⟩, .regular ⟨.polynomial 61,[503, 13, 468],⟨areaIndex (0,3,5),true,(327533/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 497, 52],⟨areaIndex (0,3,9),true,(106389/250000)⟩⟩, .regular ⟨.polynomial 64,[45, 498, 5],⟨areaIndex (0,8,9),true,(176727/500000)⟩⟩,
   .regular ⟨.polynomial 27,[47, 491, 20],⟨areaIndex (1,2,3),true,(187137/500000)⟩⟩, .regular ⟨.polynomial 62,[492, 6, 55],⟨areaIndex (1,3,9),true,(355051/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(355051/1000000)⟩, ⟨areaIndex (1,2,3),true,(187137/500000)⟩, ⟨areaIndex (0,8,9),true,(176727/500000)⟩,
   ⟨areaIndex (0,3,9),true,(106389/250000)⟩, ⟨areaIndex (0,3,5),true,(327533/1000000)⟩, ⟨areaIndex (0,2,8),true,(72401/200000)⟩,
   ⟨areaIndex (0,1,4),true,(397633/1000000)⟩, ⟨areaIndex (1,7,9),true,(53529/500000)⟩, ⟨areaIndex (7,8,9),true,(21099/200000)⟩,
   ⟨areaIndex (0,3,7),true,(177563/1000000)⟩, ⟨areaIndex (2,4,8),true,(18363/125000)⟩, ⟨areaIndex (1,3,8),true,(187947/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 30,[445, 15, 483],⟨areaIndex (4,5,7),false,(646013/1000000)⟩⟩, .regular ⟨.polynomial 31,[484, 481, 15],⟨areaIndex (2,5,8),true,(337571/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[475, 46, 16],⟨areaIndex (3,5,7),true,(47183/125000)⟩⟩, .regular ⟨.polynomial 33,[19, 48, 17],⟨areaIndex (4,5,7),true,(359511/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(187137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[470, 496, 510, 18, 24, 0, 450],⟨areaIndex (2,5,8),false,(289173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[471, 497, 511, 19, 9, 6, 480],⟨areaIndex (3,8,9),true,(85193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[410, 487, 55, 32, 517, 496, 482],⟨areaIndex (3,4,7),true,(126183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[411, 488, 56, 33, 11, 495, 1],⟨areaIndex (3,7,9),true,(77557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[412, 489, 57, 34, 43, 32, 29],⟨areaIndex (4,7,9),true,(204977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[468, 483, 28, 518, 50, 503, 27],⟨areaIndex (1,7,8),true,(109567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[62, 56, 59, 516, 467, 49],⟨areaIndex (0,5,8),false,(616727/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(616727/1000000)⟩, ⟨areaIndex (1,7,8),true,(109567/1000000)⟩, ⟨areaIndex (4,7,9),true,(204977/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(77557/500000)⟩, ⟨areaIndex (3,4,7),true,(126183/1000000)⟩, ⟨areaIndex (3,8,9),true,(85193/500000)⟩,
   ⟨areaIndex (2,5,8),false,(289173/500000)⟩, ⟨areaIndex (1,2,5),true,(187137/500000)⟩, ⟨areaIndex (4,5,7),true,(359511/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(47183/125000)⟩, ⟨areaIndex (2,5,8),true,(337571/1000000)⟩, ⟨areaIndex (4,5,7),false,(646013/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[63, 57, 60, 517, 46, 2],⟨areaIndex (4,8,9),true,(157069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[468, 3, 514, 60, 468],⟨areaIndex (0,4,7),false,(7277/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[469, 1, 16, 519, 469],⟨areaIndex (0,8,9),false,(157517/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 516, 63, 534, 43, 511],⟨areaIndex (1,2,7),true,(16007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[470, 38, 509, 0, 29, 21, 524],⟨areaIndex (0,7,8),true,(9703/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[467, 8, 24, 510, 23, 527, 51],⟨areaIndex (0,4,7),true,(181283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[468, 9, 25, 511, 534, 22, 48],⟨areaIndex (0,5,7),true,(162379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[469, 10, 26, 512, 510, 494, 6],⟨areaIndex (4,7,8),true,(12683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[469, 36, 62, 511, 513, 12, 17],⟨areaIndex (3,7,8),true,(132939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[425, 494, 19, 57, 40, 25],⟨areaIndex (0,5,8),true,(3541/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[426, 495, 20, 58, 17, 516],⟨areaIndex (1,5,8),true,(131971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[427, 496, 21, 59, 55, 500],⟨areaIndex (4,5,8),true,(2663/25000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(2663/25000)⟩, ⟨areaIndex (1,5,8),true,(131971/500000)⟩, ⟨areaIndex (0,5,8),true,(3541/25000)⟩,
   ⟨areaIndex (3,7,8),true,(132939/1000000)⟩, ⟨areaIndex (4,7,8),true,(12683/125000)⟩, ⟨areaIndex (0,5,7),true,(162379/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(181283/500000)⟩, ⟨areaIndex (0,7,8),true,(9703/62500)⟩, ⟨areaIndex (1,2,7),true,(16007/125000)⟩,
   ⟨areaIndex (0,8,9),false,(157517/250000)⟩, ⟨areaIndex (0,4,7),false,(7277/12500)⟩, ⟨areaIndex (4,8,9),true,(157069/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[469, 20, 507, 39, 543, 30, 540],⟨areaIndex (0,1,7),true,(7821/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[470, 21, 508, 40, 429, 502],⟨areaIndex (3,5,7),false,(40927/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[20, 40, 506, 509, 486, 14],⟨areaIndex (0,5,7),false,(625543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[21, 41, 507, 510, 60, 63],⟨areaIndex (2,3,7),true,(76647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[27, 42, 8, 4, 517, 61, 0],⟨areaIndex (2,3,8),true,(220659/1000000)⟩⟩, .regular ⟨.polynomial 40,[509, 9],⟨areaIndex (0,2,4),true,(350657/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 38],⟨areaIndex (0,4,9),true,(713809/1000000)⟩⟩, .regular ⟨.polynomial 42,[511, 10],⟨areaIndex (2,3,5),true,(732789/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[512, 12],⟨areaIndex (2,4,5),true,(350657/500000)⟩⟩, .regular ⟨.polynomial 44,[541, 11, 506],⟨areaIndex (0,3,5),true,(8191/25000)⟩⟩,
   .regular ⟨.polynomial 45,[15, 535, 502],⟨areaIndex (0,5,9),true,(348379/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 47, 50],⟨areaIndex (1,2,4),true,(3309/8000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(3309/8000)⟩, ⟨areaIndex (0,5,9),true,(348379/1000000)⟩, ⟨areaIndex (0,3,5),true,(8191/25000)⟩,
   ⟨areaIndex (2,4,5),true,(350657/500000)⟩, ⟨areaIndex (2,3,5),true,(732789/1000000)⟩, ⟨areaIndex (0,4,9),true,(713809/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(350657/500000)⟩, ⟨areaIndex (2,3,8),true,(220659/1000000)⟩, ⟨areaIndex (2,3,7),true,(76647/500000)⟩,
   ⟨areaIndex (0,5,7),false,(625543/1000000)⟩, ⟨areaIndex (3,5,7),false,(40927/62500)⟩, ⟨areaIndex (0,1,7),true,(7821/62500)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 47,[20, 25, 516],⟨areaIndex (1,2,8),true,(330623/1000000)⟩⟩, .regular ⟨.polynomial 48,[49, 44, 27],⟨areaIndex (1,4,9),true,(1422/3125)⟩⟩,
   .regular ⟨.polynomial 49,[511, 17, 52],⟨areaIndex (3,5,7),true,(37751/100000)⟩⟩, .regular ⟨.polynomial 5,[9, 540, 63, 21, 494],⟨areaIndex (0,2,7),true,(713/6250)⟩⟩,
   .regular ⟨.polynomial 6,[559, 63, 10, 536, 493],⟨areaIndex (0,2,9),true,(97047/1000000)⟩⟩, .regular ⟨.polynomial 7,[530, 522, 528, 8, 445],⟨areaIndex (2,4,9),true,(108337/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 522, 13, 525, 36],⟨areaIndex (2,3,7),true,(153317/1000000)⟩⟩, .regular ⟨.polynomial 52,[49, 517, 553, 5, 498],⟨areaIndex (1,3,4),true,(186261/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[549, 34, 13, 24, 30],⟨areaIndex (4,8,9),true,(78577/500000)⟩⟩, .regular ⟨.polynomial 54,[561, 13, 11, 40, 496],⟨areaIndex (0,2,5),true,(19267/100000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 519, 12, 44, 450],⟨areaIndex (0,5,8),true,(141697/1000000)⟩⟩, .regular ⟨.polynomial 56,[42, 8, 541, 530, 451],⟨areaIndex (1,5,7),true,(108961/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(108961/500000)⟩, ⟨areaIndex (0,5,8),true,(141697/1000000)⟩, ⟨areaIndex (0,2,5),true,(19267/100000)⟩,
   ⟨areaIndex (4,8,9),true,(78577/500000)⟩, ⟨areaIndex (1,3,4),true,(186261/1000000)⟩, ⟨areaIndex (2,3,7),true,(153317/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(108337/1000000)⟩, ⟨areaIndex (0,2,9),true,(97047/1000000)⟩, ⟨areaIndex (0,2,7),true,(713/6250)⟩,
   ⟨areaIndex (3,5,7),true,(37751/100000)⟩, ⟨areaIndex (1,4,9),true,(1422/3125)⟩, ⟨areaIndex (1,2,8),true,(330623/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 10,[15, 521, 46, 525, 452],⟨areaIndex (4,5,8),true,(53261/500000)⟩⟩, .regular ⟨.polynomial 13,[29, 8, 529, 18, 59, 550, 34],⟨areaIndex (2,4,7),true,(8917/62500)⟩⟩,
   .regular ⟨.polynomial 15,[533, 61, 530, 544, 48, 543, 504],⟨areaIndex (5,7,8),true,(75819/500000)⟩⟩, .regular ⟨.polynomial 57,[57, 49, 542, 5, 556, 46, 496],⟨areaIndex (0,1,8),true,(212069/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 535, 44, 47, 545, 19, 456],⟨areaIndex (1,4,7),true,(143077/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 51, 528, 48, 544, 21, 498],⟨areaIndex (1,3,8),true,(188109/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 527, 34, 22, 534, 531, 28],⟨areaIndex (2,4,8),true,(147013/1000000)⟩⟩, .regular ⟨.polynomial 20,[574, 47, 25, 548, 61, 12, 508],⟨areaIndex (0,3,7),true,(1111/6250)⟩⟩,
   .regular ⟨.polynomial 21,[14, 39, 25, 536, 15, 36, 517],⟨areaIndex (7,8,9),true,(105549/1000000)⟩⟩, .regular ⟨.polynomial 60,[576, 47, 21, 558, 63, 536, 518],⟨areaIndex (1,7,9),true,(21441/200000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 563, 549],⟨areaIndex (0,1,4),true,(398069/1000000)⟩⟩, .regular ⟨.polynomial 24,[19, 42, 539],⟨areaIndex (0,2,8),true,(45291/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(45291/125000)⟩, ⟨areaIndex (0,1,4),true,(398069/1000000)⟩, ⟨areaIndex (1,7,9),true,(21441/200000)⟩,
   ⟨areaIndex (7,8,9),true,(105549/1000000)⟩, ⟨areaIndex (0,3,7),true,(1111/6250)⟩, ⟨areaIndex (2,4,8),true,(147013/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(188109/1000000)⟩, ⟨areaIndex (1,4,7),true,(143077/1000000)⟩, ⟨areaIndex (0,1,8),true,(212069/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(75819/500000)⟩, ⟨areaIndex (2,4,7),true,(8917/62500)⟩, ⟨areaIndex (4,5,8),true,(53261/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 61,[568, 13, 533],⟨areaIndex (0,3,5),true,(327697/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 562, 52],⟨areaIndex (0,3,9),true,(212937/500000)⟩⟩,
   .regular ⟨.polynomial 64,[45, 563, 5],⟨areaIndex (0,8,9),true,(353797/1000000)⟩⟩, .regular ⟨.polynomial 27,[47, 556, 20],⟨areaIndex (1,2,3),true,(374373/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[557, 6, 55],⟨areaIndex (1,3,9),true,(355319/1000000)⟩⟩, .regular ⟨.polynomial 30,[510, 15, 548],⟨areaIndex (4,5,7),false,(129181/200000)⟩⟩,
   .regular ⟨.polynomial 31,[549, 546, 15],⟨areaIndex (2,5,8),true,(168819/500000)⟩⟩, .regular ⟨.polynomial 32,[540, 46, 16],⟨areaIndex (3,5,7),true,(377577/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 48, 17],⟨areaIndex (4,5,7),true,(44953/125000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (1,2,5),true,(374373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[535, 561, 575, 18, 24, 0, 515],⟨areaIndex (2,5,8),false,(57831/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[536, 562, 576, 19, 9, 6, 545],⟨areaIndex (3,8,9),true,(85231/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(85231/500000)⟩, ⟨areaIndex (2,5,8),false,(57831/100000)⟩, ⟨areaIndex (1,2,5),true,(374373/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(44953/125000)⟩, ⟨areaIndex (3,5,7),true,(377577/1000000)⟩, ⟨areaIndex (2,5,8),true,(168819/500000)⟩,
   ⟨areaIndex (4,5,7),false,(129181/200000)⟩, ⟨areaIndex (1,3,9),true,(355319/1000000)⟩, ⟨areaIndex (1,2,3),true,(374373/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(353797/1000000)⟩, ⟨areaIndex (0,3,9),true,(212937/500000)⟩, ⟨areaIndex (0,3,5),true,(327697/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[475, 552, 55, 32, 582, 561, 547],⟨areaIndex (3,4,7),true,(63097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[476, 553, 56, 33, 11, 560, 1],⟨areaIndex (3,7,9),true,(155177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[477, 554, 57, 34, 43, 32, 29],⟨areaIndex (4,7,9),true,(10251/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[533, 548, 28, 583, 50, 568, 27],⟨areaIndex (1,7,8),true,(21919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[62, 56, 59, 581, 532, 49],⟨areaIndex (0,5,8),false,(38541/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[63, 57, 60, 582, 46, 2],⟨areaIndex (4,8,9),true,(3929/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[533, 3, 579, 60, 533],⟨areaIndex (0,4,7),false,(582117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[534, 1, 16, 584, 534],⟨areaIndex (0,8,9),false,(629977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 581, 63, 599, 43, 576],⟨areaIndex (1,2,7),true,(64039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[535, 38, 574, 0, 29, 21, 589],⟨areaIndex (0,7,8),true,(31079/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[532, 8, 24, 575, 23, 592, 51],⟨areaIndex (0,4,7),true,(362691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[533, 9, 25, 576, 599, 22, 48],⟨areaIndex (0,5,7),true,(162481/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(162481/1000000)⟩, ⟨areaIndex (0,4,7),true,(362691/1000000)⟩, ⟨areaIndex (0,7,8),true,(31079/200000)⟩,
   ⟨areaIndex (1,2,7),true,(64039/500000)⟩, ⟨areaIndex (0,8,9),false,(629977/1000000)⟩, ⟨areaIndex (0,4,7),false,(582117/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(3929/25000)⟩, ⟨areaIndex (0,5,8),false,(38541/62500)⟩, ⟨areaIndex (1,7,8),true,(21919/200000)⟩,
   ⟨areaIndex (4,7,9),true,(10251/50000)⟩, ⟨areaIndex (3,7,9),true,(155177/1000000)⟩, ⟨areaIndex (3,4,7),true,(63097/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[534, 10, 26, 577, 575, 559, 6],⟨areaIndex (4,7,8),true,(25369/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[534, 36, 62, 576, 578, 12, 17],⟨areaIndex (3,7,8),true,(132959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[490, 559, 19, 57, 40, 25],⟨areaIndex (0,5,8),true,(141743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[491, 560, 20, 58, 17, 581],⟨areaIndex (1,5,8),true,(263997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[492, 561, 21, 59, 55, 565],⟨areaIndex (4,5,8),true,(106529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[534, 20, 572, 39, 608, 30, 605],⟨areaIndex (0,1,7),true,(62591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[535, 21, 573, 40, 494, 567],⟨areaIndex (3,5,7),false,(654721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[20, 40, 571, 574, 551, 14],⟨areaIndex (0,5,7),false,(625523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[21, 41, 572, 575, 60, 63],⟨areaIndex (2,3,7),true,(153327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[27, 42, 8, 4, 582, 61, 0],⟨areaIndex (2,3,8),true,(2207/10000)⟩⟩,
   .regular ⟨.polynomial 40,[574, 9],⟨areaIndex (0,2,4),true,(350663/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 38],⟨areaIndex (0,4,9),true,(5711/8000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(5711/8000)⟩, ⟨areaIndex (0,2,4),true,(350663/500000)⟩, ⟨areaIndex (2,3,8),true,(2207/10000)⟩,
   ⟨areaIndex (2,3,7),true,(153327/1000000)⟩, ⟨areaIndex (0,5,7),false,(625523/1000000)⟩, ⟨areaIndex (3,5,7),false,(654721/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(62591/500000)⟩, ⟨areaIndex (4,5,8),true,(106529/1000000)⟩, ⟨areaIndex (1,5,8),true,(263997/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(141743/1000000)⟩, ⟨areaIndex (3,7,8),true,(132959/1000000)⟩, ⟨areaIndex (4,7,8),true,(25369/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 42,[576, 10],⟨areaIndex (2,3,5),true,(732809/1000000)⟩⟩, .regular ⟨.polynomial 43,[577, 12],⟨areaIndex (2,4,5),true,(350663/500000)⟩⟩,
   .regular ⟨.polynomial 44,[606, 11, 571],⟨areaIndex (0,3,5),true,(327743/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 600, 567],⟨areaIndex (0,5,9),true,(348481/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 47, 50],⟨areaIndex (1,2,4),true,(413827/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 25, 581],⟨areaIndex (1,2,8),true,(330673/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 44, 27],⟨areaIndex (1,4,9),true,(227651/500000)⟩⟩, .regular ⟨.polynomial 49,[576, 17, 52],⟨areaIndex (3,5,7),true,(377597/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[9, 605, 63, 21, 559],⟨areaIndex (0,2,7),true,(114097/1000000)⟩⟩, .regular ⟨.polynomial 6,[624, 63, 10, 601, 558],⟨areaIndex (0,2,9),true,(97049/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[595, 587, 593, 8, 510],⟨areaIndex (2,4,9),true,(54169/500000)⟩⟩, .regular ⟨.polynomial 51,[10, 587, 13, 590, 36],⟨areaIndex (2,3,7),true,(153337/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(153337/1000000)⟩, ⟨areaIndex (2,4,9),true,(54169/500000)⟩, ⟨areaIndex (0,2,9),true,(97049/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114097/1000000)⟩, ⟨areaIndex (3,5,7),true,(377597/1000000)⟩, ⟨areaIndex (1,4,9),true,(227651/500000)⟩,
   ⟨areaIndex (1,2,8),true,(330673/1000000)⟩, ⟨areaIndex (1,2,4),true,(413827/1000000)⟩, ⟨areaIndex (0,5,9),true,(348481/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(327743/1000000)⟩, ⟨areaIndex (2,4,5),true,(350663/500000)⟩, ⟨areaIndex (2,3,5),true,(732809/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 52,[49, 582, 618, 5, 563],⟨areaIndex (1,3,4),true,(186391/1000000)⟩⟩, .regular ⟨.polynomial 53,[614, 34, 13, 24, 30],⟨areaIndex (4,8,9),true,(78599/500000)⟩⟩,
   .regular ⟨.polynomial 54,[626, 13, 11, 40, 561],⟨areaIndex (0,2,5),true,(192743/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 584, 12, 44, 515],⟨areaIndex (0,5,8),true,(17721/125000)⟩⟩,
   .regular ⟨.polynomial 56,[42, 8, 606, 595, 516],⟨areaIndex (1,5,7),true,(217999/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 586, 46, 590, 517],⟨areaIndex (4,5,8),true,(106531/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[29, 8, 594, 18, 59, 615, 34],⟨areaIndex (2,4,7),true,(446/3125)⟩⟩, .regular ⟨.polynomial 15,[598, 61, 595, 609, 48, 608, 569],⟨areaIndex (5,7,8),true,(37917/250000)⟩⟩,
   .regular ⟨.polynomial 57,[57, 49, 607, 5, 621, 46, 561],⟨areaIndex (0,1,8),true,(53071/250000)⟩⟩, .regular ⟨.polynomial 58,[8, 600, 44, 47, 610, 19, 521],⟨areaIndex (1,4,7),true,(14311/100000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 51, 593, 48, 609, 21, 563],⟨areaIndex (1,3,8),true,(94093/500000)⟩⟩, .regular ⟨.polynomial 63,[4, 592, 34, 22, 599, 596, 28],⟨areaIndex (2,4,8),true,(147061/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(147061/1000000)⟩, ⟨areaIndex (1,3,8),true,(94093/500000)⟩, ⟨areaIndex (1,4,7),true,(14311/100000)⟩,
   ⟨areaIndex (0,1,8),true,(53071/250000)⟩, ⟨areaIndex (5,7,8),true,(37917/250000)⟩, ⟨areaIndex (2,4,7),true,(446/3125)⟩,
   ⟨areaIndex (4,5,8),true,(106531/1000000)⟩, ⟨areaIndex (1,5,7),true,(217999/1000000)⟩, ⟨areaIndex (0,5,8),true,(17721/125000)⟩,
   ⟨areaIndex (0,2,5),true,(192743/1000000)⟩, ⟨areaIndex (4,8,9),true,(78599/500000)⟩, ⟨areaIndex (1,3,4),true,(186391/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 20,[639, 47, 25, 613, 61, 12, 573],⟨areaIndex (0,3,7),true,(177859/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 39, 25, 601, 15, 36, 582],⟨areaIndex (7,8,9),true,(13197/125000)⟩⟩,
   .regular ⟨.polynomial 60,[641, 47, 21, 623, 63, 601, 583],⟨areaIndex (1,7,9),true,(107277/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 628, 614],⟨areaIndex (0,1,4),true,(99571/250000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 42, 604],⟨areaIndex (0,2,8),true,(90623/250000)⟩⟩, .regular ⟨.polynomial 61,[633, 13, 598],⟨areaIndex (0,3,5),true,(40971/125000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 627, 52],⟨areaIndex (0,3,9),true,(106509/250000)⟩⟩, .regular ⟨.polynomial 64,[45, 628, 5],⟨areaIndex (0,8,9),true,(353971/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[47, 621, 20],⟨areaIndex (1,2,3),true,(74883/200000)⟩⟩, .regular ⟨.polynomial 62,[622, 6, 55],⟨areaIndex (1,3,9),true,(177727/500000)⟩⟩,
   .regular ⟨.polynomial 65,[621, 42, 16],⟨areaIndex (1,4,5),true,(57941/125000)⟩⟩, .regular ⟨.polynomial 30,[576, 16, 614],⟨areaIndex (4,5,7),false,(645857/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(645857/1000000)⟩, ⟨areaIndex (1,4,5),true,(57941/125000)⟩, ⟨areaIndex (1,3,9),true,(177727/500000)⟩,
   ⟨areaIndex (1,2,3),true,(74883/200000)⟩, ⟨areaIndex (0,8,9),true,(353971/1000000)⟩, ⟨areaIndex (0,3,9),true,(106509/250000)⟩,
   ⟨areaIndex (0,3,5),true,(40971/125000)⟩, ⟨areaIndex (0,2,8),true,(90623/250000)⟩, ⟨areaIndex (0,1,4),true,(99571/250000)⟩,
   ⟨areaIndex (1,7,9),true,(107277/1000000)⟩, ⟨areaIndex (7,8,9),true,(13197/125000)⟩, ⟨areaIndex (0,3,7),true,(177859/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 31,[615, 612, 16],⟨areaIndex (2,5,8),true,(84417/250000)⟩⟩, .regular ⟨.polynomial 32,[606, 47, 17],⟨areaIndex (3,5,7),true,(377627/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 49, 18],⟨areaIndex (4,5,7),true,(14387/40000)⟩⟩, .regular ⟨.polynomial 66,[37],⟨areaIndex (2,4,9),false,(149337/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (1,2,5),true,(74883/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[602, 628, 642, 20, 26, 0, 582],⟨areaIndex (2,5,8),false,(115659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[603, 629, 643, 21, 11, 8, 612],⟨areaIndex (3,8,9),true,(170501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[542, 619, 57, 34, 649, 628, 614],⟨areaIndex (3,4,7),true,(631/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[543, 620, 58, 35, 13, 627, 1],⟨areaIndex (3,7,9),true,(15521/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[544, 621, 59, 36, 45, 34, 31],⟨areaIndex (4,7,9),true,(205039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[600, 615, 30, 650, 52, 635, 29],⟨areaIndex (1,7,8),true,(13701/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[64, 58, 61, 648, 599, 51],⟨areaIndex (0,5,8),false,(4933/8000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(4933/8000)⟩, ⟨areaIndex (1,7,8),true,(13701/125000)⟩, ⟨areaIndex (4,7,9),true,(205039/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(15521/100000)⟩, ⟨areaIndex (3,4,7),true,(631/5000)⟩, ⟨areaIndex (3,8,9),true,(170501/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(115659/200000)⟩, ⟨areaIndex (1,2,5),true,(74883/200000)⟩, ⟨areaIndex (2,4,9),false,(149337/500000)⟩,
   ⟨areaIndex (4,5,7),true,(14387/40000)⟩, ⟨areaIndex (3,5,7),true,(377627/1000000)⟩, ⟨areaIndex (2,5,8),true,(84417/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[65, 59, 62, 649, 48, 2],⟨areaIndex (4,8,9),true,(157201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,2, false⟩,[600, 3, 646, 62, 50, 39],⟨areaIndex (0,2,7),true,(57049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[601, 4, 647, 63, 601],⟨areaIndex (0,4,7),false,(291049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[602, 2, 19, 652, 602],⟨areaIndex (0,8,9),false,(39371/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 26, 649, 66, 667, 46, 644],⟨areaIndex (1,2,7),true,(16011/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[603, 41, 642, 0, 32, 24, 657],⟨areaIndex (0,7,8),true,(38867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[600, 9, 27, 643, 26, 660, 54],⟨areaIndex (0,4,7),true,(362753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[601, 10, 28, 644, 667, 25, 51],⟨areaIndex (0,5,7),true,(162529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[602, 11, 29, 645, 643, 627, 7],⟨areaIndex (4,7,8),true,(101481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[602, 39, 65, 644, 646, 13, 19],⟨areaIndex (3,7,8),true,(16621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[558, 627, 21, 60, 43, 28],⟨areaIndex (0,5,8),true,(35447/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[559, 628, 22, 61, 18, 649],⟨areaIndex (1,5,8),true,(132011/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(132011/500000)⟩, ⟨areaIndex (0,5,8),true,(35447/250000)⟩, ⟨areaIndex (3,7,8),true,(16621/125000)⟩,
   ⟨areaIndex (4,7,8),true,(101481/1000000)⟩, ⟨areaIndex (0,5,7),true,(162529/1000000)⟩, ⟨areaIndex (0,4,7),true,(362753/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(38867/250000)⟩, ⟨areaIndex (1,2,7),true,(16011/125000)⟩, ⟨areaIndex (0,8,9),false,(39371/62500)⟩,
   ⟨areaIndex (0,4,7),false,(291049/500000)⟩, ⟨areaIndex (0,2,7),true,(57049/500000)⟩, ⟨areaIndex (4,8,9),true,(157201/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[560, 629, 23, 62, 58, 633],⟨areaIndex (4,5,8),true,(53267/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[602, 22, 640, 42, 676, 33, 673],⟨areaIndex (0,1,7),true,(25041/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[603, 23, 641, 43, 562, 635],⟨areaIndex (3,5,7),false,(40917/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[21, 43, 639, 642, 619, 15],⟨areaIndex (0,5,7),false,(312757/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[22, 44, 640, 643, 613, 29, 651],⟨areaIndex (1,4,7),false,(13651/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[23, 45, 641, 644, 64, 67],⟨areaIndex (2,3,7),true,(153341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[30, 46, 9, 5, 651, 65, 0],⟨areaIndex (2,3,8),true,(110359/500000)⟩⟩, .regular ⟨.polynomial 40,[643, 10],⟨areaIndex (0,2,4),true,(701331/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 42],⟨areaIndex (0,4,9),true,(713907/1000000)⟩⟩, .regular ⟨.polynomial 42,[645, 11],⟨areaIndex (2,3,5),true,(366409/500000)⟩⟩,
   .regular ⟨.polynomial 43,[646, 13],⟨areaIndex (2,4,5),true,(701331/1000000)⟩⟩, .regular ⟨.polynomial 67,[21, 46, 5],⟨areaIndex (0,2,3),true,(222649/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(222649/500000)⟩, ⟨areaIndex (2,4,5),true,(701331/1000000)⟩, ⟨areaIndex (2,3,5),true,(366409/500000)⟩,
   ⟨areaIndex (0,4,9),true,(713907/1000000)⟩, ⟨areaIndex (0,2,4),true,(701331/1000000)⟩, ⟨areaIndex (2,3,8),true,(110359/500000)⟩,
   ⟨areaIndex (2,3,7),true,(153341/1000000)⟩, ⟨areaIndex (1,4,7),false,(13651/31250)⟩, ⟨areaIndex (0,5,7),false,(312757/500000)⟩,
   ⟨areaIndex (3,5,7),false,(40917/62500)⟩, ⟨areaIndex (0,1,7),true,(25041/200000)⟩, ⟨areaIndex (4,5,8),true,(53267/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 44,[676, 13, 641],⟨areaIndex (0,3,5),true,(81947/250000)⟩⟩, .regular ⟨.polynomial 68,[22, 674, 16],⟨areaIndex (0,7,8),false,(387617/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[18, 671, 638],⟨areaIndex (0,5,9),true,(348529/1000000)⟩⟩, .regular ⟨.polynomial 46,[22, 53, 56],⟨areaIndex (1,2,4),true,(206959/500000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 29, 652],⟨areaIndex (1,2,8),true,(41337/125000)⟩⟩, .regular ⟨.polynomial 3,[664, 17, 16],⟨areaIndex (1,4,5),true,(115889/250000)⟩⟩,
   .regular ⟨.polynomial 48,[56, 51, 32],⟨areaIndex (1,4,9),true,(227713/500000)⟩⟩, .regular ⟨.polynomial 49,[648, 21, 59],⟨areaIndex (3,5,7),true,(94409/250000)⟩⟩,
   .regular ⟨.polynomial 69,[649, 37, 643],⟨areaIndex (3,5,9),true,(356501/1000000)⟩⟩, .regular ⟨.polynomial 50,[696, 687, 53, 9, 638],⟨areaIndex (0,1,3),true,(230611/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[697, 13, 54, 72, 639],⟨areaIndex (0,1,9),true,(119157/1000000)⟩⟩, .regular ⟨.polynomial 5,[15, 680, 73, 28, 634],⟨areaIndex (0,2,7),true,(22821/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(22821/200000)⟩, ⟨areaIndex (0,1,9),true,(119157/1000000)⟩, ⟨areaIndex (0,1,3),true,(230611/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(356501/1000000)⟩, ⟨areaIndex (3,5,7),true,(94409/250000)⟩, ⟨areaIndex (1,4,9),true,(227713/500000)⟩,
   ⟨areaIndex (1,4,5),true,(115889/250000)⟩, ⟨areaIndex (1,2,8),true,(41337/125000)⟩, ⟨areaIndex (1,2,4),true,(206959/500000)⟩,
   ⟨areaIndex (0,5,9),true,(348529/1000000)⟩, ⟨areaIndex (0,7,8),false,(387617/1000000)⟩, ⟨areaIndex (0,3,5),true,(81947/250000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 7,[669, 661, 667, 13, 584],⟨areaIndex (2,4,9),true,(108339/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 661, 18, 664, 43],⟨areaIndex (2,3,7),true,(30669/200000)⟩⟩,
   .regular ⟨.polynomial 52,[58, 656, 692, 7, 637],⟨areaIndex (1,3,4),true,(186453/1000000)⟩⟩, .regular ⟨.polynomial 53,[688, 41, 18, 30, 36],⟨areaIndex (4,8,9),true,(78609/500000)⟩⟩,
   .regular ⟨.polynomial 54,[700, 18, 15, 47, 635],⟨areaIndex (0,2,5),true,(7711/40000)⟩⟩, .regular ⟨.polynomial 55,[0, 658, 16, 52, 589],⟨areaIndex (0,5,8),true,(70899/500000)⟩⟩,
   .regular ⟨.polynomial 56,[49, 10, 680, 669, 590],⟨areaIndex (1,5,7),true,(218033/1000000)⟩⟩, .regular ⟨.polynomial 70,[50, 22, 668, 63, 683, 694, 648],⟨areaIndex (1,5,9),true,(219531/500000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 82, 668, 23, 68, 689, 40],⟨areaIndex (2,4,7),true,(71371/500000)⟩⟩, .regular ⟨.polynomial 15,[672, 70, 669, 683, 56, 682, 643],⟨areaIndex (5,7,8),true,(151683/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[66, 57, 681, 5, 695, 53, 635],⟨areaIndex (0,1,8),true,(53097/250000)⟩⟩, .regular ⟨.polynomial 58,[8, 674, 51, 54, 684, 24, 595],⟨areaIndex (1,4,7),true,(229/1600)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(229/1600)⟩, ⟨areaIndex (0,1,8),true,(53097/250000)⟩, ⟨areaIndex (5,7,8),true,(151683/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(71371/500000)⟩, ⟨areaIndex (1,5,9),true,(219531/500000)⟩, ⟨areaIndex (1,5,7),true,(218033/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(70899/500000)⟩, ⟨areaIndex (0,2,5),true,(7711/40000)⟩, ⟨areaIndex (4,8,9),true,(78609/500000)⟩,
   ⟨areaIndex (1,3,4),true,(186453/1000000)⟩, ⟨areaIndex (2,3,7),true,(30669/200000)⟩, ⟨areaIndex (2,4,9),true,(108339/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 59,[9, 59, 667, 55, 683, 26, 637],⟨areaIndex (1,3,8),true,(188221/1000000)⟩⟩, .regular ⟨.polynomial 63,[4, 666, 40, 27, 673, 670, 34],⟨areaIndex (2,4,8),true,(73541/500000)⟩⟩,
   .regular ⟨.polynomial 20,[713, 54, 30, 687, 70, 12, 647],⟨areaIndex (0,3,7),true,(177907/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 45, 30, 675, 89, 42, 656],⟨areaIndex (7,8,9),true,(105589/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[715, 54, 24, 697, 72, 675, 657],⟨areaIndex (1,7,9),true,(107311/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 702, 688],⟨areaIndex (0,1,4),true,(99597/250000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 3, 16],⟨areaIndex (0,2,3),true,(445357/1000000)⟩⟩, .regular ⟨.polynomial 72,[660, 48, 10],⟨areaIndex (0,2,7),false,(188041/500000)⟩⟩,
   .regular ⟨.polynomial 73,[661, 35, 64],⟨areaIndex (0,2,9),false,(58293/125000)⟩⟩, .regular ⟨.polynomial 24,[21, 51, 681],⟨areaIndex (0,2,8),true,(362573/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[710, 16, 675],⟨areaIndex (0,3,5),true,(163899/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 704, 62],⟨areaIndex (0,3,9),true,(426117/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(426117/1000000)⟩, ⟨areaIndex (0,3,5),true,(163899/500000)⟩, ⟨areaIndex (0,2,8),true,(362573/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(58293/125000)⟩, ⟨areaIndex (0,2,7),false,(188041/500000)⟩, ⟨areaIndex (0,2,3),true,(445357/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(99597/250000)⟩, ⟨areaIndex (1,7,9),true,(107311/1000000)⟩, ⟨areaIndex (7,8,9),true,(105589/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(177907/1000000)⟩, ⟨areaIndex (2,4,8),true,(73541/500000)⟩, ⟨areaIndex (1,3,8),true,(188221/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 64,[54, 705, 8],⟨areaIndex (0,8,9),true,(354057/1000000)⟩⟩, .regular ⟨.polynomial 27,[56, 698, 23],⟨areaIndex (1,2,3),true,(374433/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[57, 14, 17],⟨areaIndex (1,2,4),true,(82791/200000)⟩⟩, .regular ⟨.polynomial 62,[700, 10, 66],⟨areaIndex (1,3,9),true,(355521/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[65, 11, 12],⟨areaIndex (1,8,9),true,(80627/250000)⟩⟩, .regular ⟨.polynomial 30,[654, 20, 692],⟨areaIndex (4,5,7),false,(129167/200000)⟩⟩,
   .regular ⟨.polynomial 31,[693, 690, 20],⟨areaIndex (2,5,8),true,(337683/1000000)⟩⟩, .regular ⟨.polynomial 32,[684, 57, 21],⟨areaIndex (3,5,7),true,(377651/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[55, 59, 22],⟨areaIndex (4,5,7),true,(179849/500000)⟩⟩, .regular ⟨.polynomial 66,[46],⟨areaIndex (2,4,9),false,(298669/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8],⟨areaIndex (1,2,5),true,(374433/1000000)⟩⟩, .regular ⟨.polynomial 75,[48],⟨areaIndex (2,3,4),false,(298669/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(298669/1000000)⟩, ⟨areaIndex (1,2,5),true,(374433/1000000)⟩, ⟨areaIndex (2,4,9),false,(298669/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(179849/500000)⟩, ⟨areaIndex (3,5,7),true,(377651/1000000)⟩, ⟨areaIndex (2,5,8),true,(337683/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(129167/200000)⟩, ⟨areaIndex (1,8,9),true,(80627/250000)⟩, ⟨areaIndex (1,3,9),true,(355521/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(82791/200000)⟩, ⟨areaIndex (1,2,3),true,(374433/1000000)⟩, ⟨areaIndex (0,8,9),true,(354057/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[681, 707, 721, 25, 31, 1, 661],⟨areaIndex (2,5,8),false,(36143/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[682, 708, 722, 26, 13, 9, 691],⟨areaIndex (3,8,9),true,(4263/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,2, true⟩,[679, 29, 67, 38, 684, 671],⟨areaIndex (1,2,7),false,(103209/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,9, true⟩,[680, 30, 68, 39, 18, 5],⟨areaIndex (2,7,9),false,(1011/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,1, true⟩,[623, 700, 70, 40, 686, 663],⟨areaIndex (0,1,7),false,(89231/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[624, 701, 71, 41, 731, 710, 696],⟨areaIndex (3,4,7),true,(126203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[625, 702, 72, 42, 18, 709, 4],⟨areaIndex (3,7,9),true,(77613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[626, 703, 73, 43, 58, 42, 39],⟨areaIndex (4,7,9),true,(205049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[682, 697, 38, 732, 66, 717, 37],⟨areaIndex (1,7,8),true,(54807/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,5, false⟩,[78, 72, 75, 730, 681, 65],⟨areaIndex (0,5,8),false,(154153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[79, 73, 76, 731, 5, 65],⟨areaIndex (1,7,8),false,(74477/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[80, 74, 77, 732, 62, 3],⟨areaIndex (4,8,9),true,(7861/50000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(7861/50000)⟩, ⟨areaIndex (1,7,8),false,(74477/200000)⟩, ⟨areaIndex (0,5,8),false,(154153/250000)⟩,
   ⟨areaIndex (1,7,8),true,(54807/500000)⟩, ⟨areaIndex (4,7,9),true,(205049/1000000)⟩, ⟨areaIndex (3,7,9),true,(77613/500000)⟩,
   ⟨areaIndex (3,4,7),true,(126203/1000000)⟩, ⟨areaIndex (0,1,7),false,(89231/200000)⟩, ⟨areaIndex (2,7,9),false,(1011/4000)⟩,
   ⟨areaIndex (1,2,7),false,(103209/250000)⟩, ⟨areaIndex (3,8,9),true,(4263/25000)⟩, ⟨areaIndex (2,5,8),false,(36143/62500)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,5,9, true⟩,[81, 75, 78, 733, 57, 636, 696],⟨areaIndex (5,8,9),false,(101123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[684, 5, 730, 78, 739, 686],⟨areaIndex (0,3,7),false,(491101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[685, 6, 731, 79, 685],⟨areaIndex (0,4,7),false,(72761/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,3, true⟩,[686, 7, 732, 80, 693, 15, 718],⟨areaIndex (2,3,7),false,(16639/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[687, 4, 27, 737, 687],⟨areaIndex (0,8,9),false,(629917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 37, 734, 83, 752, 60, 729],⟨areaIndex (1,2,7),true,(128093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[688, 52, 727, 0, 43, 32, 742],⟨areaIndex (0,7,8),true,(9719/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[685, 12, 38, 728, 37, 745, 70],⟨areaIndex (0,4,7),true,(362783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[686, 13, 39, 729, 752, 33, 65],⟨areaIndex (0,5,7),true,(20319/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[687, 14, 40, 730, 728, 712, 9],⟨areaIndex (4,7,8),true,(25371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[687, 81, 82, 729, 731, 16, 26],⟨areaIndex (3,7,8),true,(33243/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[643, 27, 722, 57, 24, 733],⟨areaIndex (1,5,7),true,(218047/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(218047/1000000)⟩, ⟨areaIndex (3,7,8),true,(33243/250000)⟩, ⟨areaIndex (4,7,8),true,(25371/250000)⟩,
   ⟨areaIndex (0,5,7),true,(20319/125000)⟩, ⟨areaIndex (0,4,7),true,(362783/1000000)⟩, ⟨areaIndex (0,7,8),true,(9719/62500)⟩,
   ⟨areaIndex (1,2,7),true,(128093/1000000)⟩, ⟨areaIndex (0,8,9),false,(629917/1000000)⟩, ⟨areaIndex (2,3,7),false,(16639/40000)⟩,
   ⟨areaIndex (0,4,7),false,(72761/125000)⟩, ⟨areaIndex (0,3,7),false,(491101/1000000)⟩, ⟨areaIndex (5,8,9),false,(101123/250000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[644, 713, 29, 77, 644],⟨areaIndex (2,3,8),false,(476317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[645, 714, 30, 78, 730, 686],⟨areaIndex (2,4,8),false,(418877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[646, 715, 31, 79, 75, 719],⟨areaIndex (4,5,8),true,(13317/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[688, 30, 726, 54, 762, 45, 759],⟨areaIndex (0,1,7),true,(3913/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[689, 31, 727, 55, 648, 721],⟨areaIndex (3,5,7),false,(654649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[28, 55, 725, 728, 705, 19],⟨areaIndex (0,5,7),false,(62551/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[29, 56, 726, 729, 699, 72, 737],⟨areaIndex (1,4,7),false,(436823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[30, 57, 727, 730, 81, 84],⟨areaIndex (2,3,7),true,(153347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 58, 9, 721, 735, 729, 727],⟨areaIndex (2,8,9),true,(6539/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[39, 59, 11, 6, 738, 83, 1],⟨areaIndex (2,3,8),true,(220727/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(220727/1000000)⟩, ⟨areaIndex (2,8,9),true,(6539/50000)⟩, ⟨areaIndex (2,3,7),true,(153347/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(436823/1000000)⟩, ⟨areaIndex (0,5,7),false,(62551/100000)⟩, ⟨areaIndex (3,5,7),false,(654649/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(3913/31250)⟩, ⟨areaIndex (4,5,8),true,(13317/125000)⟩, ⟨areaIndex (2,4,8),false,(418877/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(476317/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(252732311211/500000000000)⟩, ⟨areaIndex (0,1,3),true,(230611/1000000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩,
   ⟨areaIndex (0,1,4),true,(99597/250000)⟩, ⟨areaIndex (0,1,7),true,(3913/31250)⟩, ⟨areaIndex (0,1,7),false,(89231/200000)⟩,
   ⟨areaIndex (0,1,8),true,(53097/250000)⟩, ⟨areaIndex (0,1,8),false,(264289/500000)⟩, ⟨areaIndex (0,1,9),true,(119157/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(2501436201/4000000000)⟩, ⟨areaIndex (0,2,3),true,(445357/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(7711/40000)⟩, ⟨areaIndex (0,2,7),true,(22821/200000)⟩, ⟨areaIndex (0,2,7),false,(188041/500000)⟩,
   ⟨areaIndex (0,2,8),false,(128001/200000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,7),false,(491101/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(362783/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(72761/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(713907/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(20319/125000)⟩, ⟨areaIndex (0,5,7),false,(62551/100000)⟩, ⟨areaIndex (0,5,9),true,(348529/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(9719/62500)⟩, ⟨areaIndex (0,7,8),false,(387617/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(374433/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(82791/200000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(374433/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(128093/1000000)⟩, ⟨areaIndex (1,2,7),false,(103209/250000)⟩, ⟨areaIndex (1,2,8),true,(41337/125000)⟩,
   ⟨areaIndex (1,2,8),false,(63971/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(186453/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(188221/1000000)⟩, ⟨areaIndex (1,3,9),true,(355521/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,7),false,(436823/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(218047/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(128001/200000)⟩, ⟨areaIndex (1,5,9),true,(219531/500000)⟩, ⟨areaIndex (1,5,9),false,(187410055519/200000000000)⟩,
   ⟨areaIndex (1,7,8),true,(54807/500000)⟩, ⟨areaIndex (1,7,8),false,(74477/200000)⟩, ⟨areaIndex (1,7,9),true,(107311/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(80627/250000)⟩, ⟨areaIndex (1,8,9),false,(700489/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(298669/1000000)⟩, ⟨areaIndex (2,3,5),true,(366409/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(153347/1000000)⟩, ⟨areaIndex (2,3,7),false,(16639/40000)⟩, ⟨areaIndex (2,3,8),true,(220727/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(476317/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,4,8),true,(73541/500000)⟩,
   ⟨areaIndex (2,4,8),false,(418877/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(337683/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),false,(1011/4000)⟩, ⟨areaIndex (2,8,9),true,(6539/50000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(377651/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(356501/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(33243/250000)⟩, ⟨areaIndex (3,7,8),false,(6143/20000)⟩,
   ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (4,7,8),true,(25371/250000)⟩, ⟨areaIndex (4,7,9),true,(205049/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(151683/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),false,(101123/250000)⟩]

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
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hsub : exported.all (state57.contains) = true := by decide +kernel
  intro e he
  exact hb58 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmppStage2
