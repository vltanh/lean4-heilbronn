module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7474/15625)), ((21139/200000),(201211/500000)), ((606759/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((606759/1000000),(881577/1000000)), ((641527/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((351993/1000000),(368623/500000)), ((145803/1000000),(21461/40000)), ((275163/1000000),(130777/200000)), ((500069/1000000),(219543/250000)), ((761263/1000000),(1)), ((119863/1000000),(66537/100000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(225684869/390625000)⟩, ⟨areaIndex (4,5,9),false,(199794918/244140625)⟩, ⟨areaIndex (3,5,9),false,(809339541/1000000000)⟩,
   ⟨areaIndex (2,5,8),false,(15702641789/25000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,8),false,(85169730963/125000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(93360548881/125000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(493452411/781250000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(278441698393/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(156813675337/250000000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(131087702599/1000000000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(17970459609/125000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(606759/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(207434006141/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(20719254279/125000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (225684869/390625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (199794918/244140625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (809339541/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (15702641789/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (85169730963/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (93360548881/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (493452411/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (278441698393/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (156813675337/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (131087702599/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (17970459609/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (606759/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (207434006141/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (20719254279/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (4,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 2 4 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 1 3 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 2 3 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 4 3 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 5 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 2 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 1 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 8 3 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 8 4 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 5 0 2 4 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 5 0 4 8 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 0 1 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 0 3 4 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 1 2 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 1 3 4 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 2 3 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 2 4 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 2 4 5 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 8 3 4 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 7 9 0 2 4 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 4 5 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,2,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,2,3,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,7,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (4,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (5,7,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((-1),[(0,3,8),(3,7,8)]), ((-1023/1000),[(0,3,8)]), ((1023/1000),[(0,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 0) (c := 1) (d := 7) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation53 : Relation := .fan (0,2,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,3,5) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,5,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,5,9) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (4,5,7) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 4 2 3 5 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 4 7 2 3 5 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 4 7 3 5 8 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 7 8 2 3 5 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 9 0 3 5 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,2,3,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,3,5,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (3,5,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 17],⟨areaIndex (3,7,8),false,(20949/100000)⟩⟩, .regular ⟨.polynomial 1,[3, 27, 19],⟨areaIndex (3,8,9),false,(21867/50000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 21],⟨areaIndex (4,7,9),false,(11159/25000)⟩⟩, .regular ⟨.polynomial 3,[69, 58, 66, 62, 19],⟨areaIndex (0,2,5),true,(130419/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 44, 52, 45, 13],⟨areaIndex (2,5,9),true,(55283/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 39, 43, 41, 8],⟨areaIndex (2,4,7),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 28, 60, 45, 16],⟨areaIndex (2,4,8),true,(38977/250000)⟩⟩, .regular ⟨.polynomial 7,[66, 28, 62, 44, 11],⟨areaIndex (0,4,9),true,(31693/62500)⟩⟩,
   .regular ⟨.polynomial 8,[62, 29, 0, 30, 18],⟨areaIndex (4,8,9),true,(143961/1000000)⟩⟩, .regular ⟨.polynomial 9,[72, 30, 64, 53, 14],⟨areaIndex (0,5,9),true,(40333/250000)⟩⟩,
   .regular ⟨.polynomial 10,[56, 29, 54, 37, 12],⟨areaIndex (1,5,7),true,(84031/500000)⟩⟩, .regular ⟨.polynomial 11,[57, 29, 55, 37, 13],⟨areaIndex (1,5,8),true,(124113/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(124113/500000)⟩, ⟨areaIndex (1,5,7),true,(84031/500000)⟩, ⟨areaIndex (0,5,9),true,(40333/250000)⟩,
   ⟨areaIndex (4,8,9),true,(143961/1000000)⟩, ⟨areaIndex (0,4,9),true,(31693/62500)⟩, ⟨areaIndex (2,4,8),true,(38977/250000)⟩,
   ⟨areaIndex (2,4,7),true,(58263/500000)⟩, ⟨areaIndex (2,5,9),true,(55283/500000)⟩, ⟨areaIndex (0,2,5),true,(130419/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(11159/25000)⟩, ⟨areaIndex (3,8,9),false,(21867/50000)⟩, ⟨areaIndex (3,7,8),false,(20949/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 31, 7, 39, 14],⟨areaIndex (2,5,7),true,(117861/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 31, 39, 34, 15],⟨areaIndex (4,5,8),true,(22361/200000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 39, 58, 54, 20],⟨areaIndex (2,5,9),true,(16059/125000)⟩⟩, .regular ⟨.polynomial 15,[55, 36, 0, 43, 17],⟨areaIndex (2,4,9),true,(94509/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 33, 7, 35, 16],⟨areaIndex (4,7,9),true,(26977/200000)⟩⟩, .regular ⟨.polynomial 17,[40, 74, 36, 76, 0, 13, 18],⟨areaIndex (0,2,7),true,(24431/200000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 72, 44, 82, 6, 74, 28],⟨areaIndex (1,3,8),true,(70521/500000)⟩⟩, .regular ⟨.polynomial 19,[60, 73, 45, 78, 54, 75, 29],⟨areaIndex (2,3,8),true,(103801/500000)⟩⟩,
   .regular ⟨.polynomial 20,[46, 12, 38, 76, 45, 74, 18],⟨areaIndex (0,4,5),true,(86781/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 2, 55, 67, 56, 66, 30],⟨areaIndex (5,7,8),true,(36349/250000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 73, 55, 68, 7, 67, 28],⟨areaIndex (2,5,7),true,(136701/1000000)⟩⟩, .regular ⟨.polynomial 23,[88, 17, 68, 82, 85, 65, 31],⟨areaIndex (0,3,7),true,(56321/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(56321/500000)⟩, ⟨areaIndex (2,5,7),true,(136701/1000000)⟩, ⟨areaIndex (5,7,8),true,(36349/250000)⟩,
   ⟨areaIndex (0,4,5),true,(86781/250000)⟩, ⟨areaIndex (2,3,8),true,(103801/500000)⟩, ⟨areaIndex (1,3,8),true,(70521/500000)⟩,
   ⟨areaIndex (0,2,7),true,(24431/200000)⟩, ⟨areaIndex (4,7,9),true,(26977/200000)⟩, ⟨areaIndex (2,4,9),true,(94509/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(16059/125000)⟩, ⟨areaIndex (4,5,8),true,(22361/200000)⟩, ⟨areaIndex (2,5,7),true,(117861/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51, 56, 43, 4, 49, 58, 27],⟨areaIndex (3,7,9),true,(43701/250000)⟩⟩, .regular ⟨.polynomial 25,[48, 57, 44, 18, 46, 59, 28],⟨areaIndex (4,7,9),true,(3343/20000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 52, 80, 67, 84, 57, 38],⟨areaIndex (2,4,8),true,(6677/40000)⟩⟩, .regular ⟨.polynomial 27,[81, 52, 79, 58, 19, 53, 39],⟨areaIndex (4,8,9),true,(78197/500000)⟩⟩,
   .regular ⟨.polynomial 28,[93, 14, 74, 82, 91, 57, 40],⟨areaIndex (1,4,8),true,(4893/50000)⟩⟩, .regular ⟨.polynomial 29,[85, 47, 58, 19, 83, 54, 30],⟨areaIndex (0,3,8),true,(73107/500000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 74, 73, 15, 79, 49, 30],⟨areaIndex (1,2,7),true,(11041/100000)⟩⟩, .regular ⟨.polynomial 31,[78, 50, 61, 75, 76, 52, 33],⟨areaIndex (1,4,7),true,(13047/100000)⟩⟩,
   .regular ⟨.polynomial 32,[56, 17, 66, 57, 12, 51, 32],⟨areaIndex (2,3,7),true,(165809/1000000)⟩⟩, .regular ⟨.polynomial 33,[53, 18, 67, 54, 6, 52, 33],⟨areaIndex (2,4,7),true,(159261/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[55, 68, 19, 54, 18, 12, 38],⟨areaIndex (7,8,9),true,(102351/1000000)⟩⟩, .regular ⟨.polynomial 35,[66, 0, 60, 55, 63, 13, 36],⟨areaIndex (3,7,8),true,(107021/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(107021/1000000)⟩, ⟨areaIndex (7,8,9),true,(102351/1000000)⟩, ⟨areaIndex (2,4,7),true,(159261/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(165809/1000000)⟩, ⟨areaIndex (1,4,7),true,(13047/100000)⟩, ⟨areaIndex (1,2,7),true,(11041/100000)⟩,
   ⟨areaIndex (0,3,8),true,(73107/500000)⟩, ⟨areaIndex (1,4,8),true,(4893/50000)⟩, ⟨areaIndex (4,8,9),true,(78197/500000)⟩,
   ⟨areaIndex (2,4,8),true,(6677/40000)⟩, ⟨areaIndex (4,7,9),true,(3343/20000)⟩, ⟨areaIndex (3,7,9),true,(43701/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[95, 55, 15, 69, 32, 10, 40],⟨areaIndex (0,7,9),true,(25071/200000)⟩⟩, .regular ⟨.polynomial 37,[16, 2, 23, 0, 91, 56, 34],⟨areaIndex (0,5,8),true,(130371/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 91, 72],⟨areaIndex (0,2,8),true,(61631/200000)⟩⟩, .regular ⟨.polynomial 39,[15, 2, 14],⟨areaIndex (0,3,9),true,(412801/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 85, 7],⟨areaIndex (1,2,3),true,(369219/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 75, 19],⟨areaIndex (2,5,8),true,(375097/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[68, 6, 20],⟨areaIndex (3,5,7),true,(345417/1000000)⟩⟩, .regular ⟨.polynomial 43,[45, 18, 62],⟨areaIndex (3,5,7),false,(16923/31250)⟩⟩,
   .regular ⟨.polynomial 44,[30, 64, 22],⟨areaIndex (4,5,7),true,(350201/1000000)⟩⟩, .regular ⟨.polynomial 45,[23, 64, 10],⟨areaIndex (5,8,9),true,(340747/1000000)⟩⟩,
   .support 46 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [16, 45] ⟨areaIndex (0,7,8),true,(7267/62500)⟩, .regular ⟨.polynomial 47,[6],⟨areaIndex (1,2,5),true,(369219/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(369219/1000000)⟩, ⟨areaIndex (0,7,8),true,(7267/62500)⟩, ⟨areaIndex (5,8,9),true,(340747/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(350201/1000000)⟩, ⟨areaIndex (3,5,7),false,(16923/31250)⟩, ⟨areaIndex (3,5,7),true,(345417/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(375097/1000000)⟩, ⟨areaIndex (1,2,3),true,(369219/1000000)⟩, ⟨areaIndex (0,3,9),true,(412801/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(61631/200000)⟩, ⟨areaIndex (0,5,8),true,(130371/1000000)⟩, ⟨areaIndex (0,7,9),true,(25071/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[27],⟨areaIndex (0,2,5),true,(86781/250000)⟩⟩, .regular ⟨.polynomial 49,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 49,[91],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[64, 85, 4, 33, 107, 93, 80],⟨areaIndex (3,4,7),true,(51639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[63, 27, 15, 28, 118, 11, 100],⟨areaIndex (1,2,7),true,(136989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[63, 39, 15, 107, 68, 67],⟨areaIndex (0,2,8),false,(741881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[64, 40, 16, 108, 119, 101, 100],⟨areaIndex (1,3,8),true,(109911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[65, 41, 17, 109, 117, 23, 44],⟨areaIndex (1,7,8),true,(27073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[66, 42, 18, 110, 116, 98, 97],⟨areaIndex (2,3,8),true,(230127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,4, false⟩,[67, 43, 19, 111, 116, 96],⟨areaIndex (2,4,8),true,(170613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[68, 44, 20, 112, 34, 6, 15],⟨areaIndex (3,7,8),true,(133649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[69, 45, 21, 113, 19, 87, 84],⟨areaIndex (3,8,9),true,(211117/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(211117/1000000)⟩, ⟨areaIndex (3,7,8),true,(133649/1000000)⟩, ⟨areaIndex (2,4,8),true,(170613/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(230127/1000000)⟩, ⟨areaIndex (1,7,8),true,(27073/250000)⟩, ⟨areaIndex (1,3,8),true,(109911/500000)⟩,
   ⟨areaIndex (0,2,8),false,(741881/1000000)⟩, ⟨areaIndex (1,2,7),true,(136989/1000000)⟩, ⟨areaIndex (3,4,7),true,(51639/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(86781/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[69, 27, 105, 7, 121, 21, 30],⟨areaIndex (0,7,8),true,(26467/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[70, 28, 106, 8, 32, 3, 90],⟨areaIndex (4,7,8),true,(104561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[69, 96, 6, 9, 109, 104, 91],⟨areaIndex (3,4,7),true,(3331/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 20, 40, 30, 129, 128, 126],⟨areaIndex (0,1,7),true,(104793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[14, 90, 22, 7, 14],⟨areaIndex (2,5,8),false,(583873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[69, 51, 23, 7, 16, 44],⟨areaIndex (0,5,8),true,(191719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 44, 100, 43, 106, 91, 6],⟨areaIndex (3,7,9),true,(108191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[2, 45, 101, 44, 51, 88, 39],⟨areaIndex (4,7,9),true,(40897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[24, 46, 9, 94, 108, 53, 101],⟨areaIndex (2,8,9),true,(50877/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[71, 88, 2, 26, 71],⟨areaIndex (3,5,7),false,(249979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[72, 89, 3, 27, 19, 71],⟨areaIndex (4,5,7),false,(135173/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[73, 25, 11, 97, 21, 111],⟨areaIndex (2,3,8),false,(102557/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(102557/250000)⟩, ⟨areaIndex (4,5,7),false,(135173/250000)⟩, ⟨areaIndex (3,5,7),false,(249979/500000)⟩,
   ⟨areaIndex (2,8,9),true,(50877/500000)⟩, ⟨areaIndex (4,7,9),true,(40897/200000)⟩, ⟨areaIndex (3,7,9),true,(108191/500000)⟩,
   ⟨areaIndex (0,5,8),true,(191719/1000000)⟩, ⟨areaIndex (2,5,8),false,(583873/1000000)⟩, ⟨areaIndex (0,1,7),true,(104793/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3331/31250)⟩, ⟨areaIndex (4,7,8),true,(104561/1000000)⟩, ⟨areaIndex (0,7,8),true,(26467/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[74, 26, 12, 98, 114, 76, 56],⟨areaIndex (2,4,8),false,(174199/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[75, 27, 13, 99, 75],⟨areaIndex (3,8,9),false,(375593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[76, 28, 14, 100, 105, 95],⟨areaIndex (4,5,8),true,(118901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[4, 53, 13, 0, 117, 116, 42],⟨areaIndex (2,3,8),true,(4803/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 54, 14, 1, 104, 101, 9],⟨areaIndex (3,8,9),true,(47271/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[78, 96, 9, 32, 136, 28, 134],⟨areaIndex (0,2,7),true,(107441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[79, 97, 10, 33, 79],⟨areaIndex (4,5,7),false,(4167/8000)⟩⟩, .regular ⟨.polynomial 50,[113, 20],⟨areaIndex (2,3,5),true,(733499/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[114, 18],⟨areaIndex (2,4,5),true,(704411/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 46],⟨areaIndex (3,5,9),true,(14857/20000)⟩⟩,
   .regular ⟨.polynomial 0,[84, 47],⟨areaIndex (3,7,8),false,(200139/1000000)⟩⟩, .regular ⟨.polynomial 52,[21, 48],⟨areaIndex (4,5,9),true,(356881/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(356881/500000)⟩, ⟨areaIndex (3,7,8),false,(200139/1000000)⟩, ⟨areaIndex (3,5,9),true,(14857/20000)⟩,
   ⟨areaIndex (2,4,5),true,(704411/1000000)⟩, ⟨areaIndex (2,3,5),true,(733499/1000000)⟩, ⟨areaIndex (4,5,7),false,(4167/8000)⟩,
   ⟨areaIndex (0,2,7),true,(107441/500000)⟩, ⟨areaIndex (3,8,9),true,(47271/200000)⟩, ⟨areaIndex (2,3,8),true,(4803/20000)⟩,
   ⟨areaIndex (4,5,8),true,(118901/1000000)⟩, ⟨areaIndex (3,8,9),false,(375593/1000000)⟩, ⟨areaIndex (2,4,8),false,(174199/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[6, 23, 118],⟨areaIndex (0,2,8),true,(440217/1000000)⟩⟩, .regular ⟨.polynomial 54,[55, 19, 111],⟨areaIndex (0,3,5),true,(430933/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[36, 10, 112],⟨areaIndex (2,5,8),false,(11477/20000)⟩⟩, .regular ⟨.polynomial 56,[113, 28, 65],⟨areaIndex (3,5,7),true,(74409/200000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 114, 29],⟨areaIndex (5,7,8),false,(273309/1000000)⟩⟩, .regular ⟨.polynomial 57,[91, 1, 108],⟨areaIndex (3,7,9),false,(68859/200000)⟩⟩,
   .regular ⟨.polynomial 1,[92, 116, 13],⟨areaIndex (5,8,9),false,(95997/200000)⟩⟩, .regular ⟨.polynomial 58,[16, 29, 69],⟨areaIndex (4,5,7),true,(184429/500000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 132, 140, 12, 101],⟨areaIndex (2,5,9),true,(14777/100000)⟩⟩, .regular ⟨.polynomial 59,[152, 122, 147, 135, 20],⟨areaIndex (0,3,4),true,(193577/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 32, 60, 19, 15],⟨areaIndex (2,4,8),true,(88879/500000)⟩⟩, .regular ⟨.polynomial 61,[20, 27, 11, 33, 16],⟨areaIndex (4,8,9),true,(189959/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(189959/1000000)⟩, ⟨areaIndex (2,4,8),true,(88879/500000)⟩, ⟨areaIndex (0,3,4),true,(193577/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(14777/100000)⟩, ⟨areaIndex (4,5,7),true,(184429/500000)⟩, ⟨areaIndex (5,8,9),false,(95997/200000)⟩,
   ⟨areaIndex (3,7,9),false,(68859/200000)⟩, ⟨areaIndex (5,7,8),false,(273309/1000000)⟩, ⟨areaIndex (3,5,7),true,(74409/200000)⟩,
   ⟨areaIndex (2,5,8),false,(11477/20000)⟩, ⟨areaIndex (0,3,5),true,(430933/1000000)⟩, ⟨areaIndex (0,2,8),true,(440217/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 62,[47, 14, 10, 3, 46],⟨areaIndex (0,5,9),true,(354509/1000000)⟩⟩, .regular ⟨.polynomial 63,[49, 15, 143, 4, 47],⟨areaIndex (1,5,9),true,(40459/100000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 117, 5, 10, 100],⟨areaIndex (2,5,7),true,(152213/1000000)⟩⟩, .regular ⟨.polynomial 64,[0, 40, 133, 11, 10],⟨areaIndex (2,3,7),true,(201029/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 119, 133, 12, 10],⟨areaIndex (2,5,7),true,(154797/1000000)⟩⟩, .regular ⟨.polynomial 66,[0, 39, 135, 9, 12],⟨areaIndex (2,4,7),true,(92367/500000)⟩⟩,
   .regular ⟨.polynomial 67,[7, 128, 60, 131, 30],⟨areaIndex (4,5,8),true,(125333/1000000)⟩⟩, .regular ⟨.polynomial 68,[61, 41, 137, 0, 14],⟨areaIndex (2,4,8),true,(3723/20000)⟩⟩,
   .regular ⟨.polynomial 69,[133, 58, 130, 8, 30],⟨areaIndex (4,5,8),true,(131407/1000000)⟩⟩, .regular ⟨.polynomial 14,[153, 23, 7, 145, 111],⟨areaIndex (2,5,9),true,(18949/125000)⟩⟩,
   .regular ⟨.polynomial 19,[26, 160, 132, 165, 64, 12, 116],⟨areaIndex (2,3,8),true,(254223/1000000)⟩⟩, .regular ⟨.polynomial 19,[27, 161, 133, 166, 65, 13, 35],⟨areaIndex (0,4,5),true,(12021/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(12021/25000)⟩, ⟨areaIndex (2,3,8),true,(254223/1000000)⟩, ⟨areaIndex (2,5,9),true,(18949/125000)⟩,
   ⟨areaIndex (4,5,8),true,(131407/1000000)⟩, ⟨areaIndex (2,4,8),true,(3723/20000)⟩, ⟨areaIndex (4,5,8),true,(125333/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(92367/500000)⟩, ⟨areaIndex (2,5,7),true,(154797/1000000)⟩, ⟨areaIndex (2,3,7),true,(201029/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(152213/1000000)⟩, ⟨areaIndex (1,5,9),true,(40459/100000)⟩, ⟨areaIndex (0,5,9),true,(354509/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[26, 167, 2, 14, 148, 0, 58],⟨areaIndex (0,4,9),true,(578603/1000000)⟩⟩, .regular ⟨.polynomial 20,[135, 0, 63, 15, 27, 163, 35],⟨areaIndex (0,4,5),true,(25141/50000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 55, 144, 156, 68, 155, 119],⟨areaIndex (5,7,8),true,(22919/125000)⟩⟩, .regular ⟨.polynomial 21,[10, 56, 145, 157, 69, 156, 22],⟨areaIndex (1,2,3),true,(465577/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[131, 0, 145, 158, 6, 157, 118],⟨areaIndex (2,5,7),true,(32881/200000)⟩⟩, .regular ⟨.polynomial 23,[178, 11, 158, 172, 49, 155, 121],⟨areaIndex (0,3,7),true,(129497/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 45, 133, 7, 32, 148, 27],⟨areaIndex (3,7,9),true,(227559/1000000)⟩⟩, .regular ⟨.polynomial 24,[27, 46, 134, 8, 33, 149, 25],⟨areaIndex (2,5,8),true,(379281/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 47, 135, 12, 32, 150, 29],⟨areaIndex (4,7,9),true,(211247/1000000)⟩⟩, .regular ⟨.polynomial 26,[176, 143, 171, 37, 32, 148, 44],⟨areaIndex (0,3,5),true,(475273/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[38, 56, 144, 16, 2, 55, 39],⟨areaIndex (2,3,8),true,(128921/500000)⟩⟩, .regular ⟨.polynomial 72,[145, 2, 73, 56, 37, 57, 40],⟨areaIndex (3,8,9),true,(32071/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(32071/125000)⟩, ⟨areaIndex (2,3,8),true,(128921/500000)⟩, ⟨areaIndex (0,3,5),true,(475273/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(211247/1000000)⟩, ⟨areaIndex (2,5,8),true,(379281/1000000)⟩, ⟨areaIndex (3,7,9),true,(227559/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(129497/1000000)⟩, ⟨areaIndex (2,5,7),true,(32881/200000)⟩, ⟨areaIndex (1,2,3),true,(465577/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(22919/125000)⟩, ⟨areaIndex (0,4,5),true,(25141/50000)⟩, ⟨areaIndex (0,4,9),true,(578603/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[26, 74, 149, 23, 174, 38, 121],⟨areaIndex (0,3,8),true,(205307/1000000)⟩⟩, .regular ⟨.polynomial 32,[62, 15, 155, 39, 2, 140, 30],⟨areaIndex (2,3,7),true,(2361/10000)⟩⟩,
   .regular ⟨.polynomial 73,[40, 156, 16, 63, 162, 11, 72],⟨areaIndex (7,8,9),true,(58653/500000)⟩⟩, .regular ⟨.polynomial 36,[182, 142, 13, 156, 74, 6, 127],⟨areaIndex (0,7,9),true,(200231/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 1, 150, 0, 3, 143, 34],⟨areaIndex (0,5,8),true,(135737/500000)⟩⟩, .regular ⟨.polynomial 75,[47, 11, 3],⟨areaIndex (0,2,3),true,(580479/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[4, 13, 38],⟨areaIndex (2,3,5),true,(15451/20000)⟩⟩, .regular ⟨.polynomial 41,[14, 161, 16],⟨areaIndex (2,5,8),true,(440757/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[154, 69, 17],⟨areaIndex (3,5,7),true,(410001/1000000)⟩⟩, .regular ⟨.polynomial 43,[131, 14, 148],⟨areaIndex (3,5,7),false,(488781/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[156, 132, 10],⟨areaIndex (5,8,9),false,(114943/250000)⟩⟩, .regular ⟨.polynomial 45,[20, 150, 8],⟨areaIndex (5,8,9),true,(196829/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(196829/500000)⟩, ⟨areaIndex (5,8,9),false,(114943/250000)⟩, ⟨areaIndex (3,5,7),false,(488781/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(410001/1000000)⟩, ⟨areaIndex (2,5,8),true,(440757/1000000)⟩, ⟨areaIndex (2,3,5),true,(15451/20000)⟩,
   ⟨areaIndex (0,2,3),true,(580479/1000000)⟩, ⟨areaIndex (0,5,8),true,(135737/500000)⟩, ⟨areaIndex (0,7,9),true,(200231/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(58653/500000)⟩, ⟨areaIndex (2,3,7),true,(2361/10000)⟩, ⟨areaIndex (0,3,8),true,(205307/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[21, 1, 9],⟨areaIndex (5,7,9),false,(79557/500000)⟩⟩, .support 46 ⟨areaIndex (0,3,8), areaIndex (3,7,8), areaIndex (0,7,8), (1023/1000)⟩ [12, 50] ⟨areaIndex (0,7,8),true,(8257/50000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[80, 168, 0, 56, 40, 176, 163],⟨areaIndex (3,4,7),true,(111267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[145, 30, 10, 189, 9, 177, 8],⟨areaIndex (2,3,8),true,(275079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[146, 31, 11, 190, 22, 1, 7],⟨areaIndex (3,7,8),true,(1877/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[87, 163, 9, 1, 87],⟨areaIndex (2,5,8),false,(538921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[0, 27, 172, 25, 178, 56, 18],⟨areaIndex (3,7,9),true,(255041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[9, 28, 2, 165, 57, 0],⟨areaIndex (3,8,9),true,(276739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, true⟩,[10, 29, 3, 166, 142, 7],⟨areaIndex (5,8,9),false,(218491/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[143, 9, 1, 167, 143],⟨areaIndex (3,8,9),false,(161341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,3,8, true⟩,[1, 19, 161, 31, 168, 0],⟨areaIndex (3,7,8),false,(7121/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(7121/50000)⟩, ⟨areaIndex (3,8,9),false,(161341/500000)⟩, ⟨areaIndex (5,8,9),false,(218491/500000)⟩,
   ⟨areaIndex (3,8,9),true,(276739/1000000)⟩, ⟨areaIndex (3,7,9),true,(255041/1000000)⟩, ⟨areaIndex (2,5,8),false,(538921/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1877/12500)⟩, ⟨areaIndex (2,3,8),true,(275079/1000000)⟩, ⟨areaIndex (3,4,7),true,(111267/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(8257/50000)⟩, ⟨areaIndex (5,7,9),false,(79557/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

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
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (3,7,8)) (low := (1877/12500))
    (high := (7121/50000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmmStage0
