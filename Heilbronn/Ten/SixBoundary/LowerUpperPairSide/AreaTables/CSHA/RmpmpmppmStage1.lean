module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((125633/1000000),(595719/1000000)), ((53181/500000),(93939/200000)), ((428051/1000000),(211521/250000)), ((465377/1000000),(907/1000)), ((53181/500000),(93939/200000)), ((164567/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((424819/1000000),(169173/200000)), ((62861/500000),(656111/1000000)), ((99681/500000),(634189/1000000)), ((57237/200000),(787023/1000000)), ((811331/1000000),(1)), ((75909/250000),(744399/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(890589736349/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(149579791437/250000000000)⟩, ⟨areaIndex (2,3,5),false,(960191257/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(486406883219/500000000000)⟩, ⟨areaIndex (1,4,9),false,(446819/500000)⟩, ⟨areaIndex (1,3,5),false,(495054167/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(446819/500000)⟩, ⟨areaIndex (0,4,9),false,(427717122457/500000000000)⟩, ⟨areaIndex (0,3,5),false,(874367/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(6548680849/7812500000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(3327766263/5000000000)⟩,
   ⟨areaIndex (0,1,4),false,(93939/200000)⟩, ⟨areaIndex (0,1,3),false,(148385225859/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(53181/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (890589736349/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (149579791437/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (960191257/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (486406883219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (446819/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495054167/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (446819/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (427717122457/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (874367/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (6548680849/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (3327766263/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (93939/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (148385225859/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (53181/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 1 2 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 1 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 0 4 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 0 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 3 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 7 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 9 0 2 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 1 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 9 1 3 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 7 1 2 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 7 1 3 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,5,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,5,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (0,5,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,0,2,5,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 7 2 3 5 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 8 1 2 3 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 8 2 3 5 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 4 5 7 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 1 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,3,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (2,3,4,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,1,3) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,1,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,5) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,8,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,8,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 7 0 1 5 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 8 0 1 5 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 4 8 0 1 3 5

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,4,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,3,4) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 7 8 2 3 4 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 48, 25],⟨areaIndex (1,4,7),false,(353819/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 48, 44],⟨areaIndex (3,4,8),false,(260819/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 40, 17],⟨areaIndex (1,5,7),false,(393407/500000)⟩⟩, .regular ⟨.polynomial 3,[70, 43, 69, 54, 14],⟨areaIndex (1,2,5),true,(10997/100000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 47, 51, 49, 10],⟨areaIndex (1,5,8),true,(10543/100000)⟩⟩, .regular ⟨.polynomial 5,[53, 47, 51, 49, 11],⟨areaIndex (1,7,9),true,(101259/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 34, 40, 36, 8],⟨areaIndex (2,7,9),true,(589/6250)⟩⟩, .regular ⟨.polynomial 7,[73, 35, 63, 3, 10],⟨areaIndex (0,2,5),true,(24471/250000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 31, 36, 34, 10],⟨areaIndex (4,5,9),true,(589/6250)⟩⟩, .regular ⟨.polynomial 9,[56, 40, 52, 44, 7],⟨areaIndex (1,2,8),true,(49741/500000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 4, 64, 50, 21],⟨areaIndex (5,7,9),true,(69711/500000)⟩⟩, .regular ⟨.polynomial 11,[41, 76, 0, 78, 4, 77, 11],⟨areaIndex (0,1,7),true,(27951/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(27951/250000)⟩, ⟨areaIndex (5,7,9),true,(69711/500000)⟩, ⟨areaIndex (1,2,8),true,(49741/500000)⟩,
   ⟨areaIndex (4,5,9),true,(589/6250)⟩, ⟨areaIndex (0,2,5),true,(24471/250000)⟩, ⟨areaIndex (2,7,9),true,(589/6250)⟩,
   ⟨areaIndex (1,7,9),true,(101259/1000000)⟩, ⟨areaIndex (1,5,8),true,(10543/100000)⟩, ⟨areaIndex (1,2,5),true,(10997/100000)⟩,
   ⟨areaIndex (1,5,7),false,(393407/500000)⟩, ⟨areaIndex (3,4,8),false,(260819/500000)⟩, ⟨areaIndex (1,4,7),false,(353819/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 66, 36, 0, 58, 73, 16],⟨areaIndex (0,3,7),true,(56447/500000)⟩⟩, .regular ⟨.polynomial 13,[62, 67, 54, 76, 61, 69, 24],⟨areaIndex (3,5,7),true,(87473/500000)⟩⟩,
   .regular ⟨.polynomial 14,[75, 60, 68, 64, 73, 62, 27],⟨areaIndex (4,7,9),true,(156937/1000000)⟩⟩, .regular ⟨.polynomial 15,[73, 61, 69, 64, 71, 63, 28],⟨areaIndex (5,7,9),true,(156937/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 59, 32, 66, 38, 61, 15],⟨areaIndex (3,5,8),true,(64089/500000)⟩⟩, .regular ⟨.polynomial 17,[40, 69, 45, 65, 51, 58, 19],⟨areaIndex (1,7,9),true,(6453/62500)⟩⟩,
   .regular ⟨.polynomial 18,[10, 0, 48, 83, 76, 69, 21],⟨areaIndex (0,2,7),true,(117077/1000000)⟩⟩, .regular ⟨.polynomial 19,[67, 47, 40, 15, 65, 49, 21],⟨areaIndex (1,7,9),true,(104891/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 71, 61, 54, 68, 48, 25],⟨areaIndex (2,7,9),true,(4313/40000)⟩⟩, .regular ⟨.polynomial 21,[17, 42, 49, 69, 72, 7, 24],⟨areaIndex (2,3,7),true,(93583/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 38, 65, 8, 69, 41, 19],⟨areaIndex (3,4,8),true,(27137/200000)⟩⟩, .regular ⟨.polynomial 23,[11, 10, 71],⟨areaIndex (0,1,3),true,(158849/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(158849/500000)⟩, ⟨areaIndex (3,4,8),true,(27137/200000)⟩, ⟨areaIndex (2,3,7),true,(93583/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(4313/40000)⟩, ⟨areaIndex (1,7,9),true,(104891/1000000)⟩, ⟨areaIndex (0,2,7),true,(117077/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(6453/62500)⟩, ⟨areaIndex (3,5,8),true,(64089/500000)⟩, ⟨areaIndex (5,7,9),true,(156937/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(156937/1000000)⟩, ⟨areaIndex (3,5,7),true,(87473/500000)⟩, ⟨areaIndex (0,3,7),true,(56447/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5, 78, 3],⟨areaIndex (0,2,9),true,(158951/500000)⟩⟩, .regular ⟨.polynomial 25,[89, 85, 2],⟨areaIndex (0,3,4),true,(64337/200000)⟩⟩,
   .regular ⟨.polynomial 26,[90, 83, 9],⟨areaIndex (0,3,5),true,(157089/500000)⟩⟩, .regular ⟨.polynomial 27,[17, 70, 58],⟨areaIndex (1,2,4),true,(142741/500000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 67, 44],⟨areaIndex (1,5,7),true,(29143/100000)⟩⟩, .regular ⟨.polynomial 29,[68, 9, 43],⟨areaIndex (1,8,9),true,(290891/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 57, 52],⟨areaIndex (2,3,8),true,(279583/1000000)⟩⟩, .regular ⟨.polynomial 31,[31, 10, 15],⟨areaIndex (2,5,7),false,(156457/250000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 33] ⟨areaIndex (1,2,5),true,(7407/62500)⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [91, 1] ⟨areaIndex (0,2,5),true,(108319/1000000)⟩,
   .regular ⟨.polynomial 34,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 35,[68],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(108319/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(7407/62500)⟩, ⟨areaIndex (2,5,7),false,(156457/250000)⟩, ⟨areaIndex (2,3,8),true,(279583/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(290891/1000000)⟩, ⟨areaIndex (1,5,7),true,(29143/100000)⟩, ⟨areaIndex (1,2,4),true,(142741/500000)⟩,
   ⟨areaIndex (0,3,5),true,(157089/500000)⟩, ⟨areaIndex (0,3,4),true,(64337/200000)⟩, ⟨areaIndex (0,2,9),true,(158951/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[49, 84, 23, 24, 11, 87, 70],⟨areaIndex (2,7,9),true,(121191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, false⟩,[48, 17, 91, 25, 49, 44],⟨areaIndex (0,4,7),false,(333359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[49, 18, 92, 26, 104, 41],⟨areaIndex (1,5,7),false,(167227/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[50, 19, 93, 27, 5, 6, 39],⟨areaIndex (2,5,7),false,(592157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[51, 20, 94, 28, 14, 90, 64],⟨areaIndex (3,4,7),true,(10651/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[52, 21, 95, 29, 105, 88, 61],⟨areaIndex (3,7,8),true,(11899/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[52, 5, 96, 23, 15, 79, 65],⟨areaIndex (3,5,7),true,(212161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[52, 20, 103, 107, 97, 64, 28],⟨areaIndex (7,8,9),true,(100093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[6, 61, 99, 104, 111, 16, 96],⟨areaIndex (1,2,8),true,(119849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[51, 4, 89, 93, 51],⟨areaIndex (1,4,7),false,(293809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 3, 17, 94, 97, 80, 74],⟨areaIndex (2,7,9),true,(149451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 64, 86, 90, 113, 109, 105],⟨areaIndex (0,5,8),true,(122437/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(122437/1000000)⟩, ⟨areaIndex (2,7,9),true,(149451/1000000)⟩, ⟨areaIndex (1,4,7),false,(293809/500000)⟩,
   ⟨areaIndex (1,2,8),true,(119849/1000000)⟩, ⟨areaIndex (7,8,9),true,(100093/1000000)⟩, ⟨areaIndex (3,5,7),true,(212161/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(11899/100000)⟩, ⟨areaIndex (3,4,7),true,(10651/50000)⟩, ⟨areaIndex (2,5,7),false,(592157/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(167227/250000)⟩, ⟨areaIndex (0,4,7),false,(333359/500000)⟩, ⟨areaIndex (2,7,9),true,(121191/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[2, 65, 87, 91, 90, 33],⟨areaIndex (4,8,9),true,(67337/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[53, 0, 19, 92, 94, 89],⟨areaIndex (1,5,8),true,(53423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[11, 66, 89, 0, 100, 76, 9],⟨areaIndex (3,4,8),true,(195729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,5, false⟩,[12, 67, 90, 1, 100, 8],⟨areaIndex (3,5,8),true,(130377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[13, 68, 91, 2, 94, 43, 37],⟨areaIndex (4,8,9),true,(4691/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 10, 83, 31, 120, 29, 119],⟨areaIndex (0,1,7),true,(81059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 2, 83, 23, 121, 30, 120],⟨areaIndex (0,1,8),true,(116039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[15, 71, 82, 84, 83, 39],⟨areaIndex (5,8,9),true,(66821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[56, 40, 9, 86, 56],⟨areaIndex (5,7,9),false,(462139/1000000)⟩⟩, .regular ⟨.polynomial 36,[15, 74],⟨areaIndex (1,3,4),true,(17971/25000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 74],⟨areaIndex (1,3,5),true,(17971/25000)⟩⟩, .regular ⟨.polynomial 38,[76, 15],⟨areaIndex (1,4,9),true,(699943/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(699943/1000000)⟩, ⟨areaIndex (1,3,5),true,(17971/25000)⟩, ⟨areaIndex (1,3,4),true,(17971/25000)⟩,
   ⟨areaIndex (5,7,9),false,(462139/1000000)⟩, ⟨areaIndex (5,8,9),true,(66821/500000)⟩, ⟨areaIndex (0,1,8),true,(116039/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(81059/500000)⟩, ⟨areaIndex (4,8,9),true,(4691/25000)⟩, ⟨areaIndex (3,5,8),true,(130377/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(195729/1000000)⟩, ⟨areaIndex (1,5,8),true,(53423/500000)⟩, ⟨areaIndex (4,8,9),true,(67337/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[18, 76],⟨areaIndex (2,3,5),true,(17971/25000)⟩⟩, .regular ⟨.polynomial 40,[77, 17],⟨areaIndex (2,5,9),true,(699943/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[126, 122, 11],⟨areaIndex (0,3,4),true,(381729/1000000)⟩⟩, .regular ⟨.polynomial 42,[123, 116, 10],⟨areaIndex (0,4,9),true,(9341/25000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 119, 80],⟨areaIndex (0,5,7),true,(308437/1000000)⟩⟩, .regular ⟨.polynomial 44,[17, 118, 9],⟨areaIndex (0,5,9),true,(349079/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 109, 97],⟨areaIndex (1,2,4),true,(305849/1000000)⟩⟩, .regular ⟨.polynomial 46,[115, 106, 25],⟨areaIndex (1,3,8),true,(30499/100000)⟩⟩,
   .regular ⟨.polynomial 47,[1, 114, 119, 10, 72],⟨areaIndex (1,2,3),true,(53319/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 112, 1, 114, 75],⟨areaIndex (1,5,8),true,(111109/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 94, 12, 104, 34],⟨areaIndex (1,3,9),true,(26619/250000)⟩⟩, .regular ⟨.polynomial 49,[10, 95, 105, 97, 35],⟨areaIndex (3,5,9),true,(104717/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(104717/1000000)⟩, ⟨areaIndex (1,3,9),true,(26619/250000)⟩, ⟨areaIndex (1,5,8),true,(111109/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(53319/500000)⟩, ⟨areaIndex (1,3,8),true,(30499/100000)⟩, ⟨areaIndex (1,2,4),true,(305849/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(349079/1000000)⟩, ⟨areaIndex (0,5,7),true,(308437/1000000)⟩, ⟨areaIndex (0,4,9),true,(9341/25000)⟩,
   ⟨areaIndex (0,3,4),true,(381729/1000000)⟩, ⟨areaIndex (2,5,9),true,(699943/1000000)⟩, ⟨areaIndex (2,3,5),true,(17971/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[105, 0, 10, 98, 37],⟨areaIndex (4,5,9),true,(5199/50000)⟩⟩, .regular ⟨.polynomial 50,[8, 26, 127, 103, 16],⟨areaIndex (0,2,7),true,(15589/100000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 128, 2, 0, 108, 9, 74],⟨areaIndex (0,3,7),true,(125603/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 27, 14, 20, 42, 139, 80],⟨areaIndex (0,2,8),true,(21713/200000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 0, 14, 140, 110, 28, 41],⟨areaIndex (0,8,9),true,(96857/1000000)⟩⟩, .regular ⟨.polynomial 14,[138, 6, 131, 19, 13, 125, 90],⟨areaIndex (4,7,9),true,(176981/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 7, 132, 19, 12, 126, 91],⟨areaIndex (5,7,9),true,(178127/1000000)⟩⟩, .regular ⟨.polynomial 16,[36, 122, 95, 21, 37, 124, 33],⟨areaIndex (3,5,8),true,(168883/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[96, 20, 36, 125, 1, 123, 34],⟨areaIndex (5,8,9),true,(78543/500000)⟩⟩, .regular ⟨.polynomial 55,[129, 112, 39, 14, 13, 113, 45],⟨areaIndex (1,7,8),true,(101811/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[130, 20, 103, 49, 11, 112, 47],⟨areaIndex (1,7,9),true,(116673/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 104, 21, 131, 134, 40, 86],⟨areaIndex (2,3,7),true,(3941/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3941/40000)⟩, ⟨areaIndex (1,7,9),true,(116673/1000000)⟩, ⟨areaIndex (1,7,8),true,(101811/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(78543/500000)⟩, ⟨areaIndex (3,5,8),true,(168883/1000000)⟩, ⟨areaIndex (5,7,9),true,(178127/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(176981/1000000)⟩, ⟨areaIndex (0,8,9),true,(96857/1000000)⟩, ⟨areaIndex (0,2,8),true,(21713/200000)⟩,
   ⟨areaIndex (0,3,7),true,(125603/1000000)⟩, ⟨areaIndex (0,2,7),true,(15589/100000)⟩, ⟨areaIndex (4,5,9),true,(5199/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[30, 9, 132],⟨areaIndex (0,1,3),true,(380721/1000000)⟩⟩, .regular ⟨.polynomial 26,[149, 37, 5],⟨areaIndex (0,3,5),true,(1201/3125)⟩⟩,
   .regular ⟨.polynomial 56,[134, 4, 44],⟨areaIndex (1,3,8),true,(313801/1000000)⟩⟩, .regular ⟨.polynomial 57,[130, 5, 104],⟨areaIndex (1,4,7),true,(287811/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 6, 104],⟨areaIndex (1,5,7),true,(956/3125)⟩⟩, .regular ⟨.polynomial 58,[5, 121, 48],⟨areaIndex (2,3,4),true,(80909/200000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 117, 48],⟨areaIndex (2,3,8),true,(62103/200000)⟩⟩, .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [24, 92] ⟨areaIndex (1,2,5),true,(126967/1000000)⟩,
   .regular ⟨.polynomial 35,[2],⟨areaIndex (2,4,5),false,(119091/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,4, false⟩,[104, 10, 147, 39, 105, 100],⟨areaIndex (0,4,7),false,(26063/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[105, 11, 148, 40, 31, 36, 118],⟨areaIndex (3,4,7),true,(46213/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[106, 12, 149, 41, 159, 8, 115],⟨areaIndex (3,7,8),true,(123853/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(123853/1000000)⟩, ⟨areaIndex (3,4,7),true,(46213/200000)⟩, ⟨areaIndex (0,4,7),false,(26063/40000)⟩,
   ⟨areaIndex (2,4,5),false,(119091/200000)⟩, ⟨areaIndex (1,2,5),true,(126967/1000000)⟩, ⟨areaIndex (2,3,8),true,(62103/200000)⟩,
   ⟨areaIndex (2,3,4),true,(80909/200000)⟩, ⟨areaIndex (1,5,7),true,(956/3125)⟩, ⟨areaIndex (1,4,7),true,(287811/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(313801/1000000)⟩, ⟨areaIndex (0,3,5),true,(1201/3125)⟩, ⟨areaIndex (0,1,3),true,(380721/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[106, 49, 150, 22, 10, 35, 24],⟨areaIndex (3,5,7),true,(30903/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[106, 46, 157, 161, 151, 118, 19],⟨areaIndex (7,8,9),true,(102317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 115, 153, 158, 165, 31, 150],⟨areaIndex (1,2,8),true,(6169/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[105, 4, 11, 147, 105],⟨areaIndex (1,4,7),false,(569573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[106, 49, 143, 13, 41, 145],⟨areaIndex (1,5,8),true,(112157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[107, 50, 144, 14, 105, 125],⟨areaIndex (4,8,9),false,(477159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[107, 5, 13, 150, 107],⟨areaIndex (1,5,7),false,(129977/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[108, 6, 14, 151, 154, 137, 41],⟨areaIndex (2,7,9),true,(150009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 121, 22, 147, 170, 166, 39],⟨areaIndex (0,5,8),true,(8011/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 121, 23, 4, 47, 131, 10],⟨areaIndex (3,4,8),true,(103193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 122, 24, 5, 35, 34, 127],⟨areaIndex (3,8,9),true,(24191/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 123, 25, 6, 47, 34, 29],⟨areaIndex (4,8,9),true,(100931/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(100931/500000)⟩, ⟨areaIndex (3,8,9),true,(24191/250000)⟩, ⟨areaIndex (3,4,8),true,(103193/500000)⟩,
   ⟨areaIndex (0,5,8),true,(8011/62500)⟩, ⟨areaIndex (2,7,9),true,(150009/1000000)⟩, ⟨areaIndex (1,5,7),false,(129977/200000)⟩,
   ⟨areaIndex (4,8,9),false,(477159/1000000)⟩, ⟨areaIndex (1,5,8),true,(112157/1000000)⟩, ⟨areaIndex (1,4,7),false,(569573/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(6169/50000)⟩, ⟨areaIndex (7,8,9),true,(102317/1000000)⟩, ⟨areaIndex (3,5,7),true,(30903/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[73, 11, 138, 24, 175, 23, 174],⟨areaIndex (0,1,7),true,(36301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[74, 29, 138, 18, 176, 24, 175],⟨areaIndex (0,1,8),true,(122501/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 127],⟨areaIndex (1,3,4),true,(723703/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 127],⟨areaIndex (1,3,5),true,(723703/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[129, 14],⟨areaIndex (1,4,9),true,(702167/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 129],⟨areaIndex (2,3,5),true,(723703/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[130, 16],⟨areaIndex (2,5,9),true,(702167/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 40, 163],⟨areaIndex (0,1,3),true,(100027/250000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 170, 33],⟨areaIndex (0,1,9),true,(195589/500000)⟩⟩, .regular ⟨.polynomial 61,[181, 12, 37],⟨areaIndex (0,3,5),true,(390059/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[178, 41, 10],⟨areaIndex (0,4,9),true,(391719/1000000)⟩⟩, .regular ⟨.polynomial 43,[14, 174, 135],⟨areaIndex (0,5,7),true,(4909/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(4909/15625)⟩, ⟨areaIndex (0,4,9),true,(391719/1000000)⟩, ⟨areaIndex (0,3,5),true,(390059/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(195589/500000)⟩, ⟨areaIndex (0,1,3),true,(100027/250000)⟩, ⟨areaIndex (2,5,9),true,(702167/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(723703/1000000)⟩, ⟨areaIndex (1,4,9),true,(702167/1000000)⟩, ⟨areaIndex (1,3,5),true,(723703/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(723703/1000000)⟩, ⟨areaIndex (0,1,8),true,(122501/1000000)⟩, ⟨areaIndex (0,1,7),true,(36301/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[15, 43, 39],⟨areaIndex (0,5,9),true,(382119/1000000)⟩⟩, .regular ⟨.polynomial 45,[22, 164, 152],⟨areaIndex (1,2,4),true,(15469/50000)⟩⟩,
   .regular ⟨.polynomial 46,[170, 40, 26],⟨areaIndex (1,3,8),true,(39833/125000)⟩⟩, .regular ⟨.polynomial 62,[41, 40, 25],⟨areaIndex (1,8,9),true,(320801/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[151, 20, 26],⟨areaIndex (2,8,9),true,(172663/500000)⟩⟩, .regular ⟨.polynomial 47,[3, 54, 176, 14, 129],⟨areaIndex (1,2,3),true,(112177/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 169, 3, 171, 132],⟨areaIndex (1,5,8),true,(56621/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 151, 16, 161, 91],⟨areaIndex (1,3,9),true,(53909/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 152, 162, 154, 92],⟨areaIndex (3,5,9),true,(1646/15625)⟩⟩, .regular ⟨.polynomial 8,[162, 0, 14, 155, 94],⟨areaIndex (4,5,9),true,(104401/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[173, 5, 6, 161, 28],⟨areaIndex (1,2,8),true,(12983/100000)⟩⟩, .regular ⟨.polynomial 12,[20, 185, 155, 22, 3, 192, 135],⟨areaIndex (0,3,7),true,(25573/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(25573/200000)⟩, ⟨areaIndex (1,2,8),true,(12983/100000)⟩, ⟨areaIndex (4,5,9),true,(104401/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(1646/15625)⟩, ⟨areaIndex (1,3,9),true,(53909/500000)⟩, ⟨areaIndex (1,5,8),true,(56621/500000)⟩,
   ⟨areaIndex (1,2,3),true,(112177/1000000)⟩, ⟨areaIndex (2,8,9),true,(172663/500000)⟩, ⟨areaIndex (1,8,9),true,(320801/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(39833/125000)⟩, ⟨areaIndex (1,2,4),true,(15469/50000)⟩, ⟨areaIndex (0,5,9),true,(382119/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 52,[6, 27, 18, 22, 40, 196, 137],⟨areaIndex (0,2,8),true,(115987/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 0, 18, 197, 167, 28, 98],⟨areaIndex (0,8,9),true,(98611/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[195, 6, 188, 23, 15, 182, 147],⟨areaIndex (4,7,9),true,(90181/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 7, 189, 23, 14, 183, 148],⟨areaIndex (5,7,9),true,(18427/100000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 179, 152, 25, 40, 181, 36],⟨areaIndex (3,5,8),true,(181661/1000000)⟩⟩, .regular ⟨.polynomial 54,[153, 24, 39, 182, 1, 180, 37],⟨areaIndex (5,8,9),true,(40961/250000)⟩⟩,
   .regular ⟨.polynomial 55,[186, 169, 42, 16, 15, 170, 102],⟨areaIndex (1,7,8),true,(26561/250000)⟩⟩, .regular ⟨.polynomial 19,[187, 24, 160, 47, 11, 169, 104],⟨areaIndex (1,7,9),true,(118181/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[206, 36, 19, 192, 23, 170, 143],⟨areaIndex (0,2,7),true,(163059/1000000)⟩⟩, .regular ⟨.polynomial 66,[207, 16, 20, 10, 24, 170, 144],⟨areaIndex (0,2,8),true,(24281/200000)⟩⟩,
   .regular ⟨.polynomial 21,[50, 163, 27, 190, 193, 45, 145],⟨areaIndex (2,3,7),true,(51449/500000)⟩⟩, .regular ⟨.polynomial 67,[27, 161, 25, 186, 209, 37, 148],⟨areaIndex (0,4,8),true,(18721/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(18721/200000)⟩, ⟨areaIndex (2,3,7),true,(51449/500000)⟩, ⟨areaIndex (0,2,8),true,(24281/200000)⟩,
   ⟨areaIndex (0,2,7),true,(163059/1000000)⟩, ⟨areaIndex (1,7,9),true,(118181/1000000)⟩, ⟨areaIndex (1,7,8),true,(26561/250000)⟩,
   ⟨areaIndex (5,8,9),true,(40961/250000)⟩, ⟨areaIndex (3,5,8),true,(181661/1000000)⟩, ⟨areaIndex (5,7,9),true,(18427/100000)⟩,
   ⟨areaIndex (4,7,9),true,(90181/500000)⟩, ⟨areaIndex (0,8,9),true,(98611/1000000)⟩, ⟨areaIndex (0,2,8),true,(115987/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[35, 12, 192],⟨areaIndex (0,1,3),true,(40237/100000)⟩⟩, .regular ⟨.polynomial 25,[209, 1, 39],⟨areaIndex (0,3,4),true,(392991/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[210, 41, 9],⟨areaIndex (0,3,5),true,(402837/1000000)⟩⟩, .regular ⟨.polynomial 68,[3, 202, 164],⟨areaIndex (0,4,7),true,(55921/200000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 191, 179],⟨areaIndex (1,2,4),true,(31583/100000)⟩⟩, .regular ⟨.polynomial 56,[197, 10, 53],⟨areaIndex (1,3,8),true,(323097/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[193, 11, 167],⟨areaIndex (1,4,7),true,(73061/250000)⟩⟩, .regular ⟨.polynomial 28,[24, 12, 167],⟨areaIndex (1,5,7),true,(156243/500000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 184, 57],⟨areaIndex (2,3,4),true,(426963/1000000)⟩⟩, .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 60] ⟨areaIndex (1,2,5),true,(26399/200000)⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,5),false,(573037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[166, 15, 209, 46, 9, 44, 179],⟨areaIndex (3,4,7),true,(234399/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(234399/1000000)⟩, ⟨areaIndex (2,4,5),false,(573037/1000000)⟩, ⟨areaIndex (1,2,5),true,(26399/200000)⟩,
   ⟨areaIndex (2,3,4),true,(426963/1000000)⟩, ⟨areaIndex (1,5,7),true,(156243/500000)⟩, ⟨areaIndex (1,4,7),true,(73061/250000)⟩,
   ⟨areaIndex (1,3,8),true,(323097/1000000)⟩, ⟨areaIndex (1,2,4),true,(31583/100000)⟩, ⟨areaIndex (0,4,7),true,(55921/200000)⟩,
   ⟨areaIndex (0,3,5),true,(402837/1000000)⟩, ⟨areaIndex (0,3,4),true,(392991/1000000)⟩, ⟨areaIndex (0,1,3),true,(40237/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[167, 16, 210, 47, 220, 6, 49],⟨areaIndex (3,7,8),true,(63089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[167, 53, 211, 16, 10, 43, 28],⟨areaIndex (3,5,7),true,(252511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[166, 21, 53, 222, 212, 179, 22],⟨areaIndex (7,8,9),true,(102707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[165, 3, 8, 207, 165],⟨areaIndex (1,4,7),false,(566239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[166, 54, 203, 10, 48, 205],⟨areaIndex (1,5,8),true,(11377/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[167, 55, 204, 11, 165, 185],⟨areaIndex (4,8,9),false,(467863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[167, 4, 10, 210, 167],⟨areaIndex (1,5,7),false,(322299/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[168, 5, 11, 211, 214, 197, 48],⟨areaIndex (2,7,9),true,(75109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 181, 25, 207, 230, 226, 44],⟨areaIndex (0,5,8),true,(64663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 181, 26, 4, 54, 191, 9],⟨areaIndex (3,4,8),true,(208951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 182, 27, 5, 38, 37, 187],⟨areaIndex (3,8,9),true,(24293/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 183, 28, 6, 54, 37, 32],⟨areaIndex (4,8,9),true,(204051/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(204051/1000000)⟩, ⟨areaIndex (3,8,9),true,(24293/250000)⟩, ⟨areaIndex (3,4,8),true,(208951/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64663/500000)⟩, ⟨areaIndex (2,7,9),true,(75109/500000)⟩, ⟨areaIndex (1,5,7),false,(322299/500000)⟩,
   ⟨areaIndex (4,8,9),false,(467863/1000000)⟩, ⟨areaIndex (1,5,8),true,(11377/100000)⟩, ⟨areaIndex (1,4,7),false,(566239/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(102707/1000000)⟩, ⟨areaIndex (3,5,7),true,(252511/1000000)⟩, ⟨areaIndex (3,7,8),true,(63089/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[133, 10, 198, 25, 235, 23, 234],⟨areaIndex (0,1,7),true,(47041/250000)⟩⟩, .regular ⟨.polynomial 36,[12, 186],⟨areaIndex (1,3,4),true,(181507/250000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 186],⟨areaIndex (1,3,5),true,(181507/250000)⟩⟩, .regular ⟨.polynomial 38,[188, 12],⟨areaIndex (1,4,9),true,(702557/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 188],⟨areaIndex (2,3,5),true,(181507/250000)⟩⟩, .regular ⟨.polynomial 40,[189, 14],⟨areaIndex (2,5,9),true,(702557/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 42, 222],⟨areaIndex (0,1,3),true,(409029/1000000)⟩⟩, .regular ⟨.polynomial 60,[6, 229, 35],⟨areaIndex (0,1,9),true,(79869/200000)⟩⟩,
   .regular ⟨.polynomial 61,[240, 11, 39],⟨areaIndex (0,3,5),true,(403987/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 43, 9],⟨areaIndex (0,4,9),true,(396267/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 233, 194],⟨areaIndex (0,5,7),true,(157663/500000)⟩⟩, .regular ⟨.polynomial 44,[14, 45, 41],⟨areaIndex (0,5,9),true,(391781/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(391781/1000000)⟩, ⟨areaIndex (0,5,7),true,(157663/500000)⟩, ⟨areaIndex (0,4,9),true,(396267/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(403987/1000000)⟩, ⟨areaIndex (0,1,9),true,(79869/200000)⟩, ⟨areaIndex (0,1,3),true,(409029/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(702557/1000000)⟩, ⟨areaIndex (2,3,5),true,(181507/250000)⟩, ⟨areaIndex (1,4,9),true,(702557/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(181507/250000)⟩, ⟨areaIndex (1,3,4),true,(181507/250000)⟩, ⟨areaIndex (0,1,7),true,(47041/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[228, 41, 23],⟨areaIndex (1,3,8),true,(162711/500000)⟩⟩, .regular ⟨.polynomial 62,[42, 41, 22],⟨areaIndex (1,8,9),true,(81783/250000)⟩⟩,
   .regular ⟨.polynomial 63,[209, 18, 23],⟨areaIndex (2,8,9),true,(13837/40000)⟩⟩, .regular ⟨.polynomial 47,[34, 55, 234, 13, 187],⟨areaIndex (1,2,3),true,(56831/500000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 227, 3, 229, 190],⟨areaIndex (1,5,8),true,(114289/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 209, 15, 219, 149],⟨areaIndex (1,3,9),true,(108309/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 210, 220, 212, 150],⟨areaIndex (3,5,9),true,(26411/250000)⟩⟩, .regular ⟨.polynomial 8,[220, 0, 13, 213, 152],⟨areaIndex (4,5,9),true,(52267/500000)⟩⟩,
   .regular ⟨.polynomial 64,[231, 5, 6, 219, 26],⟨areaIndex (1,2,8),true,(133787/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 243, 213, 20, 3, 41, 193],⟨areaIndex (0,3,7),true,(129027/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 48, 16, 254, 224, 25, 155],⟨areaIndex (0,8,9),true,(49719/500000)⟩⟩, .regular ⟨.polynomial 14,[43, 5, 245, 21, 13, 239, 204],⟨areaIndex (4,7,9),true,(22687/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(22687/125000)⟩, ⟨areaIndex (0,8,9),true,(49719/500000)⟩, ⟨areaIndex (0,3,7),true,(129027/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(133787/1000000)⟩, ⟨areaIndex (4,5,9),true,(52267/500000)⟩, ⟨areaIndex (3,5,9),true,(26411/250000)⟩,
   ⟨areaIndex (1,3,9),true,(108309/1000000)⟩, ⟨areaIndex (1,5,8),true,(114289/1000000)⟩, ⟨areaIndex (1,2,3),true,(56831/500000)⟩,
   ⟨areaIndex (2,8,9),true,(13837/40000)⟩, ⟨areaIndex (1,8,9),true,(81783/250000)⟩, ⟨areaIndex (1,3,8),true,(162711/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[13, 6, 246, 21, 12, 240, 205],⟨areaIndex (5,7,9),true,(186149/1000000)⟩⟩, .regular ⟨.polynomial 16,[35, 236, 209, 23, 36, 238, 33],⟨areaIndex (3,5,8),true,(92209/500000)⟩⟩,
   .regular ⟨.polynomial 54,[210, 22, 35, 239, 1, 237, 34],⟨areaIndex (5,8,9),true,(82627/500000)⟩⟩, .regular ⟨.polynomial 55,[243, 226, 38, 46, 14, 227, 159],⟨areaIndex (1,7,8),true,(54621/500000)⟩⟩,
   .regular ⟨.polynomial 19,[244, 22, 217, 42, 10, 226, 161],⟨areaIndex (1,7,9),true,(14861/125000)⟩⟩, .regular ⟨.polynomial 65,[263, 33, 17, 249, 21, 227, 200],⟨areaIndex (0,2,7),true,(33269/200000)⟩⟩,
   .regular ⟨.polynomial 66,[264, 15, 18, 9, 22, 227, 201],⟨areaIndex (0,2,8),true,(125127/1000000)⟩⟩, .regular ⟨.polynomial 21,[45, 220, 25, 247, 250, 41, 202],⟨areaIndex (2,3,7),true,(51961/500000)⟩⟩,
   .regular ⟨.polynomial 67,[25, 218, 23, 243, 266, 34, 205],⟨areaIndex (0,4,8),true,(11999/125000)⟩⟩, .regular ⟨.polynomial 23,[32, 11, 249],⟨areaIndex (0,1,3),true,(410191/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[266, 1, 36],⟨areaIndex (0,3,4),true,(397943/1000000)⟩⟩, .regular ⟨.polynomial 26,[267, 38, 9],⟨areaIndex (0,3,5),true,(50843/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(50843/125000)⟩, ⟨areaIndex (0,3,4),true,(397943/1000000)⟩, ⟨areaIndex (0,1,3),true,(410191/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(11999/125000)⟩, ⟨areaIndex (2,3,7),true,(51961/500000)⟩, ⟨areaIndex (0,2,8),true,(125127/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(33269/200000)⟩, ⟨areaIndex (1,7,9),true,(14861/125000)⟩, ⟨areaIndex (1,7,8),true,(54621/500000)⟩,
   ⟨areaIndex (5,8,9),true,(82627/500000)⟩, ⟨areaIndex (3,5,8),true,(92209/500000)⟩, ⟨areaIndex (5,7,9),true,(186149/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 68,[3, 259, 221],⟨areaIndex (0,4,7),true,(35249/125000)⟩⟩, .regular ⟨.polynomial 27,[16, 248, 236],⟨areaIndex (1,2,4),true,(319787/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[254, 10, 49],⟨areaIndex (1,3,8),true,(16421/50000)⟩⟩, .regular ⟨.polynomial 57,[250, 11, 224],⟨areaIndex (1,4,7),true,(147621/500000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 12, 224],⟨areaIndex (1,5,7),true,(316531/1000000)⟩⟩, .regular ⟨.polynomial 58,[9, 241, 53],⟨areaIndex (2,3,4),true,(431321/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 55] ⟨areaIndex (1,2,5),true,(140657/1000000)⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,5),false,(568679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[223, 15, 266, 43, 9, 42, 236],⟨areaIndex (3,4,7),true,(235927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[224, 16, 267, 44, 277, 6, 46],⟨areaIndex (3,7,8),true,(5083/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[224, 50, 268, 16, 10, 41, 27],⟨areaIndex (3,5,7),true,(3968/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[223, 21, 50, 279, 269, 236, 22],⟨areaIndex (7,8,9),true,(102907/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(102907/1000000)⟩, ⟨areaIndex (3,5,7),true,(3968/15625)⟩, ⟨areaIndex (3,7,8),true,(5083/40000)⟩,
   ⟨areaIndex (3,4,7),true,(235927/1000000)⟩, ⟨areaIndex (2,4,5),false,(568679/1000000)⟩, ⟨areaIndex (1,2,5),true,(140657/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(431321/1000000)⟩, ⟨areaIndex (1,5,7),true,(316531/1000000)⟩, ⟨areaIndex (1,4,7),true,(147621/500000)⟩,
   ⟨areaIndex (1,3,8),true,(16421/50000)⟩, ⟨areaIndex (1,2,4),true,(319787/1000000)⟩, ⟨areaIndex (0,4,7),true,(35249/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[222, 3, 8, 264, 222],⟨areaIndex (1,4,7),false,(564711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[223, 51, 260, 10, 46, 262],⟨areaIndex (1,5,8),true,(22929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[224, 52, 261, 11, 222, 242],⟨areaIndex (4,8,9),false,(23127/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[224, 4, 10, 267, 224],⟨areaIndex (1,5,7),false,(643157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[225, 5, 11, 268, 271, 254, 46],⟨areaIndex (2,7,9),true,(30051/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 238, 25, 264, 287, 283, 42],⟨areaIndex (0,5,8),true,(129613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 238, 26, 4, 52, 248, 9],⟨areaIndex (3,4,8),true,(52503/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 239, 27, 5, 37, 36, 244],⟨areaIndex (3,8,9),true,(97361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 240, 28, 6, 52, 36, 32],⟨areaIndex (4,8,9),true,(102363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[190, 10, 255, 25, 292, 23, 291],⟨areaIndex (0,1,7),true,(19057/100000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 243],⟨areaIndex (1,3,4),true,(29077/40000)⟩⟩, .regular ⟨.polynomial 37,[13, 243],⟨areaIndex (1,3,5),true,(29077/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(29077/40000)⟩, ⟨areaIndex (1,3,4),true,(29077/40000)⟩, ⟨areaIndex (0,1,7),true,(19057/100000)⟩,
   ⟨areaIndex (4,8,9),true,(102363/500000)⟩, ⟨areaIndex (3,8,9),true,(97361/1000000)⟩, ⟨areaIndex (3,4,8),true,(52503/250000)⟩,
   ⟨areaIndex (0,5,8),true,(129613/1000000)⟩, ⟨areaIndex (2,7,9),true,(30051/200000)⟩, ⟨areaIndex (1,5,7),false,(643157/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(23127/50000)⟩, ⟨areaIndex (1,5,8),true,(22929/200000)⟩, ⟨areaIndex (1,4,7),false,(564711/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[245, 12],⟨areaIndex (1,4,9),true,(702757/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 245],⟨areaIndex (2,3,5),true,(29077/40000)⟩⟩,
   .regular ⟨.polynomial 40,[246, 14],⟨areaIndex (2,5,9),true,(702757/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 41, 279],⟨areaIndex (0,1,3),true,(412597/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 286, 35],⟨areaIndex (0,1,9),true,(201229/500000)⟩⟩, .regular ⟨.polynomial 61,[297, 11, 39],⟨areaIndex (0,3,5),true,(407031/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[33, 43, 9],⟨areaIndex (0,4,9),true,(100039/250000)⟩⟩, .regular ⟨.polynomial 43,[13, 290, 251],⟨areaIndex (0,5,7),true,(315613/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 45, 41],⟨areaIndex (0,5,9),true,(78861/200000)⟩⟩, .regular ⟨.polynomial 46,[285, 41, 23],⟨areaIndex (1,3,8),true,(329317/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[42, 41, 22],⟨areaIndex (1,8,9),true,(331037/1000000)⟩⟩, .regular ⟨.polynomial 69,[39, 271, 26],⟨areaIndex (2,3,4),true,(432849/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(432849/1000000)⟩, ⟨areaIndex (1,8,9),true,(331037/1000000)⟩, ⟨areaIndex (1,3,8),true,(329317/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(78861/200000)⟩, ⟨areaIndex (0,5,7),true,(315613/1000000)⟩, ⟨areaIndex (0,4,9),true,(100039/250000)⟩,
   ⟨areaIndex (0,3,5),true,(407031/1000000)⟩, ⟨areaIndex (0,1,9),true,(201229/500000)⟩, ⟨areaIndex (0,1,3),true,(412597/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(702757/1000000)⟩, ⟨areaIndex (2,3,5),true,(29077/40000)⟩, ⟨areaIndex (1,4,9),true,(702757/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 63,[267, 19, 24],⟨areaIndex (2,8,9),true,(173081/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 55, 292, 14, 245],⟨areaIndex (1,2,3),true,(14301/125000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 285, 4, 287, 248],⟨areaIndex (1,5,8),true,(57423/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 267, 16, 277, 207],⟨areaIndex (1,3,9),true,(108521/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 268, 278, 270, 208],⟨areaIndex (3,5,9),true,(661/6250)⟩⟩, .regular ⟨.polynomial 8,[278, 0, 14, 271, 210],⟨areaIndex (4,5,9),true,(10459/100000)⟩⟩,
   .regular ⟨.polynomial 64,[289, 5, 7, 277, 27],⟨areaIndex (1,2,8),true,(851/6250)⟩⟩, .regular ⟨.polynomial 12,[20, 301, 271, 21, 3, 42, 251],⟨areaIndex (0,3,7),true,(129727/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 49, 17, 312, 282, 26, 213],⟨areaIndex (0,8,9),true,(49969/500000)⟩⟩, .regular ⟨.polynomial 14,[44, 5, 303, 22, 14, 297, 262],⟨areaIndex (4,7,9),true,(7301/40000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 6, 304, 22, 13, 298, 263],⟨areaIndex (5,7,9),true,(18671/100000)⟩⟩, .regular ⟨.polynomial 16,[36, 294, 267, 24, 37, 296, 34],⟨areaIndex (3,5,8),true,(18547/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(18547/100000)⟩, ⟨areaIndex (5,7,9),true,(18671/100000)⟩, ⟨areaIndex (4,7,9),true,(7301/40000)⟩,
   ⟨areaIndex (0,8,9),true,(49969/500000)⟩, ⟨areaIndex (0,3,7),true,(129727/1000000)⟩, ⟨areaIndex (1,2,8),true,(851/6250)⟩,
   ⟨areaIndex (4,5,9),true,(10459/100000)⟩, ⟨areaIndex (3,5,9),true,(661/6250)⟩, ⟨areaIndex (1,3,9),true,(108521/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(57423/500000)⟩, ⟨areaIndex (1,2,3),true,(14301/125000)⟩, ⟨areaIndex (2,8,9),true,(173081/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 54,[268, 23, 36, 297, 1, 295, 35],⟨areaIndex (5,8,9),true,(33173/200000)⟩⟩, .regular ⟨.polynomial 55,[301, 284, 39, 47, 15, 285, 217],⟨areaIndex (1,7,8),true,(22167/200000)⟩⟩,
   .regular ⟨.polynomial 19,[302, 23, 275, 43, 10, 284, 219],⟨areaIndex (1,7,9),true,(59931/500000)⟩⟩, .regular ⟨.polynomial 65,[321, 34, 18, 307, 22, 285, 258],⟨areaIndex (0,2,7),true,(167483/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[322, 15, 19, 9, 23, 285, 259],⟨areaIndex (0,2,8),true,(31689/250000)⟩⟩, .regular ⟨.polynomial 21,[46, 278, 26, 305, 308, 42, 260],⟨areaIndex (2,3,7),true,(104907/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[26, 276, 24, 301, 324, 35, 263],⟨areaIndex (0,4,8),true,(96713/1000000)⟩⟩, .regular ⟨.polynomial 70,[19, 275, 285, 286, 292, 45, 224],⟨areaIndex (4,7,8),true,(93007/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[34, 12, 308],⟨areaIndex (0,1,3),true,(413297/1000000)⟩⟩, .regular ⟨.polynomial 25,[325, 2, 38],⟨areaIndex (0,3,4),true,(15989/40000)⟩⟩,
   .regular ⟨.polynomial 26,[326, 40, 10],⟨areaIndex (0,3,5),true,(408083/1000000)⟩⟩, .regular ⟨.polynomial 68,[4, 318, 3],⟨areaIndex (0,4,7),true,(1767/6250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(1767/6250)⟩, ⟨areaIndex (0,3,5),true,(408083/1000000)⟩, ⟨areaIndex (0,3,4),true,(15989/40000)⟩,
   ⟨areaIndex (0,1,3),true,(413297/1000000)⟩, ⟨areaIndex (4,7,8),true,(93007/1000000)⟩, ⟨areaIndex (0,4,8),true,(96713/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(104907/1000000)⟩, ⟨areaIndex (0,2,8),true,(31689/250000)⟩, ⟨areaIndex (0,2,7),true,(167483/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(59931/500000)⟩, ⟨areaIndex (1,7,8),true,(22167/200000)⟩, ⟨areaIndex (5,8,9),true,(33173/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[17, 307, 295],⟨areaIndex (1,2,4),true,(4027/12500)⟩⟩, .regular ⟨.polynomial 56,[313, 11, 51],⟨areaIndex (1,3,8),true,(33091/100000)⟩⟩,
   .regular ⟨.polynomial 57,[309, 12, 6],⟨areaIndex (1,4,7),true,(148421/500000)⟩⟩, .regular ⟨.polynomial 28,[24, 13, 283],⟨areaIndex (1,5,7),true,(318681/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 300, 55],⟨areaIndex (2,3,4),true,(216917/500000)⟩⟩, .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 57] ⟨areaIndex (1,2,5),true,(143073/1000000)⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,5),false,(283083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[282, 16, 325, 45, 9, 44, 295],⟨areaIndex (3,4,7),true,(236819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[283, 17, 326, 46, 336, 6, 48],⟨areaIndex (3,7,8),true,(31873/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[283, 52, 327, 17, 10, 43, 28],⟨areaIndex (3,5,7),true,(127227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[282, 22, 52, 338, 328, 295, 23],⟨areaIndex (7,8,9),true,(102967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[281, 3, 8, 323, 281],⟨areaIndex (1,4,7),false,(563819/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(563819/1000000)⟩, ⟨areaIndex (7,8,9),true,(102967/1000000)⟩, ⟨areaIndex (3,5,7),true,(127227/500000)⟩,
   ⟨areaIndex (3,7,8),true,(31873/250000)⟩, ⟨areaIndex (3,4,7),true,(236819/1000000)⟩, ⟨areaIndex (2,4,5),false,(283083/500000)⟩,
   ⟨areaIndex (1,2,5),true,(143073/1000000)⟩, ⟨areaIndex (2,3,4),true,(216917/500000)⟩, ⟨areaIndex (1,5,7),true,(318681/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(148421/500000)⟩, ⟨areaIndex (1,3,8),true,(33091/100000)⟩, ⟨areaIndex (1,2,4),true,(4027/12500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[282, 53, 319, 10, 48, 321],⟨areaIndex (1,5,8),true,(23007/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[283, 54, 320, 11, 281, 301],⟨areaIndex (4,8,9),false,(9201/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[283, 4, 10, 326, 283],⟨areaIndex (1,5,7),false,(128531/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[284, 5, 11, 327, 330, 313, 48],⟨areaIndex (2,7,9),true,(150273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 20, 26, 323, 346, 342, 44],⟨areaIndex (0,5,8),true,(129719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 297, 27, 4, 54, 307, 9],⟨areaIndex (3,4,8),true,(2631/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 298, 28, 5, 38, 37, 303],⟨areaIndex (3,8,9),true,(48723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 299, 29, 6, 54, 37, 33],⟨areaIndex (4,8,9),true,(102551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[249, 10, 314, 26, 351, 23, 350],⟨areaIndex (0,1,7),true,(7661/40000)⟩⟩, .regular ⟨.polynomial 36,[12, 25],⟨areaIndex (1,3,4),true,(727349/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 302],⟨areaIndex (1,3,5),true,(363671/500000)⟩⟩, .regular ⟨.polynomial 38,[27, 12],⟨areaIndex (1,4,9),true,(87853/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(87853/125000)⟩, ⟨areaIndex (1,3,5),true,(363671/500000)⟩, ⟨areaIndex (1,3,4),true,(727349/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(7661/40000)⟩, ⟨areaIndex (4,8,9),true,(102551/500000)⟩, ⟨areaIndex (3,8,9),true,(48723/500000)⟩,
   ⟨areaIndex (3,4,8),true,(2631/12500)⟩, ⟨areaIndex (0,5,8),true,(129719/1000000)⟩, ⟨areaIndex (2,7,9),true,(150273/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(128531/200000)⟩, ⟨areaIndex (4,8,9),false,(9201/20000)⟩, ⟨areaIndex (1,5,8),true,(23007/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[15, 304],⟨areaIndex (2,3,5),true,(363671/500000)⟩⟩, .regular ⟨.polynomial 40,[305, 14],⟨areaIndex (2,5,9),true,(702817/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 42, 338],⟨areaIndex (0,1,3),true,(103563/250000)⟩⟩, .regular ⟨.polynomial 60,[6, 345, 36],⟨areaIndex (0,1,9),true,(404387/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[356, 11, 40],⟨areaIndex (0,3,5),true,(408189/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 44, 9],⟨areaIndex (0,4,9),true,(401753/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 349, 310],⟨areaIndex (0,5,7),true,(315719/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 46, 42],⟨areaIndex (0,5,9),true,(197761/500000)⟩⟩,
   .regular ⟨.polynomial 46,[344, 42, 23],⟨areaIndex (1,3,8),true,(331327/1000000)⟩⟩, .regular ⟨.polynomial 62,[43, 42, 22],⟨areaIndex (1,8,9),true,(10427/31250)⟩⟩,
   .regular ⟨.polynomial 69,[40, 330, 26],⟨areaIndex (2,3,4),true,(217363/500000)⟩⟩, .regular ⟨.polynomial 63,[326, 19, 24],⟨areaIndex (2,8,9),true,(1082/3125)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(1082/3125)⟩, ⟨areaIndex (2,3,4),true,(217363/500000)⟩, ⟨areaIndex (1,8,9),true,(10427/31250)⟩,
   ⟨areaIndex (1,3,8),true,(331327/1000000)⟩, ⟨areaIndex (0,5,9),true,(197761/500000)⟩, ⟨areaIndex (0,5,7),true,(315719/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(401753/1000000)⟩, ⟨areaIndex (0,3,5),true,(408189/1000000)⟩, ⟨areaIndex (0,1,9),true,(404387/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(103563/250000)⟩, ⟨areaIndex (2,5,9),true,(702817/1000000)⟩, ⟨areaIndex (2,3,5),true,(363671/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 47,[35, 56, 351, 14, 304],⟨areaIndex (1,2,3),true,(1794/15625)⟩⟩, .regular ⟨.polynomial 4,[14, 344, 4, 346, 307],⟨areaIndex (1,5,8),true,(14391/125000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 326, 16, 336, 266],⟨areaIndex (1,3,9),true,(27157/250000)⟩⟩, .regular ⟨.polynomial 49,[14, 327, 337, 329, 267],⟨areaIndex (3,5,9),true,(105813/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[337, 0, 14, 330, 269],⟨areaIndex (4,5,9),true,(26153/250000)⟩⟩, .regular ⟨.polynomial 64,[348, 5, 7, 336, 27],⟨areaIndex (1,2,8),true,(137443/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 360, 330, 21, 3, 42, 310],⟨areaIndex (0,3,7),true,(16249/125000)⟩⟩, .regular ⟨.polynomial 53,[3, 50, 17, 371, 341, 26, 272],⟨areaIndex (0,8,9),true,(12519/125000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 5, 362, 22, 14, 356, 321],⟨areaIndex (4,7,9),true,(91463/500000)⟩⟩, .regular ⟨.polynomial 15,[14, 6, 363, 22, 13, 357, 322],⟨areaIndex (5,7,9),true,(7479/40000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 353, 326, 24, 37, 355, 34],⟨areaIndex (3,5,8),true,(37199/200000)⟩⟩, .regular ⟨.polynomial 54,[327, 23, 36, 356, 1, 354, 35],⟨areaIndex (5,8,9),true,(166193/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(166193/1000000)⟩, ⟨areaIndex (3,5,8),true,(37199/200000)⟩, ⟨areaIndex (5,7,9),true,(7479/40000)⟩,
   ⟨areaIndex (4,7,9),true,(91463/500000)⟩, ⟨areaIndex (0,8,9),true,(12519/125000)⟩, ⟨areaIndex (0,3,7),true,(16249/125000)⟩,
   ⟨areaIndex (1,2,8),true,(137443/1000000)⟩, ⟨areaIndex (4,5,9),true,(26153/250000)⟩, ⟨areaIndex (3,5,9),true,(105813/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(27157/250000)⟩, ⟨areaIndex (1,5,8),true,(14391/125000)⟩, ⟨areaIndex (1,2,3),true,(1794/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 55,[360, 343, 39, 47, 15, 344, 276],⟨areaIndex (1,7,8),true,(111699/1000000)⟩⟩, .regular ⟨.polynomial 19,[361, 23, 334, 43, 10, 343, 278],⟨areaIndex (1,7,9),true,(30037/250000)⟩⟩,
   .regular ⟨.polynomial 65,[380, 34, 18, 366, 22, 344, 317],⟨areaIndex (0,2,7),true,(84077/500000)⟩⟩, .regular ⟨.polynomial 66,[381, 15, 19, 9, 23, 344, 318],⟨areaIndex (0,2,8),true,(3191/25000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 337, 26, 364, 367, 42, 319],⟨areaIndex (2,3,7),true,(105191/1000000)⟩⟩, .regular ⟨.polynomial 67,[26, 335, 24, 360, 383, 35, 322],⟨areaIndex (0,4,8),true,(97021/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[19, 334, 344, 345, 351, 45, 283],⟨areaIndex (4,7,8),true,(5833/62500)⟩⟩, .regular ⟨.polynomial 23,[34, 12, 367],⟨areaIndex (0,1,3),true,(414517/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[384, 2, 38],⟨areaIndex (0,3,4),true,(400501/1000000)⟩⟩, .regular ⟨.polynomial 26,[385, 40, 10],⟨areaIndex (0,3,5),true,(204357/500000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 377, 3],⟨areaIndex (0,4,7),true,(283349/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 366, 354],⟨areaIndex (1,2,4),true,(323443/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(323443/1000000)⟩, ⟨areaIndex (0,4,7),true,(283349/1000000)⟩, ⟨areaIndex (0,3,5),true,(204357/500000)⟩,
   ⟨areaIndex (0,3,4),true,(400501/1000000)⟩, ⟨areaIndex (0,1,3),true,(414517/1000000)⟩, ⟨areaIndex (4,7,8),true,(5833/62500)⟩,
   ⟨areaIndex (0,4,8),true,(97021/1000000)⟩, ⟨areaIndex (2,3,7),true,(105191/1000000)⟩, ⟨areaIndex (0,2,8),true,(3191/25000)⟩,
   ⟨areaIndex (0,2,7),true,(84077/500000)⟩, ⟨areaIndex (1,7,9),true,(30037/250000)⟩, ⟨areaIndex (1,7,8),true,(111699/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 56,[372, 11, 51],⟨areaIndex (1,3,8),true,(332191/1000000)⟩⟩, .regular ⟨.polynomial 57,[368, 12, 6],⟨areaIndex (1,4,7),true,(298027/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 13, 342],⟨areaIndex (1,5,7),true,(319827/1000000)⟩⟩, .regular ⟨.polynomial 58,[10, 359, 55],⟨areaIndex (2,3,4),true,(43501/100000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 57] ⟨areaIndex (1,2,5),true,(144437/1000000)⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,5),false,(56499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[341, 16, 384, 45, 9, 44, 354],⟨areaIndex (3,4,7),true,(4743/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[342, 17, 385, 46, 395, 6, 48],⟨areaIndex (3,7,8),true,(63851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[342, 52, 386, 17, 10, 43, 28],⟨areaIndex (3,5,7),true,(254689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[341, 22, 52, 397, 387, 354, 23],⟨areaIndex (7,8,9),true,(20599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[340, 3, 8, 382, 340],⟨areaIndex (1,4,7),false,(17609/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[341, 53, 378, 10, 48, 380],⟨areaIndex (1,5,8),true,(115231/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(115231/1000000)⟩, ⟨areaIndex (1,4,7),false,(17609/31250)⟩, ⟨areaIndex (7,8,9),true,(20599/200000)⟩,
   ⟨areaIndex (3,5,7),true,(254689/1000000)⟩, ⟨areaIndex (3,7,8),true,(63851/500000)⟩, ⟨areaIndex (3,4,7),true,(4743/20000)⟩,
   ⟨areaIndex (2,4,5),false,(56499/100000)⟩, ⟨areaIndex (1,2,5),true,(144437/1000000)⟩, ⟨areaIndex (2,3,4),true,(43501/100000)⟩,
   ⟨areaIndex (1,5,7),true,(319827/1000000)⟩, ⟨areaIndex (1,4,7),true,(298027/1000000)⟩, ⟨areaIndex (1,3,8),true,(332191/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[342, 54, 379, 11, 340, 360],⟨areaIndex (4,8,9),false,(458769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[342, 4, 10, 385, 342],⟨areaIndex (1,5,7),false,(32121/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[343, 5, 11, 386, 389, 372, 48],⟨areaIndex (2,7,9),true,(150279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 20, 26, 382, 405, 401, 44],⟨areaIndex (0,5,8),true,(64879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 356, 27, 4, 54, 366, 9],⟨areaIndex (3,4,8),true,(210687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 357, 28, 5, 38, 37, 362],⟨areaIndex (3,8,9),true,(9749/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 358, 29, 6, 54, 37, 33],⟨areaIndex (4,8,9),true,(205259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[308, 10, 373, 26, 410, 23, 409],⟨areaIndex (0,1,7),true,(191901/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 25],⟨areaIndex (1,3,4),true,(18197/25000)⟩⟩, .regular ⟨.polynomial 37,[13, 361],⟨areaIndex (1,3,5),true,(11368/15625)⟩⟩,
   .regular ⟨.polynomial 38,[27, 12],⟨areaIndex (1,4,9),true,(703173/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 363],⟨areaIndex (2,3,5),true,(11368/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(11368/15625)⟩, ⟨areaIndex (1,4,9),true,(703173/1000000)⟩, ⟨areaIndex (1,3,5),true,(11368/15625)⟩,
   ⟨areaIndex (1,3,4),true,(18197/25000)⟩, ⟨areaIndex (0,1,7),true,(191901/1000000)⟩, ⟨areaIndex (4,8,9),true,(205259/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(9749/100000)⟩, ⟨areaIndex (3,4,8),true,(210687/1000000)⟩, ⟨areaIndex (0,5,8),true,(64879/500000)⟩,
   ⟨areaIndex (2,7,9),true,(150279/1000000)⟩, ⟨areaIndex (1,5,7),false,(32121/50000)⟩, ⟨areaIndex (4,8,9),false,(458769/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 40,[364, 14],⟨areaIndex (2,5,9),true,(140569/200000)⟩⟩, .regular ⟨.polynomial 59,[5, 42, 397],⟨areaIndex (0,1,3),true,(414893/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[6, 404, 36],⟨areaIndex (0,1,9),true,(405049/1000000)⟩⟩, .regular ⟨.polynomial 61,[415, 11, 40],⟨areaIndex (0,3,5),true,(408753/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 44, 9],⟨areaIndex (0,4,9),true,(6288/15625)⟩⟩, .regular ⟨.polynomial 43,[13, 408, 369],⟨areaIndex (0,5,7),true,(157879/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 46, 42],⟨areaIndex (0,5,9),true,(396103/1000000)⟩⟩, .regular ⟨.polynomial 46,[403, 42, 23],⟨areaIndex (1,3,8),true,(332401/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[43, 42, 22],⟨areaIndex (1,8,9),true,(167421/500000)⟩⟩, .regular ⟨.polynomial 69,[40, 389, 26],⟨areaIndex (2,3,4),true,(435341/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[385, 19, 24],⟨areaIndex (2,8,9),true,(173137/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 56, 410, 14, 363],⟨areaIndex (1,2,3),true,(57533/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(57533/500000)⟩, ⟨areaIndex (2,8,9),true,(173137/500000)⟩, ⟨areaIndex (2,3,4),true,(435341/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(167421/500000)⟩, ⟨areaIndex (1,3,8),true,(332401/1000000)⟩, ⟨areaIndex (0,5,9),true,(396103/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(157879/500000)⟩, ⟨areaIndex (0,4,9),true,(6288/15625)⟩, ⟨areaIndex (0,3,5),true,(408753/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(405049/1000000)⟩, ⟨areaIndex (0,1,3),true,(414893/1000000)⟩, ⟨areaIndex (2,5,9),true,(140569/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 4,[14, 403, 4, 405, 366],⟨areaIndex (1,5,8),true,(57639/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 385, 16, 395, 325],⟨areaIndex (1,3,9),true,(108729/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 386, 396, 388, 326],⟨areaIndex (3,5,9),true,(1323/12500)⟩⟩, .regular ⟨.polynomial 8,[396, 0, 14, 389, 328],⟨areaIndex (4,5,9),true,(104623/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[407, 5, 7, 395, 27],⟨areaIndex (1,2,8),true,(138073/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 419, 389, 21, 3, 42, 369],⟨areaIndex (0,3,7),true,(26039/200000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 50, 17, 430, 400, 26, 331],⟨areaIndex (0,8,9),true,(50133/500000)⟩⟩, .regular ⟨.polynomial 14,[44, 5, 421, 22, 14, 415, 380],⟨areaIndex (4,7,9),true,(22901/125000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 6, 422, 22, 13, 416, 381],⟨areaIndex (5,7,9),true,(187123/1000000)⟩⟩, .regular ⟨.polynomial 16,[36, 412, 385, 24, 37, 414, 34],⟨areaIndex (3,5,8),true,(186271/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[386, 23, 36, 415, 1, 413, 35],⟨areaIndex (5,8,9),true,(83189/500000)⟩⟩, .regular ⟨.polynomial 55,[419, 402, 39, 47, 15, 403, 335],⟨areaIndex (1,7,8),true,(56079/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(56079/500000)⟩, ⟨areaIndex (5,8,9),true,(83189/500000)⟩, ⟨areaIndex (3,5,8),true,(186271/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(187123/1000000)⟩, ⟨areaIndex (4,7,9),true,(22901/125000)⟩, ⟨areaIndex (0,8,9),true,(50133/500000)⟩,
   ⟨areaIndex (0,3,7),true,(26039/200000)⟩, ⟨areaIndex (1,2,8),true,(138073/1000000)⟩, ⟨areaIndex (4,5,9),true,(104623/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(1323/12500)⟩, ⟨areaIndex (1,3,9),true,(108729/1000000)⟩, ⟨areaIndex (1,5,8),true,(57639/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 19,[420, 23, 393, 43, 10, 402, 337],⟨areaIndex (1,7,9),true,(60161/500000)⟩⟩, .regular ⟨.polynomial 65,[439, 34, 18, 425, 22, 403, 376],⟨areaIndex (0,2,7),true,(421/2500)⟩⟩,
   .regular ⟨.polynomial 66,[440, 15, 19, 9, 23, 403, 377],⟨areaIndex (0,2,8),true,(25609/200000)⟩⟩, .regular ⟨.polynomial 21,[46, 396, 26, 423, 426, 42, 378],⟨areaIndex (2,3,7),true,(105347/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[26, 394, 24, 419, 442, 35, 381],⟨areaIndex (0,4,8),true,(97153/1000000)⟩⟩, .regular ⟨.polynomial 70,[19, 393, 403, 404, 410, 45, 342],⟨areaIndex (4,7,8),true,(18691/200000)⟩⟩,
   .regular ⟨.polynomial 23,[34, 12, 426],⟨areaIndex (0,1,3),true,(51887/125000)⟩⟩, .regular ⟨.polynomial 25,[443, 2, 38],⟨areaIndex (0,3,4),true,(10021/25000)⟩⟩,
   .regular ⟨.polynomial 26,[444, 40, 10],⟨areaIndex (0,3,5),true,(409029/1000000)⟩⟩, .regular ⟨.polynomial 68,[4, 436, 3],⟨areaIndex (0,4,7),true,(35451/125000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 425, 413],⟨areaIndex (1,2,4),true,(324073/1000000)⟩⟩, .regular ⟨.polynomial 56,[431, 11, 51],⟨areaIndex (1,3,8),true,(16643/50000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(16643/50000)⟩, ⟨areaIndex (1,2,4),true,(324073/1000000)⟩, ⟨areaIndex (0,4,7),true,(35451/125000)⟩,
   ⟨areaIndex (0,3,5),true,(409029/1000000)⟩, ⟨areaIndex (0,3,4),true,(10021/25000)⟩, ⟨areaIndex (0,1,3),true,(51887/125000)⟩,
   ⟨areaIndex (4,7,8),true,(18691/200000)⟩, ⟨areaIndex (0,4,8),true,(97153/1000000)⟩, ⟨areaIndex (2,3,7),true,(105347/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(25609/200000)⟩, ⟨areaIndex (0,2,7),true,(421/2500)⟩, ⟨areaIndex (1,7,9),true,(60161/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 57,[427, 12, 6],⟨areaIndex (1,4,7),true,(298613/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 13, 401],⟨areaIndex (1,5,7),true,(80109/250000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 418, 55],⟨areaIndex (2,3,4),true,(435497/1000000)⟩⟩, .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 57] ⟨areaIndex (1,2,5),true,(145091/1000000)⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,5),false,(564503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[400, 16, 443, 45, 9, 44, 413],⟨areaIndex (3,4,7),true,(118683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[401, 17, 444, 46, 454, 6, 48],⟨areaIndex (3,7,8),true,(127811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[401, 52, 445, 17, 10, 43, 28],⟨areaIndex (3,5,7),true,(50961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[400, 22, 52, 456, 446, 413, 23],⟨areaIndex (7,8,9),true,(103011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[399, 3, 8, 441, 399],⟨areaIndex (1,4,7),false,(70409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[400, 53, 437, 10, 48, 439],⟨areaIndex (1,5,8),true,(115333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[401, 54, 438, 11, 399, 419],⟨areaIndex (4,8,9),false,(4581/10000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(4581/10000)⟩, ⟨areaIndex (1,5,8),true,(115333/1000000)⟩, ⟨areaIndex (1,4,7),false,(70409/125000)⟩,
   ⟨areaIndex (7,8,9),true,(103011/1000000)⟩, ⟨areaIndex (3,5,7),true,(50961/200000)⟩, ⟨areaIndex (3,7,8),true,(127811/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(118683/500000)⟩, ⟨areaIndex (2,4,5),false,(564503/1000000)⟩, ⟨areaIndex (1,2,5),true,(145091/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(435497/1000000)⟩, ⟨areaIndex (1,5,7),true,(80109/250000)⟩, ⟨areaIndex (1,4,7),true,(298613/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[401, 4, 10, 444, 401],⟨areaIndex (1,5,7),false,(10036/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[402, 5, 11, 445, 448, 431, 48],⟨areaIndex (2,7,9),true,(75141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 20, 26, 441, 464, 460, 44],⟨areaIndex (0,5,8),true,(64889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 415, 27, 4, 54, 425, 9],⟨areaIndex (3,4,8),true,(210847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 416, 28, 5, 38, 37, 421],⟨areaIndex (3,8,9),true,(97519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 417, 29, 6, 54, 37, 33],⟨areaIndex (4,8,9),true,(102699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[367, 10, 432, 26, 469, 23, 468],⟨areaIndex (0,1,7),true,(192079/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 25],⟨areaIndex (1,3,4),true,(182029/250000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 420],⟨areaIndex (1,3,5),true,(727661/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 12],⟨areaIndex (1,4,9),true,(175829/250000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 422],⟨areaIndex (2,3,5),true,(727661/1000000)⟩⟩, .regular ⟨.polynomial 40,[423, 14],⟨areaIndex (2,5,9),true,(702861/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(702861/1000000)⟩, ⟨areaIndex (2,3,5),true,(727661/1000000)⟩, ⟨areaIndex (1,4,9),true,(175829/250000)⟩,
   ⟨areaIndex (1,3,5),true,(727661/1000000)⟩, ⟨areaIndex (1,3,4),true,(182029/250000)⟩, ⟨areaIndex (0,1,7),true,(192079/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(102699/500000)⟩, ⟨areaIndex (3,8,9),true,(97519/1000000)⟩, ⟨areaIndex (3,4,8),true,(210847/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64889/500000)⟩, ⟨areaIndex (2,7,9),true,(75141/500000)⟩, ⟨areaIndex (1,5,7),false,(10036/15625)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 59,[5, 42, 456],⟨areaIndex (0,1,3),true,(207637/500000)⟩⟩, .regular ⟨.polynomial 60,[6, 463, 36],⟨areaIndex (0,1,9),true,(405401/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[474, 11, 40],⟨areaIndex (0,3,5),true,(409049/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 44, 9],⟨areaIndex (0,4,9),true,(402817/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 467, 428],⟨areaIndex (0,5,7),true,(157889/500000)⟩⟩, .regular ⟨.polynomial 44,[14, 46, 42],⟨areaIndex (0,5,9),true,(198211/500000)⟩⟩,
   .regular ⟨.polynomial 46,[462, 42, 23],⟨areaIndex (1,3,8),true,(332969/1000000)⟩⟩, .regular ⟨.polynomial 62,[43, 42, 22],⟨areaIndex (1,8,9),true,(335491/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[40, 448, 26],⟨areaIndex (2,3,4),true,(435713/1000000)⟩⟩, .regular ⟨.polynomial 63,[444, 19, 24],⟨areaIndex (2,8,9),true,(346293/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 56, 469, 14, 422],⟨areaIndex (1,2,3),true,(28801/250000)⟩⟩, .regular ⟨.polynomial 4,[14, 462, 4, 464, 425],⟨areaIndex (1,5,8),true,(115357/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(115357/1000000)⟩, ⟨areaIndex (1,2,3),true,(28801/250000)⟩, ⟨areaIndex (2,8,9),true,(346293/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(435713/1000000)⟩, ⟨areaIndex (1,8,9),true,(335491/1000000)⟩, ⟨areaIndex (1,3,8),true,(332969/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(198211/500000)⟩, ⟨areaIndex (0,5,7),true,(157889/500000)⟩, ⟨areaIndex (0,4,9),true,(402817/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(409049/1000000)⟩, ⟨areaIndex (0,1,9),true,(405401/1000000)⟩, ⟨areaIndex (0,1,3),true,(207637/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 48,[1, 444, 16, 454, 384],⟨areaIndex (1,3,9),true,(108777/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 445, 455, 447, 385],⟨areaIndex (3,5,9),true,(21171/200000)⟩⟩,
   .regular ⟨.polynomial 8,[455, 0, 14, 448, 387],⟨areaIndex (4,5,9),true,(10463/100000)⟩⟩, .regular ⟨.polynomial 64,[466, 5, 7, 454, 27],⟨areaIndex (1,2,8),true,(13841/100000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 478, 448, 21, 3, 42, 428],⟨areaIndex (0,3,7),true,(26057/200000)⟩⟩, .regular ⟨.polynomial 53,[3, 50, 17, 489, 459, 26, 390],⟨areaIndex (0,8,9),true,(100319/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 5, 480, 22, 14, 474, 439],⟨areaIndex (4,7,9),true,(91671/500000)⟩⟩, .regular ⟨.polynomial 15,[14, 6, 481, 22, 13, 475, 440],⟨areaIndex (5,7,9),true,(117/625)⟩⟩,
   .regular ⟨.polynomial 16,[36, 471, 444, 24, 37, 473, 34],⟨areaIndex (3,5,8),true,(186421/1000000)⟩⟩, .regular ⟨.polynomial 54,[445, 23, 36, 474, 1, 472, 35],⟨areaIndex (5,8,9),true,(166481/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[478, 461, 39, 47, 15, 462, 394],⟨areaIndex (1,7,8),true,(14049/125000)⟩⟩, .regular ⟨.polynomial 19,[479, 23, 452, 43, 10, 461, 396],⟨areaIndex (1,7,9),true,(60203/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(60203/500000)⟩, ⟨areaIndex (1,7,8),true,(14049/125000)⟩, ⟨areaIndex (5,8,9),true,(166481/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(186421/1000000)⟩, ⟨areaIndex (5,7,9),true,(117/625)⟩, ⟨areaIndex (4,7,9),true,(91671/500000)⟩,
   ⟨areaIndex (0,8,9),true,(100319/1000000)⟩, ⟨areaIndex (0,3,7),true,(26057/200000)⟩, ⟨areaIndex (1,2,8),true,(13841/100000)⟩,
   ⟨areaIndex (4,5,9),true,(10463/100000)⟩, ⟨areaIndex (3,5,9),true,(21171/200000)⟩, ⟨areaIndex (1,3,9),true,(108777/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 65,[498, 34, 18, 484, 22, 462, 435],⟨areaIndex (0,2,7),true,(42133/250000)⟩⟩, .regular ⟨.polynomial 66,[499, 15, 19, 9, 23, 462, 436],⟨areaIndex (0,2,8),true,(128263/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[46, 455, 26, 482, 485, 42, 437],⟨areaIndex (2,3,7),true,(52711/500000)⟩⟩, .regular ⟨.polynomial 67,[26, 453, 24, 478, 501, 35, 440],⟨areaIndex (0,4,8),true,(6077/62500)⟩⟩,
   .regular ⟨.polynomial 70,[19, 452, 462, 463, 469, 45, 401],⟨areaIndex (4,7,8),true,(93527/1000000)⟩⟩, .regular ⟨.polynomial 23,[34, 12, 485],⟨areaIndex (0,1,3),true,(103841/250000)⟩⟩,
   .regular ⟨.polynomial 25,[502, 2, 38],⟨areaIndex (0,3,4),true,(401079/1000000)⟩⟩, .regular ⟨.polynomial 26,[503, 40, 10],⟨areaIndex (0,3,5),true,(409199/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 495, 3],⟨areaIndex (0,4,7),true,(283759/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 484, 472],⟨areaIndex (1,2,4),true,(32441/100000)⟩⟩,
   .regular ⟨.polynomial 56,[490, 11, 51],⟨areaIndex (1,3,8),true,(333203/1000000)⟩⟩, .regular ⟨.polynomial 57,[486, 12, 6],⟨areaIndex (1,4,7),true,(298919/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(298919/1000000)⟩, ⟨areaIndex (1,3,8),true,(333203/1000000)⟩, ⟨areaIndex (1,2,4),true,(32441/100000)⟩,
   ⟨areaIndex (0,4,7),true,(283759/1000000)⟩, ⟨areaIndex (0,3,5),true,(409199/1000000)⟩, ⟨areaIndex (0,3,4),true,(401079/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(103841/250000)⟩, ⟨areaIndex (4,7,8),true,(93527/1000000)⟩, ⟨areaIndex (0,4,8),true,(6077/62500)⟩,
   ⟨areaIndex (2,3,7),true,(52711/500000)⟩, ⟨areaIndex (0,2,8),true,(128263/1000000)⟩, ⟨areaIndex (0,2,7),true,(42133/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 28,[24, 13, 460],⟨areaIndex (1,5,7),true,(320749/1000000)⟩⟩, .regular ⟨.polynomial 58,[10, 477, 55],⟨areaIndex (2,3,4),true,(108947/250000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [4, 57] ⟨areaIndex (1,2,5),true,(36349/250000)⟩, .regular ⟨.polynomial 35,[1],⟨areaIndex (2,4,5),false,(141053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[459, 16, 502, 45, 9, 44, 472],⟨areaIndex (3,4,7),true,(237481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[460, 17, 503, 46, 513, 6, 48],⟨areaIndex (3,7,8),true,(31967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[460, 52, 504, 17, 10, 43, 28],⟨areaIndex (3,5,7),true,(63717/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[460, 51, 15, 515, 505, 472, 24],⟨areaIndex (7,8,9),true,(103023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[458, 3, 8, 500, 458],⟨areaIndex (1,4,7),false,(563157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[459, 53, 496, 10, 48, 498],⟨areaIndex (1,5,8),true,(23077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[460, 54, 497, 11, 458, 478],⟨areaIndex (4,8,9),false,(457757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[460, 4, 10, 503, 460],⟨areaIndex (1,5,7),false,(642241/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(642241/1000000)⟩, ⟨areaIndex (4,8,9),false,(457757/1000000)⟩, ⟨areaIndex (1,5,8),true,(23077/200000)⟩,
   ⟨areaIndex (1,4,7),false,(563157/1000000)⟩, ⟨areaIndex (7,8,9),true,(103023/1000000)⟩, ⟨areaIndex (3,5,7),true,(63717/250000)⟩,
   ⟨areaIndex (3,7,8),true,(31967/250000)⟩, ⟨areaIndex (3,4,7),true,(237481/1000000)⟩, ⟨areaIndex (2,4,5),false,(141053/250000)⟩,
   ⟨areaIndex (1,2,5),true,(36349/250000)⟩, ⟨areaIndex (2,3,4),true,(108947/250000)⟩, ⟨areaIndex (1,5,7),true,(320749/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[461, 5, 11, 504, 507, 490, 48],⟨areaIndex (2,7,9),true,(150283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 20, 26, 500, 523, 519, 44],⟨areaIndex (0,5,8),true,(129789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[2, 474, 27, 4, 54, 484, 9],⟨areaIndex (3,4,8),true,(8437/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[3, 475, 28, 5, 38, 37, 480],⟨areaIndex (3,8,9),true,(48767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[4, 476, 29, 6, 54, 37, 33],⟨areaIndex (4,8,9),true,(25683/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[426, 10, 491, 26, 528, 23, 527],⟨areaIndex (0,1,7),true,(192161/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 25],⟨areaIndex (1,3,4),true,(145649/200000)⟩⟩, .regular ⟨.polynomial 37,[13, 479],⟨areaIndex (1,3,5),true,(363859/500000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 12],⟨areaIndex (1,4,9),true,(3517/5000)⟩⟩, .regular ⟨.polynomial 39,[15, 481],⟨areaIndex (2,3,5),true,(363859/500000)⟩⟩,
   .regular ⟨.polynomial 40,[482, 14],⟨areaIndex (2,5,9),true,(702873/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 42, 515],⟨areaIndex (0,1,3),true,(207723/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(207723/500000)⟩, ⟨areaIndex (2,5,9),true,(702873/1000000)⟩, ⟨areaIndex (2,3,5),true,(363859/500000)⟩,
   ⟨areaIndex (1,4,9),true,(3517/5000)⟩, ⟨areaIndex (1,3,5),true,(363859/500000)⟩, ⟨areaIndex (1,3,4),true,(145649/200000)⟩,
   ⟨areaIndex (0,1,7),true,(192161/1000000)⟩, ⟨areaIndex (4,8,9),true,(25683/125000)⟩, ⟨areaIndex (3,8,9),true,(48767/500000)⟩,
   ⟨areaIndex (3,4,8),true,(8437/40000)⟩, ⟨areaIndex (0,5,8),true,(129789/1000000)⟩, ⟨areaIndex (2,7,9),true,(150283/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 60,[6, 522, 36],⟨areaIndex (0,1,9),true,(405567/1000000)⟩⟩, .regular ⟨.polynomial 61,[533, 11, 40],⟨areaIndex (0,3,5),true,(40921/100000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 44, 9],⟨areaIndex (0,4,9),true,(80603/200000)⟩⟩, .regular ⟨.polynomial 43,[13, 526, 487],⟨areaIndex (0,5,7),true,(315789/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 46, 42],⟨areaIndex (0,5,9),true,(396589/1000000)⟩⟩, .regular ⟨.polynomial 46,[521, 42, 23],⟨areaIndex (1,3,8),true,(16663/50000)⟩⟩,
   .regular ⟨.polynomial 62,[43, 42, 22],⟨areaIndex (1,8,9),true,(335821/1000000)⟩⟩, .regular ⟨.polynomial 69,[40, 507, 26],⟨areaIndex (2,3,4),true,(435903/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[503, 19, 24],⟨areaIndex (2,8,9),true,(173153/500000)⟩⟩, .regular ⟨.polynomial 47,[35, 56, 528, 14, 481],⟨areaIndex (1,2,3),true,(28819/250000)⟩⟩,
   .regular ⟨.polynomial 4,[14, 521, 4, 523, 484],⟨areaIndex (1,5,8),true,(115397/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 503, 16, 513, 443],⟨areaIndex (1,3,9),true,(108803/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(108803/1000000)⟩, ⟨areaIndex (1,5,8),true,(115397/1000000)⟩, ⟨areaIndex (1,2,3),true,(28819/250000)⟩,
   ⟨areaIndex (2,8,9),true,(173153/500000)⟩, ⟨areaIndex (2,3,4),true,(435903/1000000)⟩, ⟨areaIndex (1,8,9),true,(335821/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(16663/50000)⟩, ⟨areaIndex (0,5,9),true,(396589/1000000)⟩, ⟨areaIndex (0,5,7),true,(315789/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(80603/200000)⟩, ⟨areaIndex (0,3,5),true,(40921/100000)⟩, ⟨areaIndex (0,1,9),true,(405567/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 49,[14, 504, 514, 506, 444],⟨areaIndex (3,5,9),true,(52931/500000)⟩⟩, .regular ⟨.polynomial 64,[524, 4, 6, 512, 26],⟨areaIndex (1,2,8),true,(17323/125000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 48, 15, 546, 516, 24, 447],⟨areaIndex (0,8,9),true,(25087/250000)⟩⟩, .regular ⟨.polynomial 14,[42, 3, 537, 20, 12, 531, 496],⟨areaIndex (4,7,9),true,(36683/200000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 4, 538, 20, 11, 532, 497],⟨areaIndex (5,7,9),true,(187241/1000000)⟩⟩, .regular ⟨.polynomial 16,[34, 528, 501, 22, 35, 530, 32],⟨areaIndex (3,5,8),true,(186501/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[502, 21, 34, 531, 1, 529, 33],⟨areaIndex (5,8,9),true,(83269/500000)⟩⟩, .regular ⟨.polynomial 55,[535, 518, 37, 45, 13, 519, 451],⟨areaIndex (1,7,8),true,(22503/200000)⟩⟩,
   .regular ⟨.polynomial 19,[536, 21, 509, 41, 8, 518, 453],⟨areaIndex (1,7,9),true,(60223/500000)⟩⟩, .regular ⟨.polynomial 65,[555, 32, 16, 541, 20, 519, 492],⟨areaIndex (0,2,7),true,(33719/200000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 508, 20, 533, 556, 31, 495],⟨areaIndex (0,4,8),true,(97271/1000000)⟩⟩, .regular ⟨.polynomial 70,[15, 507, 517, 518, 524, 41, 456],⟨areaIndex (4,7,8),true,(23391/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(23391/250000)⟩, ⟨areaIndex (0,4,8),true,(97271/1000000)⟩, ⟨areaIndex (0,2,7),true,(33719/200000)⟩,
   ⟨areaIndex (1,7,9),true,(60223/500000)⟩, ⟨areaIndex (1,7,8),true,(22503/200000)⟩, ⟨areaIndex (5,8,9),true,(83269/500000)⟩,
   ⟨areaIndex (3,5,8),true,(186501/1000000)⟩, ⟨areaIndex (5,7,9),true,(187241/1000000)⟩, ⟨areaIndex (4,7,9),true,(36683/200000)⟩,
   ⟨areaIndex (0,8,9),true,(25087/250000)⟩, ⟨areaIndex (1,2,8),true,(17323/125000)⟩, ⟨areaIndex (3,5,9),true,(52931/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 25,[556, 1, 33],⟨areaIndex (0,3,4),true,(100299/250000)⟩⟩, .regular ⟨.polynomial 26,[557, 35, 7],⟨areaIndex (0,3,5),true,(40929/100000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 537, 525],⟨areaIndex (1,2,4),true,(40573/125000)⟩⟩, .regular ⟨.polynomial 56,[543, 7, 45],⟨areaIndex (1,3,8),true,(333383/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[539, 8, 4],⟨areaIndex (1,4,7),true,(299079/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 9, 513],⟨areaIndex (1,5,7),true,(20057/62500)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [3, 50] ⟨areaIndex (1,2,5),true,(145567/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[510, 10, 553, 37, 6, 36, 523],⟨areaIndex (3,4,7),true,(237539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[511, 11, 554, 38, 564, 4, 40],⟨areaIndex (3,7,8),true,(63949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[511, 44, 555, 11, 7, 35, 20],⟨areaIndex (3,5,7),true,(2549/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[511, 43, 11, 566, 556, 523, 18],⟨areaIndex (7,8,9),true,(103031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[509, 3, 6, 551, 509],⟨areaIndex (1,4,7),false,(563099/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(563099/1000000)⟩, ⟨areaIndex (7,8,9),true,(103031/1000000)⟩, ⟨areaIndex (3,5,7),true,(2549/10000)⟩,
   ⟨areaIndex (3,7,8),true,(63949/500000)⟩, ⟨areaIndex (3,4,7),true,(237539/1000000)⟩, ⟨areaIndex (1,2,5),true,(145567/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(20057/62500)⟩, ⟨areaIndex (1,4,7),true,(299079/1000000)⟩, ⟨areaIndex (1,3,8),true,(333383/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(40573/125000)⟩, ⟨areaIndex (0,3,5),true,(40929/100000)⟩, ⟨areaIndex (0,3,4),true,(100299/250000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[510, 45, 547, 8, 508, 528],⟨areaIndex (4,8,9),false,(457577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[510, 3, 7, 553, 556, 539, 38],⟨areaIndex (2,7,9),true,(37571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 14, 18, 549, 572, 568, 34],⟨areaIndex (0,5,8),true,(25959/200000)⟩⟩, .regular ⟨.polynomial 36,[6, 15],⟨areaIndex (1,3,4),true,(91039/125000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 524],⟨areaIndex (1,3,5),true,(181937/250000)⟩⟩, .regular ⟨.polynomial 38,[17, 6],⟨areaIndex (1,4,9),true,(140689/200000)⟩⟩,
   .regular ⟨.polynomial 71,[526, 7],⟨areaIndex (1,5,9),true,(702881/1000000)⟩⟩, .regular ⟨.polynomial 40,[527, 8],⟨areaIndex (2,5,9),true,(702881/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 567, 528],⟨areaIndex (0,5,7),true,(63159/200000)⟩⟩, .regular ⟨.polynomial 44,[6, 30, 26],⟨areaIndex (0,5,9),true,(396681/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 25, 11],⟨areaIndex (1,8,9),true,(41999/125000)⟩⟩, .regular ⟨.polynomial 63,[542, 9, 12],⟨areaIndex (2,8,9),true,(69263/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(69263/200000)⟩, ⟨areaIndex (1,8,9),true,(41999/125000)⟩, ⟨areaIndex (0,5,9),true,(396681/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(63159/200000)⟩, ⟨areaIndex (2,5,9),true,(702881/1000000)⟩, ⟨areaIndex (1,5,9),true,(702881/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(140689/200000)⟩, ⟨areaIndex (1,3,5),true,(181937/250000)⟩, ⟨areaIndex (1,3,4),true,(91039/125000)⟩,
   ⟨areaIndex (0,5,8),true,(25959/200000)⟩, ⟨areaIndex (2,7,9),true,(37571/250000)⟩, ⟨areaIndex (4,8,9),false,(457577/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 47,[21, 36, 567, 8, 520],⟨areaIndex (1,2,3),true,(115313/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 541, 9, 551, 481],⟨areaIndex (1,3,9),true,(108817/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[561, 2, 3, 549, 13],⟨areaIndex (1,2,8),true,(5547/40000)⟩⟩, .regular ⟨.polynomial 15,[6, 1, 573, 10, 5, 567, 532],⟨areaIndex (5,7,9),true,(187263/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 563, 536, 12, 19, 565, 16],⟨areaIndex (3,5,8),true,(186543/1000000)⟩⟩, .regular ⟨.polynomial 54,[537, 11, 18, 566, 1, 564, 17],⟨areaIndex (5,8,9),true,(20821/125000)⟩⟩,
   .regular ⟨.polynomial 19,[570, 10, 543, 23, 4, 552, 487],⟨areaIndex (1,7,9),true,(120469/1000000)⟩⟩, .regular ⟨.polynomial 26,[587, 16, 2],⟨areaIndex (0,3,5),true,(204669/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 567, 555],⟨areaIndex (1,2,4),true,(12987/40000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(12987/40000)⟩, ⟨areaIndex (0,3,5),true,(204669/500000)⟩, ⟨areaIndex (1,7,9),true,(120469/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(20821/125000)⟩, ⟨areaIndex (3,5,8),true,(186543/1000000)⟩, ⟨areaIndex (5,7,9),true,(187263/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(5547/40000)⟩, ⟨areaIndex (1,3,9),true,(108817/1000000)⟩, ⟨areaIndex (1,2,3),true,(115313/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(204669/500000)⟩,
   ⟨areaIndex (0,3,5),false,(874367/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(12987/40000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(91039/125000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(702881/1000000)⟩, ⟨areaIndex (1,7,9),true,(120469/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(702881/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(20821/125000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmppmStage1
