module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(605803/1000000)), ((21139/200000),(285693/1000000)), ((17631/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(285693/1000000)), ((648577/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((373651/1000000),(440803/500000)), ((151979/1000000),(161013/250000)), ((37499/125000),(780949/1000000)), ((1723/4000),(54223/62500)), ((665743/1000000),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(818222901/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,8,9),false,(284467630079/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(16429951703/20000000000)⟩, ⟨areaIndex (2,3,8),false,(78779700033/125000000000)⟩, ⟨areaIndex (2,3,5),false,(38360317/40000000)⟩,
   ⟨areaIndex (2,3,4),false,(5394641/6250000)⟩, ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(285693/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(159107619103/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(714307/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(13636463169/100000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(308147125479/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(5944563269/25000000000)⟩,
   ⟨areaIndex (0,2,3),true,(6683338469/20000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (818222901/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (284467630079/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (16429951703/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (78779700033/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (38360317/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (5394641/6250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95719627307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (285693/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (159107619103/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (714307/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (13636463169/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (308147125479/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5944563269/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6683338469/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 4 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 5 2 4 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 9 0 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 9 2 3 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 8 0 2 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 8 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,7,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,8,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (3,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 8 1 2 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,4,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 9 0 1 3 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,4,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[47, 45, 18],⟨areaIndex (0,4,9),true,(80591/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 35, 26],⟨areaIndex (2,4,8),false,(491143/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 33, 36, 34, 8],⟨areaIndex (2,5,8),true,(5447/50000)⟩⟩, .regular ⟨.polynomial 3,[40, 32, 38, 34, 7],⟨areaIndex (2,4,7),true,(29033/250000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 33, 39, 1, 8],⟨areaIndex (2,5,7),true,(29621/250000)⟩⟩, .regular ⟨.polynomial 5,[42, 29, 39, 31, 10],⟨areaIndex (3,4,8),true,(23589/250000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 23, 33, 0, 4],⟨areaIndex (3,8,9),true,(106429/1000000)⟩⟩, .regular ⟨.polynomial 7,[25, 65, 52, 49, 6, 47, 17],⟨areaIndex (0,4,7),true,(79791/500000)⟩⟩,
   .regular ⟨.polynomial 8,[24, 66, 53, 49, 54, 48, 18],⟨areaIndex (0,5,7),true,(28713/200000)⟩⟩, .regular ⟨.polynomial 9,[26, 45, 36, 35, 39, 33, 9],⟨areaIndex (2,4,8),true,(142303/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 27, 34, 9, 59, 30, 11],⟨areaIndex (0,5,8),true,(11631/125000)⟩⟩, .regular ⟨.polynomial 11,[47, 28, 35, 41, 45, 31, 12],⟨areaIndex (2,5,8),true,(6711/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(6711/40000)⟩, ⟨areaIndex (0,5,8),true,(11631/125000)⟩, ⟨areaIndex (2,4,8),true,(142303/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(28713/200000)⟩, ⟨areaIndex (0,4,7),true,(79791/500000)⟩, ⟨areaIndex (3,8,9),true,(106429/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23589/250000)⟩, ⟨areaIndex (2,5,7),true,(29621/250000)⟩, ⟨areaIndex (2,4,7),true,(29033/250000)⟩,
   ⟨areaIndex (2,5,8),true,(5447/50000)⟩, ⟨areaIndex (2,4,8),false,(491143/1000000)⟩, ⟨areaIndex (0,4,9),true,(80591/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 31, 64, 41, 65, 35, 18],⟨areaIndex (0,7,8),true,(47413/500000)⟩⟩, .regular ⟨.polynomial 13,[39, 42, 45, 36, 49, 32, 19],⟨areaIndex (5,7,8),true,(12023/125000)⟩⟩,
   .regular ⟨.polynomial 14,[40, 41, 46, 7, 50, 31, 20],⟨areaIndex (5,8,9),true,(117869/1000000)⟩⟩, .regular ⟨.polynomial 15,[64, 4, 39],⟨areaIndex (0,3,5),true,(34881/125000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 61, 34],⟨areaIndex (0,4,9),true,(172791/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 62, 33],⟨areaIndex (0,5,9),true,(65913/200000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 63, 33],⟨areaIndex (0,8,9),true,(140413/500000)⟩⟩, .regular ⟨.polynomial 19,[25, 54, 15],⟨areaIndex (3,4,7),false,(654011/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[26, 10, 14],⟨areaIndex (2,3,8),false,(156621/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 49, 37],⟨areaIndex (2,5,9),true,(76121/250000)⟩⟩,
   .regular ⟨.polynomial 22,[46, 45, 8],⟨areaIndex (3,5,7),true,(35273/125000)⟩⟩, .regular ⟨.polynomial 23,[47, 16, 8],⟨areaIndex (3,5,9),true,(158649/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(158649/500000)⟩, ⟨areaIndex (3,5,7),true,(35273/125000)⟩, ⟨areaIndex (2,5,9),true,(76121/250000)⟩,
   ⟨areaIndex (2,3,8),false,(156621/250000)⟩, ⟨areaIndex (3,4,7),false,(654011/1000000)⟩, ⟨areaIndex (0,8,9),true,(140413/500000)⟩,
   ⟨areaIndex (0,5,9),true,(65913/200000)⟩, ⟨areaIndex (0,4,9),true,(172791/500000)⟩, ⟨areaIndex (0,3,5),true,(34881/125000)⟩,
   ⟨areaIndex (5,8,9),true,(117869/1000000)⟩, ⟨areaIndex (5,7,8),true,(12023/125000)⟩, ⟨areaIndex (0,7,8),true,(47413/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[68],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 25,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[63],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 49, 72, 77, 86, 71, 70],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[41, 63, 68, 0, 67, 60, 54],⟨areaIndex (4,5,7),true,(48201/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[39, 51, 67, 69, 86, 81, 12],⟨areaIndex (0,4,7),true,(164133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[40, 52, 68, 70, 86, 14, 12],⟨areaIndex (0,5,7),true,(4651/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[41, 53, 69, 71, 86, 80, 12],⟨areaIndex (0,7,8),true,(58907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[38, 26, 22, 66, 91, 90, 89],⟨areaIndex (0,1,8),true,(27501/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[39, 27, 23, 67, 8, 74, 72],⟨areaIndex (1,5,8),true,(10607/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[8, 58, 22, 68, 40, 66],⟨areaIndex (2,4,8),false,(238309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[9, 59, 23, 69, 72, 61],⟨areaIndex (3,4,8),true,(99767/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(99767/1000000)⟩, ⟨areaIndex (2,4,8),false,(238309/500000)⟩, ⟨areaIndex (1,5,8),true,(10607/50000)⟩,
   ⟨areaIndex (0,1,8),true,(27501/250000)⟩, ⟨areaIndex (0,7,8),true,(58907/500000)⟩, ⟨areaIndex (0,5,7),true,(4651/31250)⟩,
   ⟨areaIndex (0,4,7),true,(164133/1000000)⟩, ⟨areaIndex (4,5,7),true,(48201/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[10, 60, 24, 70, 69, 12],⟨areaIndex (3,8,9),true,(107139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[16, 60, 66, 72, 96, 95, 4],⟨areaIndex (0,1,7),true,(5357/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[17, 61, 67, 73, 13, 79, 4],⟨areaIndex (1,5,7),true,(5701/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[18, 62, 68, 74, 76, 29],⟨areaIndex (2,4,7),true,(124147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[19, 63, 69, 75, 76, 28],⟨areaIndex (2,5,7),true,(15991/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[44, 57, 69, 0, 31, 62, 58],⟨areaIndex (4,7,8),true,(98581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[22, 0, 65, 6, 100, 99, 4],⟨areaIndex (0,1,8),true,(28949/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[44, 60, 6, 7, 27, 91, 25],⟨areaIndex (0,5,8),true,(151939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[45, 61, 7, 8, 80, 76, 22],⟨areaIndex (2,5,8),true,(53277/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[46, 62, 8, 9, 22, 16, 61],⟨areaIndex (5,7,8),true,(29719/250000)⟩⟩,
   .support 27 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [21, 55] ⟨areaIndex (1,2,4),true,(250247/1000000)⟩, .regular ⟨.polynomial 28,[76, 5],⟨areaIndex (2,3,4),true,(698431/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(698431/1000000)⟩, ⟨areaIndex (1,2,4),true,(250247/1000000)⟩, ⟨areaIndex (5,7,8),true,(29719/250000)⟩,
   ⟨areaIndex (2,5,8),true,(53277/250000)⟩, ⟨areaIndex (0,5,8),true,(151939/1000000)⟩, ⟨areaIndex (0,1,8),true,(28949/250000)⟩,
   ⟨areaIndex (4,7,8),true,(98581/1000000)⟩, ⟨areaIndex (2,5,7),true,(15991/125000)⟩, ⟨areaIndex (2,4,7),true,(124147/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(5701/20000)⟩, ⟨areaIndex (0,1,7),true,(5357/50000)⟩, ⟨areaIndex (3,8,9),true,(107139/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[77, 2],⟨areaIndex (2,3,5),true,(359363/500000)⟩⟩, .regular ⟨.polynomial 30,[98, 5, 73],⟨areaIndex (0,3,5),true,(337939/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[20, 95, 68],⟨areaIndex (0,4,9),true,(350133/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 96, 67],⟨areaIndex (0,5,9),true,(20927/62500)⟩⟩,
   .regular ⟨.polynomial 32,[20, 97, 67],⟨areaIndex (0,8,9),true,(151907/500000)⟩⟩, .regular ⟨.polynomial 33,[25, 93, 88],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 92, 70],⟨areaIndex (1,5,9),true,(9421/20000)⟩⟩, .regular ⟨.polynomial 35,[29, 10, 79],⟨areaIndex (2,3,8),false,(150223/250000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 84, 74],⟨areaIndex (2,4,9),true,(310147/1000000)⟩⟩, .regular ⟨.polynomial 37,[81, 80, 11],⟨areaIndex (3,5,7),true,(76219/250000)⟩⟩,
   .regular ⟨.polynomial 3,[10, 87, 93, 48, 2],⟨areaIndex (2,4,7),true,(3253/25000)⟩⟩, .regular ⟨.polynomial 4,[10, 88, 94, 14, 3],⟨areaIndex (2,5,7),true,(144219/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(144219/1000000)⟩, ⟨areaIndex (2,4,7),true,(3253/25000)⟩, ⟨areaIndex (3,5,7),true,(76219/250000)⟩,
   ⟨areaIndex (2,4,9),true,(310147/1000000)⟩, ⟨areaIndex (2,3,8),false,(150223/250000)⟩, ⟨areaIndex (1,5,9),true,(9421/20000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(151907/500000)⟩, ⟨areaIndex (0,5,9),true,(20927/62500)⟩,
   ⟨areaIndex (0,4,9),true,(350133/1000000)⟩, ⟨areaIndex (0,3,5),true,(337939/1000000)⟩, ⟨areaIndex (2,3,5),true,(359363/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[12, 84, 94, 86, 34],⟨areaIndex (3,4,8),true,(100221/1000000)⟩⟩, .regular ⟨.polynomial 38,[114, 82, 109, 51, 34],⟨areaIndex (0,4,8),true,(28879/250000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 88, 101, 14, 74],⟨areaIndex (2,4,5),true,(13571/125000)⟩⟩, .regular ⟨.polynomial 40,[119, 14, 13, 38, 74],⟨areaIndex (0,2,5),true,(81363/500000)⟩⟩,
   .regular ⟨.polynomial 6,[98, 81, 91, 3, 29],⟨areaIndex (3,8,9),true,(56553/500000)⟩⟩, .regular ⟨.polynomial 8,[81, 123, 110, 106, 13, 105, 75],⟨areaIndex (0,5,7),true,(150941/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[83, 17, 93, 92, 9, 90, 66],⟨areaIndex (2,4,8),true,(74327/500000)⟩⟩, .regular ⟨.polynomial 41,[13, 88, 108, 0, 42, 6, 41],⟨areaIndex (1,4,8),true,(82999/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 113, 84],⟨areaIndex (0,5,9),true,(336941/1000000)⟩⟩, .regular ⟨.polynomial 19,[75, 104, 10],⟨areaIndex (3,4,7),false,(640023/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 98, 86],⟨areaIndex (2,5,9),true,(330219/1000000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (2,5,9),true,(330219/1000000)⟩, ⟨areaIndex (3,4,7),false,(640023/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(336941/1000000)⟩, ⟨areaIndex (1,4,8),true,(82999/500000)⟩, ⟨areaIndex (2,4,8),true,(74327/500000)⟩,
   ⟨areaIndex (0,5,7),true,(150941/1000000)⟩, ⟨areaIndex (3,8,9),true,(56553/500000)⟩, ⟨areaIndex (0,2,5),true,(81363/500000)⟩,
   ⟨areaIndex (2,4,5),true,(13571/125000)⟩, ⟨areaIndex (0,4,8),true,(28879/250000)⟩, ⟨areaIndex (3,4,8),true,(100221/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[24],⟨areaIndex (2,4,5),false,(301569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[87, 95, 118, 123, 132, 19, 116],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[87, 109, 114, 0, 113, 11, 100],⟨areaIndex (4,5,7),true,(96787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[85, 97, 113, 115, 32, 124, 22],⟨areaIndex (0,7,8),true,(123863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[83, 92, 114, 37, 8, 97, 93],⟨areaIndex (4,7,8),true,(25023/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[83, 16, 10, 111, 5, 118, 116],⟨areaIndex (1,5,8),true,(109887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[52, 102, 33, 112, 84, 15],⟨areaIndex (2,4,8),false,(95147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[23, 102, 108, 114, 138, 137, 36],⟨areaIndex (0,1,7),true,(108639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[24, 103, 109, 115, 8, 121, 2],⟨areaIndex (1,5,7),true,(296827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[25, 104, 110, 116, 33, 14],⟨areaIndex (2,4,7),true,(131103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[84, 97, 110, 111, 135, 20, 31],⟨areaIndex (0,4,7),true,(173853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[85, 98, 111, 112, 19, 39, 14],⟨areaIndex (0,5,7),true,(183943/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(183943/1000000)⟩, ⟨areaIndex (0,4,7),true,(173853/1000000)⟩, ⟨areaIndex (2,4,7),true,(131103/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(296827/1000000)⟩, ⟨areaIndex (0,1,7),true,(108639/1000000)⟩, ⟨areaIndex (2,4,8),false,(95147/200000)⟩,
   ⟨areaIndex (1,5,8),true,(109887/500000)⟩, ⟨areaIndex (4,7,8),true,(25023/250000)⟩, ⟨areaIndex (0,7,8),true,(123863/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(96787/1000000)⟩, ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,4,5),false,(301569/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[14, 7, 107, 23, 142, 141, 4],⟨areaIndex (0,1,8),true,(14551/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[86, 102, 20, 24, 35, 133, 16],⟨areaIndex (0,5,8),true,(3221/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[87, 103, 21, 25, 127, 125, 31],⟨areaIndex (1,5,8),true,(229577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[88, 104, 22, 26, 38, 24, 16],⟨areaIndex (2,5,8),true,(222341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[89, 105, 23, 27, 30, 13, 104],⟨areaIndex (5,7,8),true,(122009/1000000)⟩⟩, .support 27 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [17, 98] ⟨areaIndex (1,2,4),true,(269957/1000000)⟩,
   .regular ⟨.polynomial 28,[119, 13],⟨areaIndex (2,3,4),true,(349971/500000)⟩⟩, .regular ⟨.polynomial 29,[120, 2],⟨areaIndex (2,3,5),true,(721859/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[141, 6, 116],⟨areaIndex (0,3,5),true,(6941/20000)⟩⟩, .regular ⟨.polynomial 0,[10, 138, 111],⟨areaIndex (0,4,9),true,(359853/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 139, 110],⟨areaIndex (0,5,9),true,(369943/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 140, 110],⟨areaIndex (0,8,9),true,(309863/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(309863/1000000)⟩, ⟨areaIndex (0,5,9),true,(369943/1000000)⟩, ⟨areaIndex (0,4,9),true,(359853/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6941/20000)⟩, ⟨areaIndex (2,3,5),true,(721859/1000000)⟩, ⟨areaIndex (2,3,4),true,(349971/500000)⟩,
   ⟨areaIndex (1,2,4),true,(269957/1000000)⟩, ⟨areaIndex (5,7,8),true,(122009/1000000)⟩, ⟨areaIndex (2,5,8),true,(222341/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(229577/1000000)⟩, ⟨areaIndex (0,5,8),true,(3221/20000)⟩, ⟨areaIndex (0,1,8),true,(14551/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[22, 136, 131],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 34,[16, 135, 113],⟨areaIndex (1,5,9),true,(482827/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[72, 10, 122],⟨areaIndex (2,3,8),false,(591659/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 127, 117],⟨areaIndex (2,4,9),true,(317103/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[124, 123, 11],⟨areaIndex (3,5,7),true,(308009/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 130, 136, 34, 2],⟨areaIndex (2,4,7),true,(66693/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 131, 137, 14, 3],⟨areaIndex (2,5,7),true,(74207/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 127, 137, 129, 77],⟨areaIndex (3,4,8),true,(12547/125000)⟩⟩,
   .regular ⟨.polynomial 38,[157, 125, 152, 37, 31],⟨areaIndex (0,4,8),true,(29793/250000)⟩⟩, .regular ⟨.polynomial 39,[15, 131, 144, 14, 117],⟨areaIndex (2,4,5),true,(110797/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[162, 14, 13, 34, 117],⟨areaIndex (0,2,5),true,(173289/1000000)⟩⟩, .regular ⟨.polynomial 6,[141, 124, 134, 3, 28],⟨areaIndex (3,8,9),true,(113407/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(113407/1000000)⟩, ⟨areaIndex (0,2,5),true,(173289/1000000)⟩, ⟨areaIndex (2,4,5),true,(110797/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(29793/250000)⟩, ⟨areaIndex (3,4,8),true,(12547/125000)⟩, ⟨areaIndex (2,5,7),true,(74207/500000)⟩,
   ⟨areaIndex (2,4,7),true,(66693/500000)⟩, ⟨areaIndex (3,5,7),true,(308009/1000000)⟩, ⟨areaIndex (2,4,9),true,(317103/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(591659/1000000)⟩, ⟨areaIndex (1,5,9),true,(482827/1000000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[125, 16, 135, 134, 8, 132, 108],⟨areaIndex (2,4,8),true,(749/5000)⟩⟩, .regular ⟨.polynomial 41,[12, 130, 150, 0, 37, 5, 83],⟨areaIndex (1,4,8),true,(42387/250000)⟩⟩,
   .regular ⟨.polynomial 19,[116, 145, 8],⟨areaIndex (3,4,7),false,(636757/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 139, 127],⟨areaIndex (2,5,9),true,(167207/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 4, 129],⟨areaIndex (3,4,9),true,(306783/1000000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 26,[23],⟨areaIndex (2,4,5),false,(150029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[129, 137, 160, 165, 174, 18, 158],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[129, 151, 156, 0, 155, 10, 142],⟨areaIndex (4,5,7),true,(48543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[127, 139, 155, 157, 32, 166, 21],⟨areaIndex (0,7,8),true,(124743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[125, 134, 156, 37, 8, 139, 135],⟨areaIndex (4,7,8),true,(100437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[93, 143, 31, 153, 125, 13],⟨areaIndex (2,4,8),false,(475049/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(475049/1000000)⟩, ⟨areaIndex (4,7,8),true,(100437/1000000)⟩, ⟨areaIndex (0,7,8),true,(124743/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(48543/500000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,4,5),false,(150029/500000)⟩,
   ⟨areaIndex (1,2,5),true,(75893/250000)⟩, ⟨areaIndex (3,4,9),true,(306783/1000000)⟩, ⟨areaIndex (2,5,9),true,(167207/500000)⟩,
   ⟨areaIndex (3,4,7),false,(636757/1000000)⟩, ⟨areaIndex (1,4,8),true,(42387/250000)⟩, ⟨areaIndex (2,4,8),true,(749/5000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[21, 143, 149, 155, 179, 178, 35],⟨areaIndex (0,1,7),true,(108979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[22, 144, 150, 156, 7, 162, 34],⟨areaIndex (1,5,7),true,(305159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[23, 145, 151, 157, 31, 13],⟨areaIndex (2,4,7),true,(66783/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[125, 138, 151, 152, 176, 18, 29],⟨areaIndex (0,4,7),true,(88951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[126, 139, 152, 153, 17, 38, 29],⟨areaIndex (0,5,7),true,(49299/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[14, 6, 148, 21, 183, 182, 4],⟨areaIndex (0,1,8),true,(116553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[127, 143, 18, 22, 33, 174, 31],⟨areaIndex (0,5,8),true,(167099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[128, 144, 19, 23, 168, 166, 29],⟨areaIndex (1,5,8),true,(115681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[129, 145, 20, 24, 36, 22, 16],⟨areaIndex (2,5,8),true,(9001/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[130, 146, 21, 25, 28, 12, 145],⟨areaIndex (5,7,8),true,(1531/12500)⟩⟩,
   .support 27 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [16, 139] ⟨areaIndex (1,2,4),true,(272287/1000000)⟩, .regular ⟨.polynomial 28,[160, 12],⟨areaIndex (2,3,4),true,(700287/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(700287/1000000)⟩, ⟨areaIndex (1,2,4),true,(272287/1000000)⟩, ⟨areaIndex (5,7,8),true,(1531/12500)⟩,
   ⟨areaIndex (2,5,8),true,(9001/40000)⟩, ⟨areaIndex (1,5,8),true,(115681/500000)⟩, ⟨areaIndex (0,5,8),true,(167099/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(116553/1000000)⟩, ⟨areaIndex (0,5,7),true,(49299/250000)⟩, ⟨areaIndex (0,4,7),true,(88951/500000)⟩,
   ⟨areaIndex (2,4,7),true,(66783/500000)⟩, ⟨areaIndex (1,5,7),true,(305159/1000000)⟩, ⟨areaIndex (0,1,7),true,(108979/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[161, 2],⟨areaIndex (2,3,5),true,(72233/100000)⟩⟩, .regular ⟨.polynomial 30,[182, 6, 157],⟨areaIndex (0,3,5),true,(353099/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 179, 152],⟨areaIndex (0,4,9),true,(181951/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 180, 151],⟨areaIndex (0,5,9),true,(95799/250000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 181, 151],⟨areaIndex (0,8,9),true,(310743/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 177, 172],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 176, 154],⟨areaIndex (1,5,9),true,(491159/1000000)⟩⟩, .regular ⟨.polynomial 35,[113, 10, 163],⟨areaIndex (2,3,8),false,(23559/40000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 168, 158],⟨areaIndex (2,4,9),true,(159783/500000)⟩⟩, .regular ⟨.polynomial 37,[165, 164, 11],⟨areaIndex (3,5,7),true,(964/3125)⟩⟩,
   .regular ⟨.polynomial 3,[10, 171, 177, 33, 2],⟨areaIndex (2,4,7),true,(134229/1000000)⟩⟩, .regular ⟨.polynomial 4,[10, 172, 178, 14, 3],⟨areaIndex (2,5,7),true,(37397/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(37397/250000)⟩, ⟨areaIndex (2,4,7),true,(134229/1000000)⟩, ⟨areaIndex (3,5,7),true,(964/3125)⟩,
   ⟨areaIndex (2,4,9),true,(159783/500000)⟩, ⟨areaIndex (2,3,8),false,(23559/40000)⟩, ⟨areaIndex (1,5,9),true,(491159/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,8,9),true,(310743/1000000)⟩, ⟨areaIndex (0,5,9),true,(95799/250000)⟩,
   ⟨areaIndex (0,4,9),true,(181951/500000)⟩, ⟨areaIndex (0,3,5),true,(353099/1000000)⟩, ⟨areaIndex (2,3,5),true,(72233/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[12, 168, 178, 170, 118],⟨areaIndex (3,4,8),true,(25103/250000)⟩⟩, .regular ⟨.polynomial 38,[198, 166, 193, 36, 30],⟨areaIndex (0,4,8),true,(120127/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 172, 185, 14, 158],⟨areaIndex (2,4,5),true,(2777/25000)⟩⟩, .regular ⟨.polynomial 40,[203, 14, 13, 33, 158],⟨areaIndex (0,2,5),true,(88049/500000)⟩⟩,
   .regular ⟨.polynomial 6,[182, 165, 175, 3, 28],⟨areaIndex (3,8,9),true,(14199/125000)⟩⟩, .regular ⟨.polynomial 9,[166, 16, 176, 175, 8, 173, 149],⟨areaIndex (2,4,8),true,(75067/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 171, 191, 0, 36, 5, 124],⟨areaIndex (1,4,8),true,(170113/1000000)⟩⟩, .regular ⟨.polynomial 43,[209, 169, 191, 16, 30, 38, 159],⟨areaIndex (0,3,7),true,(18607/200000)⟩⟩,
   .regular ⟨.polynomial 19,[158, 187, 9],⟨areaIndex (3,4,7),false,(317957/500000)⟩⟩, .regular ⟨.polynomial 21,[9, 181, 169],⟨areaIndex (2,5,9),true,(83897/250000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 5, 171],⟨areaIndex (3,4,9),true,(76751/250000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(303879/1000000)⟩, ⟨areaIndex (3,4,9),true,(76751/250000)⟩, ⟨areaIndex (2,5,9),true,(83897/250000)⟩,
   ⟨areaIndex (3,4,7),false,(317957/500000)⟩, ⟨areaIndex (0,3,7),true,(18607/200000)⟩, ⟨areaIndex (1,4,8),true,(170113/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(75067/500000)⟩, ⟨areaIndex (3,8,9),true,(14199/125000)⟩, ⟨areaIndex (0,2,5),true,(88049/500000)⟩,
   ⟨areaIndex (2,4,5),true,(2777/25000)⟩, ⟨areaIndex (0,4,8),true,(120127/1000000)⟩, ⟨areaIndex (3,4,8),true,(25103/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[24],⟨areaIndex (2,4,5),false,(299713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[171, 179, 202, 5, 216, 19, 200],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[171, 193, 198, 0, 197, 11, 184],⟨areaIndex (4,5,7),true,(24281/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[169, 181, 197, 199, 33, 208, 22],⟨areaIndex (0,7,8),true,(62439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[167, 176, 198, 38, 9, 181, 177],⟨areaIndex (4,7,8),true,(25123/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[135, 185, 32, 195, 167, 14],⟨areaIndex (2,4,8),false,(237481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[22, 185, 191, 197, 221, 220, 36],⟨areaIndex (0,1,7),true,(4363/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[23, 186, 192, 198, 7, 204, 35],⟨areaIndex (1,5,7),true,(306773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[24, 187, 193, 199, 32, 14],⟨areaIndex (2,4,7),true,(67141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[167, 180, 193, 194, 218, 19, 30],⟨areaIndex (0,4,7),true,(179207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[168, 181, 194, 195, 18, 39, 30],⟨areaIndex (0,5,7),true,(203893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[14, 6, 190, 22, 225, 224, 4],⟨areaIndex (0,1,8),true,(29147/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(29147/250000)⟩, ⟨areaIndex (0,5,7),true,(203893/1000000)⟩, ⟨areaIndex (0,4,7),true,(179207/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(67141/500000)⟩, ⟨areaIndex (1,5,7),true,(306773/1000000)⟩, ⟨areaIndex (0,1,7),true,(4363/40000)⟩,
   ⟨areaIndex (2,4,8),false,(237481/500000)⟩, ⟨areaIndex (4,7,8),true,(25123/250000)⟩, ⟨areaIndex (0,7,8),true,(62439/500000)⟩,
   ⟨areaIndex (4,5,7),true,(24281/250000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,4,5),false,(299713/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[169, 185, 19, 23, 34, 216, 32],⟨areaIndex (0,5,8),true,(84921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[170, 186, 20, 24, 210, 208, 30],⟨areaIndex (1,5,8),true,(232587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[171, 187, 21, 25, 37, 23, 16],⟨areaIndex (2,5,8),true,(112737/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[172, 188, 22, 26, 29, 12, 187],⟨areaIndex (5,7,8),true,(2451/20000)⟩⟩,
   .support 27 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [16, 181] ⟨areaIndex (1,2,4),true,(136281/500000)⟩, .regular ⟨.polynomial 28,[202, 12],⟨areaIndex (2,3,4),true,(350171/500000)⟩⟩,
   .regular ⟨.polynomial 29,[203, 2],⟨areaIndex (2,3,5),true,(903/1250)⟩⟩, .regular ⟨.polynomial 30,[224, 6, 199],⟨areaIndex (0,3,5),true,(177921/500000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 221, 194],⟨areaIndex (0,4,9),true,(365207/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 222, 193],⟨areaIndex (0,5,9),true,(389893/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 223, 193],⟨areaIndex (0,8,9),true,(155439/500000)⟩⟩, .regular ⟨.polynomial 33,[21, 219, 214],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(155439/500000)⟩, ⟨areaIndex (0,5,9),true,(389893/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(365207/1000000)⟩, ⟨areaIndex (0,3,5),true,(177921/500000)⟩, ⟨areaIndex (2,3,5),true,(903/1250)⟩,
   ⟨areaIndex (2,3,4),true,(350171/500000)⟩, ⟨areaIndex (1,2,4),true,(136281/500000)⟩, ⟨areaIndex (5,7,8),true,(2451/20000)⟩,
   ⟨areaIndex (2,5,8),true,(112737/500000)⟩, ⟨areaIndex (1,5,8),true,(232587/1000000)⟩, ⟨areaIndex (0,5,8),true,(84921/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[154, 9, 204],⟨areaIndex (2,3,8),false,(294263/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 209, 199],⟨areaIndex (2,4,9),true,(160141/500000)⟩⟩,
   .regular ⟨.polynomial 37,[206, 205, 10],⟨areaIndex (3,5,7),true,(6171/20000)⟩⟩, .regular ⟨.polynomial 3,[9, 212, 218, 33, 2],⟨areaIndex (2,4,7),true,(134393/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 213, 219, 13, 3],⟨areaIndex (2,5,7),true,(18723/125000)⟩⟩, .regular ⟨.polynomial 5,[11, 209, 219, 211, 159],⟨areaIndex (3,4,8),true,(100417/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[239, 207, 234, 36, 29],⟨areaIndex (0,4,8),true,(120369/1000000)⟩⟩, .regular ⟨.polynomial 39,[14, 213, 226, 13, 199],⟨areaIndex (2,4,5),true,(22223/200000)⟩⟩,
   .regular ⟨.polynomial 40,[244, 13, 12, 32, 199],⟨areaIndex (0,2,5),true,(5533/31250)⟩⟩, .regular ⟨.polynomial 6,[223, 206, 216, 3, 27],⟨areaIndex (3,8,9),true,(7101/62500)⟩⟩,
   .regular ⟨.polynomial 9,[207, 15, 217, 216, 8, 214, 190],⟨areaIndex (2,4,8),true,(150223/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 212, 232, 0, 35, 5, 165],⟨areaIndex (1,4,8),true,(34043/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(34043/200000)⟩, ⟨areaIndex (2,4,8),true,(150223/1000000)⟩, ⟨areaIndex (3,8,9),true,(7101/62500)⟩,
   ⟨areaIndex (0,2,5),true,(5533/31250)⟩, ⟨areaIndex (2,4,5),true,(22223/200000)⟩, ⟨areaIndex (0,4,8),true,(120369/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100417/1000000)⟩, ⟨areaIndex (2,5,7),true,(18723/125000)⟩, ⟨areaIndex (2,4,7),true,(134393/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(6171/20000)⟩, ⟨areaIndex (2,4,9),true,(160141/500000)⟩, ⟨areaIndex (2,3,8),false,(294263/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[250, 210, 232, 15, 29, 37, 200],⟨areaIndex (0,3,7),true,(93231/1000000)⟩⟩, .regular ⟨.polynomial 19,[199, 228, 9],⟨areaIndex (3,4,7),false,(2543/4000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 222, 210],⟨areaIndex (2,5,9),true,(41973/125000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 212],⟨areaIndex (3,4,9),true,(307033/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[211, 219, 242, 4, 256, 17, 240],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[211, 233, 238, 0, 237, 10, 224],⟨areaIndex (4,5,7),true,(12141/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[209, 221, 237, 239, 31, 248, 20],⟨areaIndex (0,7,8),true,(1249/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[207, 216, 238, 36, 8, 221, 217],⟨areaIndex (4,7,8),true,(50251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[175, 225, 30, 235, 207, 13],⟨areaIndex (2,4,8),false,(474951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[21, 225, 231, 237, 261, 260, 34],⟨areaIndex (0,1,7),true,(27273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[22, 226, 232, 238, 6, 244, 33],⟨areaIndex (1,5,7),true,(153837/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(153837/500000)⟩, ⟨areaIndex (0,1,7),true,(27273/250000)⟩, ⟨areaIndex (2,4,8),false,(474951/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(50251/500000)⟩, ⟨areaIndex (0,7,8),true,(1249/10000)⟩, ⟨areaIndex (4,5,7),true,(12141/125000)⟩,
   ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩, ⟨areaIndex (3,4,9),true,(307033/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(41973/125000)⟩, ⟨areaIndex (3,4,7),false,(2543/4000)⟩, ⟨areaIndex (0,3,7),true,(93231/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[23, 227, 233, 239, 30, 13],⟨areaIndex (2,4,7),true,(134407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[207, 220, 233, 234, 258, 18, 28],⟨areaIndex (0,4,7),true,(179583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[208, 221, 234, 235, 17, 37, 28],⟨areaIndex (0,5,7),true,(206991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[13, 6, 230, 21, 265, 264, 4],⟨areaIndex (0,1,8),true,(23319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[209, 225, 18, 22, 32, 256, 30],⟨areaIndex (0,5,8),true,(8559/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[210, 226, 19, 23, 34, 21, 14],⟨areaIndex (2,5,8),true,(112769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[211, 227, 20, 24, 27, 11, 226],⟨areaIndex (5,7,8),true,(383/3125)⟩⟩, .support 27 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [14, 220] ⟨areaIndex (1,2,4),true,(136297/500000)⟩,
   .regular ⟨.polynomial 28,[241, 11],⟨areaIndex (2,3,4),true,(10943/15625)⟩⟩, .regular ⟨.polynomial 29,[242, 2],⟨areaIndex (2,3,5),true,(72241/100000)⟩⟩,
   .regular ⟨.polynomial 30,[263, 5, 238],⟨areaIndex (0,3,5),true,(17859/50000)⟩⟩, .regular ⟨.polynomial 0,[9, 260, 233],⟨areaIndex (0,4,9),true,(365583/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(365583/1000000)⟩, ⟨areaIndex (0,3,5),true,(17859/50000)⟩, ⟨areaIndex (2,3,5),true,(72241/100000)⟩,
   ⟨areaIndex (2,3,4),true,(10943/15625)⟩, ⟨areaIndex (1,2,4),true,(136297/500000)⟩, ⟨areaIndex (5,7,8),true,(383/3125)⟩,
   ⟨areaIndex (2,5,8),true,(112769/500000)⟩, ⟨areaIndex (0,5,8),true,(8559/50000)⟩, ⟨areaIndex (0,1,8),true,(23319/200000)⟩,
   ⟨areaIndex (0,5,7),true,(206991/1000000)⟩, ⟨areaIndex (0,4,7),true,(179583/1000000)⟩, ⟨areaIndex (2,4,7),true,(134407/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[9, 261, 232],⟨areaIndex (0,5,9),true,(392991/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 262, 232],⟨areaIndex (0,8,9),true,(3109/10000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 258, 253],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 35,[193, 9, 243],⟨areaIndex (2,3,8),false,(294231/500000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 248, 238],⟨areaIndex (2,4,9),true,(320407/1000000)⟩⟩, .regular ⟨.polynomial 37,[245, 244, 10],⟨areaIndex (3,5,7),true,(3857/12500)⟩⟩,
   .regular ⟨.polynomial 3,[9, 251, 257, 31, 2],⟨areaIndex (2,4,7),true,(16803/125000)⟩⟩, .regular ⟨.polynomial 4,[9, 252, 258, 13, 3],⟨areaIndex (2,5,7),true,(37453/250000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 248, 258, 250, 198],⟨areaIndex (3,4,8),true,(50209/500000)⟩⟩, .regular ⟨.polynomial 39,[13, 251, 264, 12, 237],⟨areaIndex (2,4,5),true,(111119/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[282, 12, 11, 29, 237],⟨areaIndex (0,2,5),true,(177481/1000000)⟩⟩, .regular ⟨.polynomial 6,[261, 244, 254, 2, 25],⟨areaIndex (3,8,9),true,(113619/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(113619/1000000)⟩, ⟨areaIndex (0,2,5),true,(177481/1000000)⟩, ⟨areaIndex (2,4,5),true,(111119/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(50209/500000)⟩, ⟨areaIndex (2,5,7),true,(37453/250000)⟩, ⟨areaIndex (2,4,7),true,(16803/125000)⟩,
   ⟨areaIndex (3,5,7),true,(3857/12500)⟩, ⟨areaIndex (2,4,9),true,(320407/1000000)⟩, ⟨areaIndex (2,3,8),false,(294231/500000)⟩,
   ⟨areaIndex (1,2,3),true,(303919/1000000)⟩, ⟨areaIndex (0,8,9),true,(3109/10000)⟩, ⟨areaIndex (0,5,9),true,(392991/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 9,[245, 14, 255, 254, 7, 252, 228],⟨areaIndex (2,4,8),true,(75119/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 250, 270, 0, 32, 4, 203],⟨areaIndex (1,4,8),true,(17023/100000)⟩⟩,
   .regular ⟨.polynomial 43,[288, 248, 270, 14, 27, 34, 238],⟨areaIndex (0,3,7),true,(93279/1000000)⟩⟩, .regular ⟨.polynomial 19,[237, 266, 8],⟨areaIndex (3,4,7),false,(635719/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 260, 248],⟨areaIndex (2,5,9),true,(83953/250000)⟩⟩, .regular ⟨.polynomial 24,[14],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[248, 256, 279, 3, 293, 15, 277],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[248, 270, 275, 0, 274, 9, 261],⟨areaIndex (4,5,7),true,(97129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[246, 258, 274, 276, 28, 285, 18],⟨areaIndex (0,7,8),true,(15613/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[244, 253, 275, 33, 7, 258, 254],⟨areaIndex (4,7,8),true,(100503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[18, 261, 267, 273, 297, 296, 30],⟨areaIndex (0,1,7),true,(21819/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[19, 262, 268, 274, 26, 10],⟨areaIndex (2,4,7),true,(67213/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(67213/500000)⟩, ⟨areaIndex (0,1,7),true,(21819/200000)⟩, ⟨areaIndex (4,7,8),true,(100503/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(15613/125000)⟩, ⟨areaIndex (4,5,7),true,(97129/1000000)⟩, ⟨areaIndex (1,2,7),true,(737/6250)⟩,
   ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (2,5,9),true,(83953/250000)⟩, ⟨areaIndex (3,4,7),false,(635719/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93279/1000000)⟩, ⟨areaIndex (1,4,8),true,(17023/100000)⟩, ⟨areaIndex (2,4,8),true,(75119/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[242, 255, 268, 269, 13, 31, 23],⟨areaIndex (0,5,7),true,(208467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[9, 3, 264, 16, 299, 298, 2],⟨areaIndex (0,1,8),true,(29149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[243, 259, 14, 17, 27, 290, 25],⟨areaIndex (0,5,8),true,(5369/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[244, 260, 15, 18, 29, 17, 10],⟨areaIndex (2,5,8),true,(225547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[245, 261, 16, 19, 22, 8, 260],⟨areaIndex (5,7,8),true,(61281/500000)⟩⟩, .support 27 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [11, 254] ⟨areaIndex (1,2,4),true,(136299/500000)⟩,
   .regular ⟨.polynomial 28,[275, 8],⟨areaIndex (2,3,4),true,(700353/1000000)⟩⟩, .regular ⟨.polynomial 29,[276, 2],⟨areaIndex (2,3,5),true,(180603/250000)⟩⟩,
   .regular ⟨.polynomial 30,[297, 5, 272],⟨areaIndex (0,3,5),true,(22363/62500)⟩⟩, .regular ⟨.polynomial 31,[8, 294, 265],⟨areaIndex (0,5,9),true,(394467/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 295, 265],⟨areaIndex (0,8,9),true,(38863/125000)⟩⟩, .regular ⟨.polynomial 33,[16, 291, 286],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(3799/12500)⟩, ⟨areaIndex (0,8,9),true,(38863/125000)⟩, ⟨areaIndex (0,5,9),true,(394467/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(22363/62500)⟩, ⟨areaIndex (2,3,5),true,(180603/250000)⟩, ⟨areaIndex (2,3,4),true,(700353/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(136299/500000)⟩, ⟨areaIndex (5,7,8),true,(61281/500000)⟩, ⟨areaIndex (2,5,8),true,(225547/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5369/31250)⟩, ⟨areaIndex (0,1,8),true,(29149/250000)⟩, ⟨areaIndex (0,5,7),true,(208467/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 35,[226, 8, 276],⟨areaIndex (2,3,8),false,(588453/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 281, 271],⟨areaIndex (2,4,9),true,(160213/500000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 277, 16],⟨areaIndex (3,4,7),true,(293921/1000000)⟩⟩, .regular ⟨.polynomial 40,[311, 7, 6, 21, 266],⟨areaIndex (0,2,5),true,(7107/40000)⟩⟩,
   .regular ⟨.polynomial 9,[273, 8, 283, 282, 2, 280, 256],⟨areaIndex (2,4,8),true,(150241/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 278, 298, 0, 23, 32, 231],⟨areaIndex (1,4,8),true,(170233/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (3,4,5),false,(69397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[270, 282, 298, 300, 18, 309, 9],⟨areaIndex (0,7,8),true,(24981/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[8, 284, 290, 296, 15, 303, 3],⟨areaIndex (1,4,7),true,(272397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[264, 277, 290, 291, 6, 19, 12],⟨areaIndex (0,5,7),true,(209163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[264, 280, 35, 38, 14, 311, 13],⟨areaIndex (0,5,8),true,(86053/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(86053/500000)⟩, ⟨areaIndex (0,5,7),true,(209163/1000000)⟩, ⟨areaIndex (1,4,7),true,(272397/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(24981/200000)⟩, ⟨areaIndex (3,4,5),false,(69397/250000)⟩, ⟨areaIndex (1,2,5),true,(3799/12500)⟩,
   ⟨areaIndex (1,4,8),true,(170233/1000000)⟩, ⟨areaIndex (2,4,8),true,(150241/1000000)⟩, ⟨areaIndex (0,2,5),true,(7107/40000)⟩,
   ⟨areaIndex (3,4,7),true,(293921/1000000)⟩, ⟨areaIndex (2,4,9),true,(160213/500000)⟩, ⟨areaIndex (2,3,8),false,(588453/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[313, 0, 288],⟨areaIndex (0,3,5),true,(179053/500000)⟩⟩, .regular ⟨.polynomial 31,[2, 310, 281],⟨areaIndex (0,5,9),true,(395163/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 311, 281],⟨areaIndex (0,8,9),true,(62181/200000)⟩⟩, .regular ⟨.polynomial 40,[323, 19, 2, 8, 278],⟨areaIndex (0,2,5),true,(177767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[270, 283, 296, 297, 0, 4, 2],⟨areaIndex (0,5,7),true,(52373/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[270, 286, 41, 44, 4, 317, 3],⟨areaIndex (0,5,8),true,(172247/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[319, 0, 294],⟨areaIndex (0,3,5),true,(358247/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 316, 287],⟨areaIndex (0,5,9),true,(98873/250000)⟩⟩,
   .regular ⟨.polynomial 40,[328, 24, 1, 13, 283],⟨areaIndex (0,2,5),true,(17781/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[275, 288, 301, 302, 0, 3, 1],⟨areaIndex (0,5,7),true,(13103/62500)⟩⟩,
   .regular ⟨.polynomial 31,[0, 319, 290],⟨areaIndex (0,5,9),true,(6182/15625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(6182/15625)⟩, ⟨areaIndex (0,5,7),true,(13103/62500)⟩, ⟨areaIndex (0,2,5),true,(17781/100000)⟩,
   ⟨areaIndex (0,5,9),true,(98873/250000)⟩, ⟨areaIndex (0,3,5),true,(358247/1000000)⟩, ⟨areaIndex (0,5,8),true,(172247/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(52373/250000)⟩, ⟨areaIndex (0,2,5),true,(177767/1000000)⟩, ⟨areaIndex (0,8,9),true,(62181/200000)⟩,
   ⟨areaIndex (0,5,9),true,(395163/1000000)⟩, ⟨areaIndex (0,3,5),true,(179053/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(6182/15625)⟩, ⟨areaIndex (0,8,9),true,(62181/200000)⟩, ⟨areaIndex (1,4,7),true,(272397/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(700353/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(150241/1000000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(69397/250000)⟩,
   ⟨areaIndex (3,4,7),true,(293921/1000000)⟩, ⟨areaIndex (3,4,8),true,(50209/500000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpmpmpStage1
