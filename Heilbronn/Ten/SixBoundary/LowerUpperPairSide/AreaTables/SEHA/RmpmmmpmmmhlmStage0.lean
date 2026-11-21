module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(89649/250000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(881577/1000000)), ((38039/50000),(907/1000)), ((25139/62500),(671769/1000000)), ((38039/50000),(1)), ((21133/200000),(254381/500000)), ((78091/500000),(774649/1000000)), ((649983/1000000),(86617/100000)), ((83277/200000),(667279/1000000)), ((64649/200000),(76051/125000)), ((420027/1000000),(192117/250000)), ((389051/500000),(1)), ((119863/1000000),(233637/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,2,6) true,
   Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true, Bracket.fact (1,4,6) true,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) true,
   Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(125864347437/250000000000)⟩, ⟨areaIndex (3,5,9),false,(403886757/500000000)⟩, ⟨areaIndex (3,4,9),false,(15349003791/31250000000)⟩,
   ⟨areaIndex (2,3,7),false,(289076939017/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(941766841/1000000000)⟩, ⟨areaIndex (2,3,4),false,(576949673/1000000000)⟩,
   ⟨areaIndex (1,5,7),false,(166200610781/200000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(33435583369/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,7),false,(76234826529/100000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(38896550037/62500000000)⟩, ⟨areaIndex (0,2,8),false,(644720858189/1000000000000)⟩,
   ⟨areaIndex (0,2,7),false,(293205544871/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(53526798981/62500000000)⟩,
   ⟨areaIndex (0,2,3),false,(210514088277/250000000000)⟩, ⟨areaIndex (0,1,8),false,(22886321451/62500000000)⟩, ⟨areaIndex (0,1,7),false,(422073306767/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(317825391933/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(5906380417/12500000000)⟩, ⟨areaIndex (0,1,3),false,(139157405009/250000000000)⟩,
   ⟨areaIndex (0,1,2),false,(34778522709/125000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(25139/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(38039/50000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(360523542607/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(16564416631/50000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(38039/50000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(5041194553/25000000000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(3250099177/25000000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(1263812947/7812500000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(50273/125000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (125864347437/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (403886757/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (15349003791/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (289076939017/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941766841/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (576949673/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (166200610781/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (33435583369/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (76234826529/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (38896550037/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (644720858189/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (293205544871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (53526798981/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (210514088277/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (22886321451/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (422073306767/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (317825391933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (5906380417/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (139157405009/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (34778522709/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (360523542607/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16564416631/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (5041194553/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (3250099177/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (1263812947/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (50273/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,7) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,5,7) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,5,9) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,2,3,6,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,2,4,6,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨0,2,5,6,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨1,0,4,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨6,0,1,4,7⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨6,0,2,4,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 3 2 4 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 3 2 5 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 3 5 7 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 8 1 3 5 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 8 2 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 4 0 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 4 0 5 6 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 1 6 0 2 3 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 1 7 0 3 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 8 0 2 3 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 0 1 3 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 8 0 2 3 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 9 1 2 3 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 6 7 0 1 3 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 6 8 0 1 2 3

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 0 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,1,3,6)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,1,4,6)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,1,6,7)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,2,5,6)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,2,6,7)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (0,3,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,4,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,5,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,2,3,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,4,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,3,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,4,6,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,6,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (5,7,8,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def terms59 : SignedPoly := [((1),[(0,1,7),(0,1,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(1,7,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms61 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms63 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms64 : SignedPoly := [((1),[(1,2,3),(2,3,8)]), ((-20164/15625),[(1,2,3)]), ((20164/15625),[(1,2,8)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 8)
        (c := 0) (d := 1) (e := 2) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 8) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms65 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,6,7)]), ((-1),[(3,6,7)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms66 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,6,8)]), ((-1),[(4,6,8)])]

def clause66 : Clause := [(terms66.index facts).getD []]

theorem clause66_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause66).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms66 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 6 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms66,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation67 : Relation := .fan (0,1,3) 6

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (0,1,7) 6

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (0,1,8) 6

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (0,3,4) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (0,4,7) 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (1,2,3) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,2,4) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,4,7) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (2,3,8) 7

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (3,4,6) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (3,5,6) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (4,6,7) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (5,7,9) 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨0,1,6,7,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨1,0,2,4,6⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨1,0,4,6,7⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨7,2,3,4,6⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 6 1 2 3 7

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 1 4 0 2 6 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 1 4 0 5 7 8

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .six 1 4 3 5 6 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 5 8 0 2 3 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 7 8 0 2 3 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (0,1,6,8)

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (0,2,3,6)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (0,3,4,8)

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (2,5,7,8)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (2,3,4) 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨1,0,6,7,8⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨3,2,4,6,7⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 5 7 0 1 4 8

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (0,1,2,4)

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .affine (3,5,6,8)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 2 4 0 1 3 8

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 7 8 2 3 4 5

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (0,2,5,7)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 1 8 0 2 4 5

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 7 8 1 3 4 5

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .six 2 5 1 3 6 8

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .affine (2,3,6,7)

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .fan (3,8,9) 7

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .six 7 9 1 2 3 5

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (1,3,4,8)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (1,3,7,9)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (3,4,7,9)

def clause111 : Clause := [(relation111.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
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
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   clause62_holds S hs,
   clause63_holds S hs,
   clause64_holds S hs,
   clause65_holds S hs,
   clause66_holds S hs,
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[25, 83, 59],⟨areaIndex (0,4,6),false,(286511/1000000)⟩⟩, .regular ⟨.polynomial 1,[22, 78, 75],⟨areaIndex (2,3,6),false,(656057/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 79, 70],⟨areaIndex (2,6,7),false,(100103/250000)⟩⟩, .regular ⟨.polynomial 3,[72, 69, 33],⟨areaIndex (0,5,7),true,(316003/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 62, 46],⟨areaIndex (1,3,8),false,(60339/125000)⟩⟩, .regular ⟨.polynomial 5,[6, 42, 34],⟨areaIndex (3,5,7),false,(217887/500000)⟩⟩,
   .regular ⟨.polynomial 6,[92, 78, 87, 86, 23],⟨areaIndex (0,1,3),true,(15687/50000)⟩⟩, .regular ⟨.polynomial 6,[93, 79, 88, 87, 33],⟨areaIndex (0,2,8),true,(5678/15625)⟩⟩,
   .regular ⟨.polynomial 7,[88, 76, 85, 81, 26],⟨areaIndex (0,3,6),true,(124811/1000000)⟩⟩, .regular ⟨.polynomial 8,[88, 77, 86, 79, 27],⟨areaIndex (0,4,6),true,(154309/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[88, 78, 87, 6, 28],⟨areaIndex (0,5,6),true,(47181/500000)⟩⟩, .regular ⟨.polynomial 10,[95, 72, 93, 73, 37],⟨areaIndex (1,5,7),true,(6201/15625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(6201/15625)⟩, ⟨areaIndex (0,5,6),true,(47181/500000)⟩, ⟨areaIndex (0,4,6),true,(154309/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(124811/1000000)⟩, ⟨areaIndex (0,2,8),true,(5678/15625)⟩, ⟨areaIndex (0,1,3),true,(15687/50000)⟩,
   ⟨areaIndex (3,5,7),false,(217887/500000)⟩, ⟨areaIndex (1,3,8),false,(60339/125000)⟩, ⟨areaIndex (0,5,7),true,(316003/1000000)⟩,
   ⟨areaIndex (2,6,7),false,(100103/250000)⟩, ⟨areaIndex (2,3,6),false,(656057/1000000)⟩, ⟨areaIndex (0,4,6),false,(286511/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[96, 70, 93, 72, 37],⟨areaIndex (1,5,8),true,(213917/1000000)⟩⟩, .regular ⟨.polynomial 12,[99, 65, 93, 76, 25],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 13,[93, 60, 0, 63, 32],⟨areaIndex (2,4,9),true,(31697/250000)⟩⟩, .regular ⟨.polynomial 14,[80, 67, 78, 70, 27],⟨areaIndex (2,5,9),true,(12897/100000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 70, 96, 77, 28],⟨areaIndex (0,3,7),true,(67521/500000)⟩⟩, .regular ⟨.polynomial 16,[97, 58, 92, 69, 21],⟨areaIndex (0,3,9),true,(551133/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[80, 72, 79, 73, 12],⟨areaIndex (1,2,3),true,(324721/1000000)⟩⟩, .regular ⟨.polynomial 17,[81, 73, 80, 74, 31],⟨areaIndex (3,5,7),true,(203897/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[1, 61, 82, 72, 24],⟨areaIndex (1,3,9),true,(157209/500000)⟩⟩, .regular ⟨.polynomial 19,[83, 51, 8, 1, 27],⟨areaIndex (3,5,8),true,(34407/250000)⟩⟩,
   .regular ⟨.polynomial 20,[77, 51, 6, 2, 23],⟨areaIndex (2,5,7),true,(295323/1000000)⟩⟩, .regular ⟨.polynomial 21,[78, 51, 7, 1, 24],⟨areaIndex (2,5,8),true,(109563/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(109563/1000000)⟩, ⟨areaIndex (2,5,7),true,(295323/1000000)⟩, ⟨areaIndex (3,5,8),true,(34407/250000)⟩,
   ⟨areaIndex (1,3,9),true,(157209/500000)⟩, ⟨areaIndex (3,5,7),true,(203897/1000000)⟩, ⟨areaIndex (1,2,3),true,(324721/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(551133/1000000)⟩, ⟨areaIndex (0,3,7),true,(67521/500000)⟩, ⟨areaIndex (2,5,9),true,(12897/100000)⟩,
   ⟨areaIndex (2,4,9),true,(31697/250000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,5,8),true,(213917/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[4, 52, 65, 54, 24],⟨areaIndex (3,5,8),true,(165861/1000000)⟩⟩, .regular ⟨.polynomial 23,[108, 59, 93, 84, 24],⟨areaIndex (1,6,7),true,(120749/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[103, 60, 94, 76, 25],⟨areaIndex (2,6,7),true,(181123/1000000)⟩⟩, .regular ⟨.polynomial 25,[108, 2, 99, 14, 22],⟨areaIndex (0,5,8),true,(68539/500000)⟩⟩,
   .regular ⟨.polynomial 26,[91, 69, 85, 80, 35],⟨areaIndex (2,5,9),true,(34829/250000)⟩⟩, .regular ⟨.polynomial 27,[8, 58, 86, 66, 30],⟨areaIndex (1,7,9),true,(30021/200000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 110, 76, 106, 15, 13, 44],⟨areaIndex (2,4,7),true,(136711/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 103, 61, 111, 7, 14, 46],⟨areaIndex (2,7,8),true,(121347/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[62, 14, 60, 15, 61, 104, 47],⟨areaIndex (7,8,9),true,(20397/200000)⟩⟩, .regular ⟨.polynomial 31,[13, 114, 21, 105, 94, 5, 41],⟨areaIndex (0,7,8),true,(107601/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[75, 26, 5, 106, 86, 6, 38],⟨areaIndex (0,8,9),true,(147541/500000)⟩⟩, .regular ⟨.polynomial 33,[110, 93, 10, 120, 107, 95, 44],⟨areaIndex (0,5,8),true,(171207/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(171207/1000000)⟩, ⟨areaIndex (0,8,9),true,(147541/500000)⟩, ⟨areaIndex (0,7,8),true,(107601/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(20397/200000)⟩, ⟨areaIndex (2,7,8),true,(121347/1000000)⟩, ⟨areaIndex (2,4,7),true,(136711/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(30021/200000)⟩, ⟨areaIndex (2,5,9),true,(34829/250000)⟩, ⟨areaIndex (0,5,8),true,(68539/500000)⟩,
   ⟨areaIndex (2,6,7),true,(181123/1000000)⟩, ⟨areaIndex (1,6,7),true,(120749/1000000)⟩, ⟨areaIndex (3,5,8),true,(165861/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[25, 94, 103, 96, 0, 95, 61],⟨areaIndex (5,6,8),true,(58737/500000)⟩⟩, .regular ⟨.polynomial 35,[117, 93, 90, 120, 109, 101, 54],⟨areaIndex (1,3,6),true,(19221/125000)⟩⟩,
   .regular ⟨.polynomial 36,[110, 8, 74, 120, 3, 99, 52],⟨areaIndex (1,7,8),true,(15149/100000)⟩⟩, .regular ⟨.polynomial 37,[119, 72, 30, 87, 116, 81, 37],⟨areaIndex (0,4,8),true,(64627/500000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 70, 112, 28, 121, 20, 53],⟨areaIndex (1,3,8),true,(40327/250000)⟩⟩, .regular ⟨.polynomial 39,[121, 69, 93, 5, 27, 16, 55],⟨areaIndex (2,5,8),true,(62223/500000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 71, 96, 99, 103, 13, 43],⟨areaIndex (1,2,7),true,(169703/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 111, 115, 17, 124, 83, 69],⟨areaIndex (6,7,8),true,(93739/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[130, 83, 25, 111, 124, 100, 70],⟨areaIndex (2,6,8),true,(92871/500000)⟩⟩, .regular ⟨.polynomial 43,[125, 74, 120, 91, 123, 82, 49],⟨areaIndex (0,7,9),true,(54573/200000)⟩⟩,
   .regular ⟨.polynomial 44,[129, 37, 8],⟨areaIndex (0,1,3),true,(371579/1000000)⟩⟩, .regular ⟨.polynomial 45,[130, 37, 106],⟨areaIndex (0,1,4),true,(340309/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(340309/1000000)⟩, ⟨areaIndex (0,1,3),true,(371579/1000000)⟩, ⟨areaIndex (0,7,9),true,(54573/200000)⟩,
   ⟨areaIndex (2,6,8),true,(92871/500000)⟩, ⟨areaIndex (6,7,8),true,(93739/1000000)⟩, ⟨areaIndex (1,2,7),true,(169703/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(62223/500000)⟩, ⟨areaIndex (1,3,8),true,(40327/250000)⟩, ⟨areaIndex (0,4,8),true,(64627/500000)⟩,
   ⟨areaIndex (1,7,8),true,(15149/100000)⟩, ⟨areaIndex (1,3,6),true,(19221/125000)⟩, ⟨areaIndex (5,6,8),true,(58737/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[131, 116, 22],⟨areaIndex (0,1,7),true,(306749/1000000)⟩⟩, .regular ⟨.polynomial 47,[126, 38, 96],⟨areaIndex (0,2,5),true,(140181/500000)⟩⟩,
   .regular ⟨.polynomial 48,[127, 118, 23],⟨areaIndex (0,2,7),true,(367123/1000000)⟩⟩, .regular ⟨.polynomial 49,[123, 15, 26],⟨areaIndex (0,3,5),true,(107517/250000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 18, 84],⟨areaIndex (0,4,7),true,(65971/200000)⟩⟩, .regular ⟨.polynomial 51,[17, 19, 83],⟨areaIndex (0,5,7),true,(11619/31250)⟩⟩,
   .regular ⟨.polynomial 52,[11, 115, 108],⟨areaIndex (1,2,3),true,(355703/1000000)⟩⟩, .regular ⟨.polynomial 53,[113, 16, 87],⟨areaIndex (1,4,7),true,(33749/100000)⟩⟩,
   .regular ⟨.polynomial 54,[110, 25, 99],⟨areaIndex (2,3,4),true,(322711/1000000)⟩⟩, .regular ⟨.polynomial 55,[111, 25, 95],⟨areaIndex (2,3,8),true,(307347/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[106, 13, 91],⟨areaIndex (2,4,6),true,(185871/500000)⟩⟩, .regular ⟨.polynomial 57,[92, 91, 15],⟨areaIndex (4,6,7),true,(279739/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(279739/1000000)⟩, ⟨areaIndex (2,4,6),true,(185871/500000)⟩, ⟨areaIndex (2,3,8),true,(307347/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(322711/1000000)⟩, ⟨areaIndex (1,4,7),true,(33749/100000)⟩, ⟨areaIndex (1,2,3),true,(355703/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(11619/31250)⟩, ⟨areaIndex (0,4,7),true,(65971/200000)⟩, ⟨areaIndex (0,3,5),true,(107517/250000)⟩,
   ⟨areaIndex (0,2,7),true,(367123/1000000)⟩, ⟨areaIndex (0,2,5),true,(140181/500000)⟩, ⟨areaIndex (0,1,7),true,(306749/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 58,[90, 88, 27],⟨areaIndex (5,7,9),true,(57597/200000)⟩⟩, .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [12, 83] ⟨areaIndex (1,7,8),true,(49237/250000)⟩,
   .support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [143, 85] ⟨areaIndex (0,7,8),true,(163889/1000000)⟩, .regular ⟨.polynomial 61,[8],⟨areaIndex (1,2,5),true,(355703/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[109],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 63,[8],⟨areaIndex (2,4,5),false,(677289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,1,7, false⟩,[91, 125, 56, 149, 17, 10],⟨areaIndex (1,6,7),true,(126799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,2,9, false⟩,[92, 126, 57, 150, 53, 130, 52],⟨areaIndex (2,6,9),true,(51051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,3,4, true⟩,[93, 127, 58, 151, 84, 77],⟨areaIndex (3,4,6),false,(52797/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,3,5, true⟩,[94, 128, 59, 152, 84, 77, 114],⟨areaIndex (3,5,6),false,(755323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,2, true⟩,[93, 3, 138, 153, 156, 88],⟨areaIndex (0,2,6),false,(13027/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,8, true⟩,[94, 4, 139, 154, 152, 8],⟨areaIndex (0,6,8),true,(48793/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(48793/500000)⟩, ⟨areaIndex (0,2,6),false,(13027/50000)⟩, ⟨areaIndex (3,5,6),false,(755323/1000000)⟩,
   ⟨areaIndex (3,4,6),false,(52797/100000)⟩, ⟨areaIndex (2,6,9),true,(51051/500000)⟩, ⟨areaIndex (1,6,7),true,(126799/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(677289/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(355703/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(163889/1000000)⟩, ⟨areaIndex (1,7,8),true,(49237/250000)⟩, ⟨areaIndex (5,7,9),true,(57597/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,3, true⟩,[95, 5, 140, 155, 98, 133],⟨areaIndex (1,3,6),false,(145421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,0,3, false⟩,[95, 129, 1, 156, 99, 145],⟨areaIndex (0,3,6),false,(250273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[96, 130, 2, 157, 25, 12],⟨areaIndex (1,6,7),true,(5117/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,3, false⟩,[97, 131, 3, 158, 155, 20, 17],⟨areaIndex (2,3,6),true,(6538/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[98, 132, 4, 159, 25, 33, 44],⟨areaIndex (2,6,7),true,(98327/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[99, 133, 5, 160, 60, 138, 115],⟨areaIndex (3,6,7),true,(103677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[99, 132, 61, 27, 30, 89, 87],⟨areaIndex (1,4,7),false,(605881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[100, 133, 62, 28, 150, 130, 124],⟨areaIndex (4,5,7),true,(30037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[98, 3, 148, 157, 160, 63],⟨areaIndex (0,3,6),true,(131479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[99, 4, 149, 158, 160, 28],⟨areaIndex (0,4,6),true,(1299/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,5, true⟩,[100, 5, 150, 159, 32, 28],⟨areaIndex (0,5,6),true,(25857/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,3, true⟩,[101, 6, 151, 160, 104, 86],⟨areaIndex (2,3,6),false,(38801/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(38801/62500)⟩, ⟨areaIndex (0,5,6),true,(25857/250000)⟩, ⟨areaIndex (0,4,6),true,(1299/8000)⟩,
   ⟨areaIndex (0,3,6),true,(131479/1000000)⟩, ⟨areaIndex (4,5,7),true,(30037/200000)⟩, ⟨areaIndex (1,4,7),false,(605881/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(103677/1000000)⟩, ⟨areaIndex (2,6,7),true,(98327/500000)⟩, ⟨areaIndex (2,3,6),true,(6538/15625)⟩,
   ⟨areaIndex (1,6,7),true,(5117/40000)⟩, ⟨areaIndex (0,3,6),false,(250273/1000000)⟩, ⟨areaIndex (1,3,6),false,(145421/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[102, 7, 152, 161, 104, 53],⟨areaIndex (2,4,6),false,(563103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[103, 8, 153, 162, 157, 27, 123],⟨areaIndex (3,6,8),true,(126993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[104, 9, 154, 163, 157, 137, 6],⟨areaIndex (4,5,6),true,(4851/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[103, 129, 47, 159, 155, 9, 27],⟨areaIndex (6,7,8),true,(61561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[102, 125, 42, 71, 174, 33, 151],⟨areaIndex (1,2,7),true,(184067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[102, 119, 26, 53, 113, 112],⟨areaIndex (0,1,8),false,(348173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[103, 120, 27, 54, 170, 145, 144],⟨areaIndex (2,3,8),true,(2479/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,9, false⟩,[104, 121, 28, 55, 77, 62, 137],⟨areaIndex (2,8,9),true,(104477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[104, 146, 153, 3, 45, 172],⟨areaIndex (0,3,7),true,(142793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[105, 147, 154, 4, 103, 101],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[106, 148, 155, 5, 154, 145, 139],⟨areaIndex (4,5,7),true,(166369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[11, 17, 18, 149, 30, 142],⟨areaIndex (2,5,7),false,(18929/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(18929/31250)⟩, ⟨areaIndex (4,5,7),true,(166369/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (0,3,7),true,(142793/1000000)⟩, ⟨areaIndex (2,8,9),true,(104477/1000000)⟩, ⟨areaIndex (2,3,8),true,(2479/8000)⟩,
   ⟨areaIndex (0,1,8),false,(348173/1000000)⟩, ⟨areaIndex (1,2,7),true,(184067/1000000)⟩, ⟨areaIndex (6,7,8),true,(61561/500000)⟩,
   ⟨areaIndex (4,5,6),true,(4851/25000)⟩, ⟨areaIndex (3,6,8),true,(126993/1000000)⟩, ⟨areaIndex (2,4,6),false,(563103/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[12, 18, 19, 150, 39, 140],⟨areaIndex (3,4,7),true,(11961/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[31, 132, 55, 145, 143, 128, 36],⟨areaIndex (7,8,9),true,(119773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[13, 131, 53, 146, 118, 27],⟨areaIndex (0,2,8),false,(61657/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,0,4, true⟩,[14, 132, 54, 147, 178, 17],⟨areaIndex (0,4,8),true,(28287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,4,5, false⟩,[15, 133, 55, 148, 151, 13],⟨areaIndex (4,5,8),true,(24619/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 131, 69, 59, 44, 146, 4],⟨areaIndex (3,4,8),true,(6441/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,0,5, true⟩,[33, 135, 16, 0, 50, 173, 19],⟨areaIndex (0,5,8),true,(174997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[34, 136, 17, 1, 108, 19],⟨areaIndex (2,3,8),false,(500911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[106, 135, 141, 7, 28, 45, 36],⟨areaIndex (2,6,7),true,(53263/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[107, 136, 142, 8, 14, 153, 13],⟨areaIndex (2,7,8),true,(1363/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[107, 45, 143, 86, 51, 42, 169],⟨areaIndex (1,2,7),true,(216903/1000000)⟩⟩, .support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [52, 3] ⟨areaIndex (1,2,8),true,(43527/200000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(43527/200000)⟩, ⟨areaIndex (1,2,7),true,(216903/1000000)⟩, ⟨areaIndex (2,7,8),true,(1363/10000)⟩,
   ⟨areaIndex (2,6,7),true,(53263/250000)⟩, ⟨areaIndex (2,3,8),false,(500911/1000000)⟩, ⟨areaIndex (0,5,8),true,(174997/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6441/50000)⟩, ⟨areaIndex (4,5,8),true,(24619/250000)⟩, ⟨areaIndex (0,4,8),true,(28287/200000)⟩,
   ⟨areaIndex (0,2,8),false,(61657/100000)⟩, ⟨areaIndex (7,8,9),true,(119773/1000000)⟩, ⟨areaIndex (3,4,7),true,(11961/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 65,[176, 30],⟨areaIndex (0,2,3),true,(703527/1000000)⟩⟩, .regular ⟨.polynomial 66,[37, 142],⟨areaIndex (0,2,4),true,(174359/250000)⟩⟩,
   .regular ⟨.polynomial 67,[193, 29, 72],⟨areaIndex (0,1,3),true,(378247/1000000)⟩⟩, .regular ⟨.polynomial 0,[194, 29, 170],⟨areaIndex (0,1,4),true,(2787/8000)⟩⟩,
   .regular ⟨.polynomial 68,[195, 180, 37],⟨areaIndex (0,1,7),true,(12557/40000)⟩⟩, .regular ⟨.polynomial 69,[196, 41, 169],⟨areaIndex (0,1,8),true,(141793/500000)⟩⟩,
   .regular ⟨.polynomial 1,[135, 191, 33],⟨areaIndex (2,3,6),false,(308789/500000)⟩⟩, .regular ⟨.polynomial 2,[192, 183, 10],⟨areaIndex (0,2,7),true,(99763/250000)⟩⟩,
   .regular ⟨.polynomial 70,[188, 16, 14],⟨areaIndex (0,3,4),true,(72651/200000)⟩⟩, .regular ⟨.polynomial 71,[17, 54, 149],⟨areaIndex (0,4,7),true,(99581/250000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 55, 148],⟨areaIndex (0,5,7),true,(215943/500000)⟩⟩, .regular ⟨.polynomial 72,[12, 180, 173],⟨areaIndex (1,2,3),true,(402903/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(402903/1000000)⟩, ⟨areaIndex (0,5,7),true,(215943/500000)⟩, ⟨areaIndex (0,4,7),true,(99581/250000)⟩,
   ⟨areaIndex (0,3,4),true,(72651/200000)⟩, ⟨areaIndex (0,2,7),true,(99763/250000)⟩, ⟨areaIndex (2,3,6),false,(308789/500000)⟩,
   ⟨areaIndex (0,1,8),true,(141793/500000)⟩, ⟨areaIndex (0,1,7),true,(12557/40000)⟩, ⟨areaIndex (0,1,4),true,(2787/8000)⟩,
   ⟨areaIndex (0,1,3),true,(378247/1000000)⟩, ⟨areaIndex (0,2,4),true,(174359/250000)⟩, ⟨areaIndex (0,2,3),true,(703527/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 73,[12, 178, 168],⟨areaIndex (1,2,4),true,(80727/200000)⟩⟩, .regular ⟨.polynomial 74,[179, 59, 153],⟨areaIndex (1,4,7),true,(95737/250000)⟩⟩,
   .regular ⟨.polynomial 75,[176, 16, 160],⟨areaIndex (2,3,8),true,(3223/10000)⟩⟩, .regular ⟨.polynomial 76,[21, 37, 156],⟨areaIndex (3,4,6),true,(348813/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[99, 38, 87],⟨areaIndex (3,5,6),true,(51291/125000)⟩⟩, .regular ⟨.polynomial 78,[158, 157, 37],⟨areaIndex (4,6,7),true,(154561/500000)⟩⟩,
   .regular ⟨.polynomial 79,[156, 154, 28],⟨areaIndex (5,7,9),true,(305773/1000000)⟩⟩, .regular ⟨.polynomial 80,[210, 64, 13, 195, 150],⟨areaIndex (0,6,8),true,(98597/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[19, 196, 205, 35, 146],⟨areaIndex (0,3,6),true,(134219/1000000)⟩⟩, .regular ⟨.polynomial 8,[19, 197, 206, 11, 147],⟨areaIndex (0,4,6),true,(86889/500000)⟩⟩,
   .regular ⟨.polynomial 81,[216, 189, 213, 9, 155],⟨areaIndex (1,2,6),true,(24437/250000)⟩⟩, .regular ⟨.polynomial 82,[214, 9, 18, 190, 156],⟨areaIndex (1,6,7),true,(137159/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(137159/1000000)⟩, ⟨areaIndex (1,2,6),true,(24437/250000)⟩, ⟨areaIndex (0,4,6),true,(86889/500000)⟩,
   ⟨areaIndex (0,3,6),true,(134219/1000000)⟩, ⟨areaIndex (0,6,8),true,(98597/1000000)⟩, ⟨areaIndex (5,7,9),true,(305773/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(154561/500000)⟩, ⟨areaIndex (3,5,6),true,(51291/125000)⟩, ⟨areaIndex (3,4,6),true,(348813/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3223/10000)⟩, ⟨areaIndex (1,4,7),true,(95737/250000)⟩, ⟨areaIndex (1,2,4),true,(80727/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[218, 184, 23, 195, 144],⟨areaIndex (0,2,9),true,(106739/1000000)⟩⟩, .regular ⟨.polynomial 13,[23, 179, 0, 102, 151],⟨areaIndex (2,4,9),true,(135491/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 188, 25, 195, 146],⟨areaIndex (0,3,7),true,(144963/1000000)⟩⟩, .regular ⟨.polynomial 83,[189, 9, 104, 57, 132],⟨areaIndex (3,4,7),true,(53597/500000)⟩⟩,
   .regular ⟨.polynomial 28,[167, 27, 182, 19, 2, 1, 150],⟨areaIndex (2,4,7),true,(9437/62500)⟩⟩, .regular ⟨.polynomial 84,[17, 205, 191, 220, 198, 214, 63],⟨areaIndex (1,2,7),true,(13677/62500)⟩⟩,
   .regular ⟨.polynomial 85,[215, 16, 206, 17, 22, 197, 163],⟨areaIndex (2,6,7),true,(233357/1000000)⟩⟩, .regular ⟨.polynomial 86,[20, 197, 169, 27, 76, 199, 60],⟨areaIndex (0,5,8),true,(209379/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[15, 198, 54, 200, 115, 199, 149],⟨areaIndex (5,6,8),true,(71523/500000)⟩⟩, .regular ⟨.polynomial 35,[32, 197, 18, 224, 213, 10, 42],⟨areaIndex (1,3,6),true,(169473/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[33, 175, 13, 190, 219, 40, 27],⟨areaIndex (0,4,8),true,(145553/1000000)⟩⟩, .regular ⟨.polynomial 88,[34, 173, 197, 3, 8, 101, 161],⟨areaIndex (3,5,8),true,(87771/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(87771/500000)⟩, ⟨areaIndex (0,4,8),true,(145553/1000000)⟩, ⟨areaIndex (1,3,6),true,(169473/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(71523/500000)⟩, ⟨areaIndex (0,5,8),true,(209379/1000000)⟩, ⟨areaIndex (2,6,7),true,(233357/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(13677/62500)⟩, ⟨areaIndex (2,4,7),true,(9437/62500)⟩, ⟨areaIndex (3,4,7),true,(53597/500000)⟩,
   ⟨areaIndex (0,3,7),true,(144963/1000000)⟩, ⟨areaIndex (2,4,9),true,(135491/1000000)⟩, ⟨areaIndex (0,2,9),true,(106739/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 39,[35, 172, 196, 4, 11, 0, 158],⟨areaIndex (2,5,8),true,(131663/1000000)⟩⟩, .regular ⟨.polynomial 42,[231, 59, 25, 17, 36, 201, 171],⟨areaIndex (2,6,8),true,(210127/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[37, 48, 198, 83, 13, 184, 160],⟨areaIndex (2,7,8),true,(5561/40000)⟩⟩, .regular ⟨.polynomial 44,[230, 18, 5],⟨areaIndex (0,1,3),true,(99173/250000)⟩⟩,
   .regular ⟨.polynomial 45,[231, 18, 207],⟨areaIndex (0,1,4),true,(179889/500000)⟩⟩, .regular ⟨.polynomial 46,[232, 217, 17],⟨areaIndex (0,1,7),true,(323159/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[233, 22, 206],⟨areaIndex (0,1,8),true,(284597/1000000)⟩⟩, .regular ⟨.polynomial 91,[172, 228, 22],⟨areaIndex (2,3,6),false,(307419/500000)⟩⟩,
   .regular ⟨.polynomial 48,[229, 220, 13],⟨areaIndex (0,2,7),true,(419357/1000000)⟩⟩, .regular ⟨.polynomial 92,[225, 10, 51],⟨areaIndex (0,3,4),true,(367373/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 91, 186],⟨areaIndex (0,4,7),true,(201221/500000)⟩⟩, .regular ⟨.polynomial 52,[17, 216, 209],⟨areaIndex (1,2,3),true,(12651/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(12651/31250)⟩, ⟨areaIndex (0,4,7),true,(201221/500000)⟩, ⟨areaIndex (0,3,4),true,(367373/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(419357/1000000)⟩, ⟨areaIndex (2,3,6),false,(307419/500000)⟩, ⟨areaIndex (0,1,8),true,(284597/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(323159/1000000)⟩, ⟨areaIndex (0,1,4),true,(179889/500000)⟩, ⟨areaIndex (0,1,3),true,(99173/250000)⟩,
   ⟨areaIndex (2,7,8),true,(5561/40000)⟩, ⟨areaIndex (2,6,8),true,(210127/1000000)⟩, ⟨areaIndex (2,5,8),true,(131663/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[210, 19, 20],⟨areaIndex (2,3,4),true,(175593/500000)⟩⟩, .regular ⟨.polynomial 55,[211, 10, 195],⟨areaIndex (2,3,8),true,(13001/40000)⟩⟩,
   .regular ⟨.polynomial 93,[13, 11, 188],⟨areaIndex (2,5,7),true,(45461/125000)⟩⟩, .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [9, 69] ⟨areaIndex (1,7,8),true,(213173/1000000)⟩,
   .support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [9, 183] ⟨areaIndex (0,7,8),true,(20897/125000)⟩, .regular ⟨.polynomial 61,[5],⟨areaIndex (1,2,5),true,(12651/31250)⟩⟩,
   .regular ⟨.polynomial 63,[5],⟨areaIndex (2,4,5),false,(324407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,1,7, false⟩,[188, 222, 33, 246, 13, 41],⟨areaIndex (1,6,7),true,(4343/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,2, true⟩,[187, 0, 232, 247, 250, 182],⟨areaIndex (0,2,6),false,(121811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,8, true⟩,[188, 1, 233, 248, 14, 4],⟨areaIndex (0,6,8),true,(12443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[76, 222, 0, 249, 16, 6],⟨areaIndex (1,6,7),true,(71629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[77, 223, 1, 250, 14, 29, 20],⟨areaIndex (2,6,7),true,(236721/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(236721/1000000)⟩, ⟨areaIndex (1,6,7),true,(71629/500000)⟩, ⟨areaIndex (0,6,8),true,(12443/125000)⟩,
   ⟨areaIndex (0,2,6),false,(121811/500000)⟩, ⟨areaIndex (1,6,7),true,(4343/31250)⟩, ⟨areaIndex (2,4,5),false,(324407/500000)⟩,
   ⟨areaIndex (1,2,5),true,(12651/31250)⟩, ⟨areaIndex (0,7,8),true,(20897/125000)⟩, ⟨areaIndex (1,7,8),true,(213173/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(45461/125000)⟩, ⟨areaIndex (2,3,8),true,(13001/40000)⟩, ⟨areaIndex (2,3,4),true,(175593/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[78, 224, 2, 251, 33, 229, 206],⟨areaIndex (3,6,7),true,(106879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[190, 223, 34, 16, 20, 180, 178],⟨areaIndex (1,4,7),false,(597083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[188, 2, 238, 247, 61, 35],⟨areaIndex (0,3,6),true,(134563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[189, 3, 239, 248, 61, 16],⟨areaIndex (0,4,6),true,(174431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[190, 4, 240, 249, 192, 35],⟨areaIndex (2,4,6),false,(280419/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[191, 5, 241, 250, 192, 14],⟨areaIndex (2,5,6),false,(236063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[192, 6, 242, 251, 246, 16, 212],⟨areaIndex (3,6,8),true,(129797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,4,5, false⟩,[193, 7, 243, 252, 246, 226, 80],⟨areaIndex (4,5,6),true,(25079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[192, 74, 33, 248, 244, 7, 50],⟨areaIndex (6,7,8),true,(64271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[190, 207, 16, 37, 201, 200],⟨areaIndex (0,1,8),false,(86931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[190, 232, 239, 40, 30, 69],⟨areaIndex (0,3,7),true,(29487/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[191, 233, 240, 41, 30, 69, 25],⟨areaIndex (0,4,7),true,(20371/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(20371/50000)⟩, ⟨areaIndex (0,3,7),true,(29487/200000)⟩, ⟨areaIndex (0,1,8),false,(86931/250000)⟩,
   ⟨areaIndex (6,7,8),true,(64271/500000)⟩, ⟨areaIndex (4,5,6),true,(25079/125000)⟩, ⟨areaIndex (3,6,8),true,(129797/1000000)⟩,
   ⟨areaIndex (2,5,6),false,(236063/500000)⟩, ⟨areaIndex (2,4,6),false,(280419/500000)⟩, ⟨areaIndex (0,4,6),true,(174431/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(134563/1000000)⟩, ⟨areaIndex (1,4,7),false,(597083/1000000)⟩, ⟨areaIndex (3,6,7),true,(106879/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[10, 212, 20, 238, 243, 46, 226],⟨areaIndex (2,8,9),true,(10817/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[29, 12, 13, 235, 116, 228],⟨areaIndex (2,5,7),false,(23923/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[30, 13, 14, 236, 25, 58],⟨areaIndex (3,4,7),true,(7113/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[31, 14, 15, 237, 9, 113],⟨areaIndex (5,6,7),false,(118369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[21, 83, 39, 232, 230, 215, 57],⟨areaIndex (7,8,9),true,(61749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[12, 218, 39, 233, 205, 20],⟨areaIndex (0,2,8),false,(153199/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,4,5, false⟩,[13, 219, 40, 234, 237, 10],⟨areaIndex (4,5,8),true,(99967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 217, 40, 42, 30, 232, 4],⟨areaIndex (3,4,8),true,(2152/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[119, 221, 13, 0, 193, 36],⟨areaIndex (2,3,8),false,(248611/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[191, 220, 226, 6, 31, 237, 8],⟨areaIndex (2,7,8),true,(140447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[191, 63, 227, 170, 34, 28, 253],⟨areaIndex (1,2,7),true,(246941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[7, 14, 221, 50, 236, 67, 8],⟨areaIndex (3,4,8),true,(69113/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(69113/500000)⟩, ⟨areaIndex (1,2,7),true,(246941/1000000)⟩, ⟨areaIndex (2,7,8),true,(140447/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(248611/500000)⟩, ⟨areaIndex (3,4,8),true,(2152/15625)⟩, ⟨areaIndex (4,5,8),true,(99967/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(153199/250000)⟩, ⟨areaIndex (7,8,9),true,(61749/500000)⟩, ⟨areaIndex (5,6,7),false,(118369/200000)⟩,
   ⟨areaIndex (3,4,7),true,(7113/62500)⟩, ⟨areaIndex (2,5,7),false,(23923/40000)⟩, ⟨areaIndex (2,8,9),true,(10817/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [36, 3] ⟨areaIndex (1,2,8),true,(62213/250000)⟩, .regular ⟨.polynomial 65,[261, 24],⟨areaIndex (0,2,3),true,(706729/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[28, 227],⟨areaIndex (0,2,4),true,(349697/500000)⟩⟩, .regular ⟨.polynomial 67,[278, 24, 53],⟨areaIndex (0,1,3),true,(99259/250000)⟩⟩,
   .regular ⟨.polynomial 0,[279, 24, 255],⟨areaIndex (0,1,4),true,(360431/1000000)⟩⟩, .regular ⟨.polynomial 68,[280, 265, 30],⟨areaIndex (0,1,7),true,(164629/500000)⟩⟩,
   .regular ⟨.polynomial 69,[281, 32, 254],⟨areaIndex (0,1,8),true,(35693/125000)⟩⟩, .regular ⟨.polynomial 1,[220, 276, 28],⟨areaIndex (2,3,6),false,(307247/500000)⟩⟩,
   .regular ⟨.polynomial 2,[277, 268, 32],⟨areaIndex (0,2,7),true,(422721/1000000)⟩⟩, .regular ⟨.polynomial 70,[273, 58, 9],⟨areaIndex (0,3,4),true,(376779/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[62, 41, 232],⟨areaIndex (0,5,7),true,(93911/200000)⟩⟩, .regular ⟨.polynomial 72,[12, 264, 257],⟨areaIndex (1,2,3),true,(432941/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(432941/1000000)⟩, ⟨areaIndex (0,5,7),true,(93911/200000)⟩, ⟨areaIndex (0,3,4),true,(376779/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(422721/1000000)⟩, ⟨areaIndex (2,3,6),false,(307247/500000)⟩, ⟨areaIndex (0,1,8),true,(35693/125000)⟩,
   ⟨areaIndex (0,1,7),true,(164629/500000)⟩, ⟨areaIndex (0,1,4),true,(360431/1000000)⟩, ⟨areaIndex (0,1,3),true,(99259/250000)⟩,
   ⟨areaIndex (0,2,4),true,(349697/500000)⟩, ⟨areaIndex (0,2,3),true,(706729/1000000)⟩, ⟨areaIndex (1,2,8),true,(62213/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 73,[11, 262, 252],⟨areaIndex (1,2,4),true,(108713/250000)⟩⟩, .regular ⟨.polynomial 74,[263, 45, 237],⟨areaIndex (1,4,7),true,(399173/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[260, 69, 23],⟨areaIndex (2,3,4),true,(1789/5000)⟩⟩, .regular ⟨.polynomial 75,[261, 17, 245],⟨areaIndex (2,3,8),true,(326447/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[16, 33, 241],⟨areaIndex (3,4,6),true,(361023/1000000)⟩⟩, .regular ⟨.polynomial 77,[65, 34, 68],⟨areaIndex (3,5,6),true,(89677/200000)⟩⟩,
   .regular ⟨.polynomial 78,[243, 242, 33],⟨areaIndex (4,6,7),true,(157271/500000)⟩⟩, .regular ⟨.polynomial 79,[241, 239, 26],⟨areaIndex (5,7,9),true,(154749/500000)⟩⟩,
   .regular ⟨.polynomial 80,[295, 51, 13, 280, 235],⟨areaIndex (0,6,8),true,(12469/125000)⟩⟩, .regular ⟨.polynomial 7,[19, 281, 290, 34, 231],⟨areaIndex (0,3,6),true,(135463/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 282, 291, 34, 232],⟨areaIndex (0,4,6),true,(175531/1000000)⟩⟩, .regular ⟨.polynomial 81,[301, 274, 298, 10, 240],⟨areaIndex (1,2,6),true,(25973/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(25973/250000)⟩, ⟨areaIndex (0,4,6),true,(175531/1000000)⟩, ⟨areaIndex (0,3,6),true,(135463/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(12469/125000)⟩, ⟨areaIndex (5,7,9),true,(154749/500000)⟩, ⟨areaIndex (4,6,7),true,(157271/500000)⟩,
   ⟨areaIndex (3,5,6),true,(89677/200000)⟩, ⟨areaIndex (3,4,6),true,(361023/1000000)⟩, ⟨areaIndex (2,3,8),true,(326447/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1789/5000)⟩, ⟨areaIndex (1,4,7),true,(399173/1000000)⟩, ⟨areaIndex (1,2,4),true,(108713/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 11,[300, 274, 17, 276, 241],⟨areaIndex (1,5,8),true,(109253/500000)⟩⟩, .regular ⟨.polynomial 95,[300, 57, 19, 273, 39],⟨areaIndex (1,6,7),true,(5803/40000)⟩⟩,
   .regular ⟨.polynomial 12,[304, 270, 24, 281, 230],⟨areaIndex (0,2,9),true,(3349/31250)⟩⟩, .regular ⟨.polynomial 13,[24, 265, 0, 82, 237],⟨areaIndex (2,4,9),true,(8657/62500)⟩⟩,
   .regular ⟨.polynomial 15,[24, 274, 26, 281, 232],⟨areaIndex (0,3,7),true,(14791/100000)⟩⟩, .regular ⟨.polynomial 96,[14, 52, 275, 12, 21],⟨areaIndex (3,4,7),true,(11687/100000)⟩⟩,
   .regular ⟨.polynomial 28,[253, 28, 268, 20, 2, 1, 236],⟨areaIndex (2,4,7),true,(154043/1000000)⟩⟩, .regular ⟨.polynomial 85,[300, 17, 291, 18, 22, 282, 248],⟨areaIndex (2,6,7),true,(123677/500000)⟩⟩,
   .regular ⟨.polynomial 86,[21, 282, 254, 27, 63, 284, 54],⟨areaIndex (0,5,8),true,(222033/1000000)⟩⟩, .regular ⟨.polynomial 87,[15, 283, 50, 285, 81, 284, 234],⟨areaIndex (5,6,8),true,(75537/500000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 282, 18, 309, 298, 10, 40],⟨areaIndex (1,3,6),true,(34513/200000)⟩⟩, .regular ⟨.polynomial 97,[30, 257, 285, 24, 28, 132, 133],⟨areaIndex (0,4,8),true,(150457/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(150457/1000000)⟩, ⟨areaIndex (1,3,6),true,(34513/200000)⟩, ⟨areaIndex (5,6,8),true,(75537/500000)⟩,
   ⟨areaIndex (0,5,8),true,(222033/1000000)⟩, ⟨areaIndex (2,6,7),true,(123677/500000)⟩, ⟨areaIndex (2,4,7),true,(154043/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(11687/100000)⟩, ⟨areaIndex (0,3,7),true,(14791/100000)⟩, ⟨areaIndex (2,4,9),true,(8657/62500)⟩,
   ⟨areaIndex (0,2,9),true,(3349/31250)⟩, ⟨areaIndex (1,6,7),true,(5803/40000)⟩, ⟨areaIndex (1,5,8),true,(109253/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 88,[34, 258, 282, 3, 7, 83, 246],⟨areaIndex (3,5,8),true,(180503/1000000)⟩⟩, .regular ⟨.polynomial 39,[35, 257, 281, 4, 10, 0, 243],⟨areaIndex (2,5,8),true,(33577/250000)⟩⟩,
   .regular ⟨.polynomial 42,[316, 55, 26, 17, 36, 286, 256],⟨areaIndex (2,6,8),true,(4347/20000)⟩⟩, .regular ⟨.polynomial 89,[37, 46, 283, 70, 12, 269, 245],⟨areaIndex (2,7,8),true,(2239/15625)⟩⟩,
   .regular ⟨.polynomial 98,[259, 35, 252],⟨areaIndex (1,2,4),false,(387113/500000)⟩⟩, .regular ⟨.polynomial 44,[316, 19, 6],⟨areaIndex (0,1,3),true,(100257/250000)⟩⟩,
   .regular ⟨.polynomial 45,[317, 19, 293],⟨areaIndex (0,1,4),true,(361531/1000000)⟩⟩, .regular ⟨.polynomial 46,[318, 303, 17],⟨areaIndex (0,1,7),true,(13243/40000)⟩⟩,
   .regular ⟨.polynomial 90,[319, 23, 292],⟨areaIndex (0,1,8),true,(35719/125000)⟩⟩, .regular ⟨.polynomial 91,[258, 314, 23],⟨areaIndex (2,3,6),false,(306797/500000)⟩⟩,
   .regular ⟨.polynomial 48,[315, 306, 14],⟨areaIndex (0,2,7),true,(216677/500000)⟩⟩, .regular ⟨.polynomial 92,[311, 11, 47],⟨areaIndex (0,3,4),true,(381683/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(381683/1000000)⟩, ⟨areaIndex (0,2,7),true,(216677/500000)⟩, ⟨areaIndex (2,3,6),false,(306797/500000)⟩,
   ⟨areaIndex (0,1,8),true,(35719/125000)⟩, ⟨areaIndex (0,1,7),true,(13243/40000)⟩, ⟨areaIndex (0,1,4),true,(361531/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(100257/250000)⟩, ⟨areaIndex (1,2,4),false,(387113/500000)⟩, ⟨areaIndex (2,7,8),true,(2239/15625)⟩,
   ⟨areaIndex (2,6,8),true,(4347/20000)⟩, ⟨areaIndex (2,5,8),true,(33577/250000)⟩, ⟨areaIndex (3,5,8),true,(180503/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 50,[12, 79, 272],⟨areaIndex (0,4,7),true,(410633/1000000)⟩⟩, .regular ⟨.polynomial 54,[295, 18, 19],⟨areaIndex (2,3,4),true,(363913/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[296, 10, 280],⟨areaIndex (2,3,8),true,(20581/62500)⟩⟩, .regular ⟨.polynomial 93,[13, 11, 273],⟨areaIndex (2,5,7),true,(92651/250000)⟩⟩,
   .regular ⟨.polynomial 99,[15, 69, 18],⟨areaIndex (3,5,6),true,(230687/500000)⟩⟩, .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [9, 67] ⟨areaIndex (1,7,8),true,(10927/50000)⟩,
   .support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [9, 269] ⟨areaIndex (0,7,8),true,(33571/200000)⟩, .regular ⟨.polynomial 61,[43],⟨areaIndex (1,2,5),true,(432941/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[6],⟨areaIndex (2,4,5),false,(636087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[274, 308, 34, 332, 28, 310, 27],⟨areaIndex (3,6,7),true,(21701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,2, true⟩,[273, 32, 318, 333, 336, 268],⟨areaIndex (0,2,6),false,(58787/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,8, true⟩,[274, 33, 319, 334, 14, 4],⟨areaIndex (0,6,8),true,(24987/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(24987/250000)⟩, ⟨areaIndex (0,2,6),false,(58787/250000)⟩, ⟨areaIndex (3,6,7),true,(21701/200000)⟩,
   ⟨areaIndex (2,4,5),false,(636087/1000000)⟩, ⟨areaIndex (1,2,5),true,(432941/1000000)⟩, ⟨areaIndex (0,7,8),true,(33571/200000)⟩,
   ⟨areaIndex (1,7,8),true,(10927/50000)⟩, ⟨areaIndex (3,5,6),true,(230687/500000)⟩, ⟨areaIndex (2,5,7),true,(92651/250000)⟩,
   ⟨areaIndex (2,3,8),true,(20581/62500)⟩, ⟨areaIndex (2,3,4),true,(363913/1000000)⟩, ⟨areaIndex (0,4,7),true,(410633/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[74, 308, 0, 335, 16, 6],⟨areaIndex (1,6,7),true,(36749/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[75, 309, 1, 336, 14, 62, 21],⟨areaIndex (2,6,7),true,(31333/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[275, 308, 33, 15, 19, 21, 263],⟨areaIndex (1,4,7),false,(594487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[273, 1, 323, 332, 61, 34],⟨areaIndex (0,3,6),true,(67769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,4, true⟩,[274, 2, 324, 333, 61, 15],⟨areaIndex (0,4,6),true,(176041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[275, 3, 325, 334, 277, 34],⟨areaIndex (2,4,6),false,(280177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[276, 4, 326, 335, 277, 14],⟨areaIndex (2,5,6),false,(471029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[277, 5, 327, 336, 331, 16, 297],⟨areaIndex (3,6,8),true,(65237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[276, 68, 32, 332, 328, 10, 49],⟨areaIndex (6,7,8),true,(64927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[273, 315, 322, 70, 27, 67],⟨areaIndex (0,3,7),true,(29689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[274, 316, 323, 71, 27, 67, 22],⟨areaIndex (0,4,7),true,(413977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[169, 293, 17, 46, 287, 286],⟨areaIndex (0,1,8),false,(347221/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(347221/1000000)⟩, ⟨areaIndex (0,4,7),true,(413977/1000000)⟩, ⟨areaIndex (0,3,7),true,(29689/200000)⟩,
   ⟨areaIndex (6,7,8),true,(64927/500000)⟩, ⟨areaIndex (3,6,8),true,(65237/500000)⟩, ⟨areaIndex (2,5,6),false,(471029/1000000)⟩,
   ⟨areaIndex (2,4,6),false,(280177/500000)⟩, ⟨areaIndex (0,4,6),true,(176041/1000000)⟩, ⟨areaIndex (0,3,6),true,(67769/500000)⟩,
   ⟨areaIndex (1,4,7),false,(594487/1000000)⟩, ⟨areaIndex (2,6,7),true,(31333/125000)⟩, ⟨areaIndex (1,6,7),true,(36749/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[26, 14, 10, 318, 199, 311],⟨areaIndex (2,5,7),false,(119009/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[27, 15, 11, 319, 23, 56],⟨areaIndex (3,4,7),true,(119071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,5, false⟩,[28, 16, 12, 320, 321, 21],⟨areaIndex (3,5,7),true,(204461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[29, 17, 13, 321, 8, 197],⟨areaIndex (5,6,7),false,(590569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[19, 81, 38, 316, 314, 299, 56],⟨areaIndex (7,8,9),true,(124653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[11, 302, 38, 317, 289, 18],⟨areaIndex (0,2,8),false,(611179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 300, 38, 40, 28, 315, 4],⟨areaIndex (3,4,8),true,(5649/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 301, 39, 41, 322, 176],⟨areaIndex (4,5,8),true,(20083/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[203, 305, 12, 1, 277, 34],⟨areaIndex (2,3,8),false,(62057/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[274, 61, 310, 6, 69, 25, 336],⟨areaIndex (1,2,7),true,(131193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[6, 13, 304, 48, 319, 65, 8],⟨areaIndex (3,4,8),true,(35469/250000)⟩⟩, .support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [71, 2] ⟨areaIndex (1,2,8),true,(266387/1000000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(266387/1000000)⟩, ⟨areaIndex (3,4,8),true,(35469/250000)⟩, ⟨areaIndex (1,2,7),true,(131193/500000)⟩,
   ⟨areaIndex (2,3,8),false,(62057/125000)⟩, ⟨areaIndex (4,5,8),true,(20083/200000)⟩, ⟨areaIndex (3,4,8),true,(5649/40000)⟩,
   ⟨areaIndex (0,2,8),false,(611179/1000000)⟩, ⟨areaIndex (7,8,9),true,(124653/1000000)⟩, ⟨areaIndex (5,6,7),false,(590569/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(204461/1000000)⟩, ⟨areaIndex (3,4,7),true,(119071/1000000)⟩, ⟨areaIndex (2,5,7),false,(119009/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 65,[344, 26],⟨areaIndex (0,2,3),true,(141671/200000)⟩⟩, .regular ⟨.polynomial 66,[25, 310],⟨areaIndex (0,2,4),true,(349899/500000)⟩⟩,
   .regular ⟨.polynomial 67,[361, 22, 51],⟨areaIndex (0,1,3),true,(401103/1000000)⟩⟩, .regular ⟨.polynomial 0,[362, 22, 338],⟨areaIndex (0,1,4),true,(362041/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[363, 348, 27],⟨areaIndex (0,1,7),true,(83249/250000)⟩⟩, .regular ⟨.polynomial 69,[364, 29, 337],⟨areaIndex (0,1,8),true,(71487/250000)⟩⟩,
   .regular ⟨.polynomial 1,[303, 359, 26],⟨areaIndex (2,3,6),false,(613519/1000000)⟩⟩, .regular ⟨.polynomial 2,[360, 351, 29],⟨areaIndex (0,2,7),true,(54583/125000)⟩⟩,
   .regular ⟨.polynomial 70,[356, 56, 9],⟨areaIndex (0,3,4),true,(385333/1000000)⟩⟩, .regular ⟨.polynomial 3,[60, 38, 315],⟨areaIndex (0,5,7),true,(60361/125000)⟩⟩,
   .regular ⟨.polynomial 72,[12, 347, 340],⟨areaIndex (1,2,3),true,(224193/500000)⟩⟩, .regular ⟨.polynomial 73,[11, 345, 335],⟨areaIndex (1,2,4),true,(452387/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(452387/1000000)⟩, ⟨areaIndex (1,2,3),true,(224193/500000)⟩, ⟨areaIndex (0,5,7),true,(60361/125000)⟩,
   ⟨areaIndex (0,3,4),true,(385333/1000000)⟩, ⟨areaIndex (0,2,7),true,(54583/125000)⟩, ⟨areaIndex (2,3,6),false,(613519/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(71487/250000)⟩, ⟨areaIndex (0,1,7),true,(83249/250000)⟩, ⟨areaIndex (0,1,4),true,(362041/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(401103/1000000)⟩, ⟨areaIndex (0,2,4),true,(349899/500000)⟩, ⟨areaIndex (0,2,3),true,(141671/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 74,[346, 42, 320],⟨areaIndex (1,4,7),true,(20227/50000)⟩⟩, .regular ⟨.polynomial 94,[343, 66, 23],⟨areaIndex (2,3,4),true,(183057/500000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 30, 323],⟨areaIndex (3,4,6),true,(7307/20000)⟩⟩, .regular ⟨.polynomial 77,[62, 31, 65],⟨areaIndex (3,5,6),true,(462051/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[322, 320, 23],⟨areaIndex (5,7,9),true,(310653/1000000)⟩⟩, .regular ⟨.polynomial 80,[376, 46, 11, 361, 316],⟨areaIndex (0,6,8),true,(99991/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 362, 371, 32, 312],⟨areaIndex (0,3,6),true,(135881/1000000)⟩⟩, .regular ⟨.polynomial 8,[17, 363, 372, 32, 313],⟨areaIndex (0,4,6),true,(35327/200000)⟩⟩,
   .regular ⟨.polynomial 81,[382, 355, 379, 8, 321],⟨areaIndex (1,2,6),true,(107343/1000000)⟩⟩, .regular ⟨.polynomial 11,[381, 355, 15, 357, 322],⟨areaIndex (1,5,8),true,(218789/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[381, 52, 17, 354, 34],⟨areaIndex (1,6,7),true,(147723/1000000)⟩⟩, .regular ⟨.polynomial 12,[385, 351, 22, 362, 311],⟨areaIndex (0,2,9),true,(53693/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(53693/500000)⟩, ⟨areaIndex (1,6,7),true,(147723/1000000)⟩, ⟨areaIndex (1,5,8),true,(218789/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(107343/1000000)⟩, ⟨areaIndex (0,4,6),true,(35327/200000)⟩, ⟨areaIndex (0,3,6),true,(135881/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(99991/1000000)⟩, ⟨areaIndex (5,7,9),true,(310653/1000000)⟩, ⟨areaIndex (3,5,6),true,(462051/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(7307/20000)⟩, ⟨areaIndex (2,3,4),true,(183057/500000)⟩, ⟨areaIndex (1,4,7),true,(20227/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 13,[22, 346, 0, 77, 318],⟨areaIndex (2,4,9),true,(139191/1000000)⟩⟩, .regular ⟨.polynomial 15,[22, 355, 24, 362, 313],⟨areaIndex (0,3,7),true,(148673/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[12, 52, 356, 11, 19],⟨areaIndex (3,4,7),true,(120131/1000000)⟩⟩, .regular ⟨.polynomial 28,[334, 26, 349, 18, 2, 1, 317],⟨areaIndex (2,4,7),true,(155509/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[381, 15, 372, 16, 20, 363, 329],⟨areaIndex (2,6,7),true,(50921/200000)⟩⟩, .regular ⟨.polynomial 86,[19, 363, 335, 25, 58, 365, 50],⟨areaIndex (0,5,8),true,(112859/500000)⟩⟩,
   .regular ⟨.polynomial 87,[14, 364, 46, 366, 77, 365, 315],⟨areaIndex (5,6,8),true,(77/500)⟩⟩, .regular ⟨.polynomial 35,[30, 363, 64, 390, 379, 10, 37],⟨areaIndex (1,3,6),true,(174227/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[29, 356, 380, 20, 26, 18, 328],⟨areaIndex (1,3,8),true,(5373/25000)⟩⟩, .regular ⟨.polynomial 97,[29, 339, 367, 23, 27, 214, 215],⟨areaIndex (0,4,8),true,(30443/200000)⟩⟩,
   .regular ⟨.polynomial 88,[33, 340, 364, 4, 8, 80, 328],⟨areaIndex (3,5,8),true,(182187/1000000)⟩⟩, .regular ⟨.polynomial 39,[34, 339, 363, 5, 11, 0, 325],⟨areaIndex (2,5,8),true,(27043/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(27043/200000)⟩, ⟨areaIndex (3,5,8),true,(182187/1000000)⟩, ⟨areaIndex (0,4,8),true,(30443/200000)⟩,
   ⟨areaIndex (1,3,8),true,(5373/25000)⟩, ⟨areaIndex (1,3,6),true,(174227/1000000)⟩, ⟨areaIndex (5,6,8),true,(77/500)⟩,
   ⟨areaIndex (0,5,8),true,(112859/500000)⟩, ⟨areaIndex (2,6,7),true,(50921/200000)⟩, ⟨areaIndex (2,4,7),true,(155509/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(120131/1000000)⟩, ⟨areaIndex (0,3,7),true,(148673/1000000)⟩, ⟨areaIndex (2,4,9),true,(139191/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[398, 52, 25, 18, 35, 368, 338],⟨areaIndex (2,6,8),true,(44139/200000)⟩⟩, .regular ⟨.polynomial 89,[36, 44, 365, 66, 13, 351, 327],⟨areaIndex (2,7,8),true,(18087/125000)⟩⟩,
   .regular ⟨.polynomial 101,[24, 344, 359, 0, 365, 352, 249],⟨areaIndex (4,7,8),true,(46809/500000)⟩⟩, .regular ⟨.polynomial 98,[342, 35, 335],⟨areaIndex (1,2,4),false,(96577/125000)⟩⟩,
   .regular ⟨.polynomial 44,[399, 21, 8],⟨areaIndex (0,1,3),true,(100777/250000)⟩⟩, .regular ⟨.polynomial 45,[400, 21, 376],⟨areaIndex (0,1,4),true,(72527/200000)⟩⟩,
   .regular ⟨.polynomial 46,[401, 386, 19],⟨areaIndex (0,1,7),true,(333723/1000000)⟩⟩, .regular ⟨.polynomial 90,[402, 25, 375],⟨areaIndex (0,1,8),true,(285991/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[341, 397, 25],⟨areaIndex (2,3,6),false,(76647/125000)⟩⟩, .regular ⟨.polynomial 102,[37, 35, 56],⟨areaIndex (0,2,5),true,(324507/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[399, 390, 17],⟨areaIndex (0,2,7),true,(88121/200000)⟩⟩, .regular ⟨.polynomial 92,[395, 13, 48],⟨areaIndex (0,3,4),true,(387091/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(387091/1000000)⟩, ⟨areaIndex (0,2,7),true,(88121/200000)⟩, ⟨areaIndex (0,2,5),true,(324507/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(76647/125000)⟩, ⟨areaIndex (0,1,8),true,(285991/1000000)⟩, ⟨areaIndex (0,1,7),true,(333723/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(72527/200000)⟩, ⟨areaIndex (0,1,3),true,(100777/250000)⟩, ⟨areaIndex (1,2,4),false,(96577/125000)⟩,
   ⟨areaIndex (4,7,8),true,(46809/500000)⟩, ⟨areaIndex (2,7,8),true,(18087/125000)⟩, ⟨areaIndex (2,6,8),true,(44139/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 54,[378, 20, 21],⟨areaIndex (2,3,4),true,(1152/3125)⟩⟩, .regular ⟨.polynomial 55,[379, 11, 363],⟨areaIndex (2,3,8),true,(41337/125000)⟩⟩,
   .regular ⟨.polynomial 93,[14, 12, 356],⟨areaIndex (2,5,7),true,(372911/1000000)⟩⟩, .regular ⟨.polynomial 99,[16, 67, 20],⟨areaIndex (3,5,6),true,(466661/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[361, 13, 67],⟨areaIndex (4,6,7),true,(39559/125000)⟩⟩, .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [10, 65] ⟨areaIndex (1,7,8),true,(55113/250000)⟩,
   .support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [10, 353] ⟨areaIndex (0,7,8),true,(33599/200000)⟩, .regular ⟨.polynomial 61,[44],⟨areaIndex (1,2,5),true,(224193/500000)⟩⟩,
   .regular ⟨.polynomial 63,[7],⟨areaIndex (2,4,5),false,(1973/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[358, 392, 37, 416, 31, 394, 30],⟨areaIndex (3,6,7),true,(109297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,2, true⟩,[357, 35, 402, 417, 420, 352],⟨areaIndex (0,2,6),false,(231469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,8, true⟩,[358, 36, 403, 418, 15, 4],⟨areaIndex (0,6,8),true,(100031/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(100031/1000000)⟩, ⟨areaIndex (0,2,6),false,(231469/1000000)⟩, ⟨areaIndex (3,6,7),true,(109297/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(1973/3125)⟩, ⟨areaIndex (1,2,5),true,(224193/500000)⟩, ⟨areaIndex (0,7,8),true,(33599/200000)⟩,
   ⟨areaIndex (1,7,8),true,(55113/250000)⟩, ⟨areaIndex (4,6,7),true,(39559/125000)⟩, ⟨areaIndex (3,5,6),true,(466661/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(372911/1000000)⟩, ⟨areaIndex (2,3,8),true,(41337/125000)⟩, ⟨areaIndex (2,3,4),true,(1152/3125)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[72, 392, 0, 419, 17, 6],⟨areaIndex (1,6,7),true,(14843/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[73, 393, 1, 420, 14, 63, 23],⟨areaIndex (2,6,7),true,(257857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[359, 392, 36, 15, 20, 22, 347],⟨areaIndex (1,4,7),false,(592867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[357, 1, 407, 416, 62, 37],⟨areaIndex (0,3,6),true,(135917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[358, 2, 408, 417, 360, 36],⟨areaIndex (2,4,6),false,(280061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[359, 3, 409, 418, 360, 14],⟨areaIndex (2,5,6),false,(470663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[360, 4, 410, 419, 414, 16, 380],⟨areaIndex (3,6,8),true,(16337/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[359, 68, 33, 415, 411, 9, 14],⟨areaIndex (6,7,8),true,(6519/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[356, 398, 405, 70, 27, 67],⟨areaIndex (0,3,7),true,(74471/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[357, 399, 406, 71, 27, 67, 21],⟨areaIndex (0,4,7),true,(417063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[252, 376, 16, 48, 370, 369],⟨areaIndex (0,1,8),false,(346981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[26, 13, 9, 401, 282, 394],⟨areaIndex (2,5,7),false,(593661/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(593661/1000000)⟩, ⟨areaIndex (0,1,8),false,(346981/1000000)⟩, ⟨areaIndex (0,4,7),true,(417063/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(74471/500000)⟩, ⟨areaIndex (6,7,8),true,(6519/50000)⟩, ⟨areaIndex (3,6,8),true,(16337/125000)⟩,
   ⟨areaIndex (2,5,6),false,(470663/1000000)⟩, ⟨areaIndex (2,4,6),false,(280061/500000)⟩, ⟨areaIndex (0,3,6),true,(135917/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(592867/1000000)⟩, ⟨areaIndex (2,6,7),true,(257857/1000000)⟩, ⟨areaIndex (1,6,7),true,(14843/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[27, 14, 10, 402, 23, 57],⟨areaIndex (3,4,7),true,(121121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,5, false⟩,[28, 15, 11, 403, 404, 21],⟨areaIndex (3,5,7),true,(41277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[29, 16, 12, 404, 8, 280],⟨areaIndex (5,6,7),false,(73753/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[18, 79, 39, 399, 397, 382, 58],⟨areaIndex (7,8,9),true,(6253/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[11, 385, 39, 400, 372, 17],⟨areaIndex (0,2,8),false,(610467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 383, 39, 41, 28, 398, 4],⟨areaIndex (3,4,8),true,(28517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 384, 40, 42, 405, 259],⟨areaIndex (4,5,8),true,(100903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[286, 388, 12, 1, 360, 34],⟨areaIndex (2,3,8),false,(2481/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[357, 63, 393, 6, 69, 24, 419],⟨areaIndex (1,2,7),true,(27059/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[6, 13, 387, 50, 402, 66, 8],⟨areaIndex (3,4,8),true,(143267/1000000)⟩⟩,
   .support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [71, 2] ⟨areaIndex (1,2,8),true,(13799/50000)⟩, .regular ⟨.polynomial 65,[427, 25],⟨areaIndex (0,2,3),true,(709147/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(709147/1000000)⟩, ⟨areaIndex (1,2,8),true,(13799/50000)⟩, ⟨areaIndex (3,4,8),true,(143267/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(27059/100000)⟩, ⟨areaIndex (2,3,8),false,(2481/5000)⟩, ⟨areaIndex (4,5,8),true,(100903/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(28517/200000)⟩, ⟨areaIndex (0,2,8),false,(610467/1000000)⟩, ⟨areaIndex (7,8,9),true,(6253/50000)⟩,
   ⟨areaIndex (5,6,7),false,(73753/125000)⟩, ⟨areaIndex (3,5,7),true,(41277/200000)⟩, ⟨areaIndex (3,4,7),true,(121121/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 66,[24, 393],⟨areaIndex (0,2,4),true,(699881/1000000)⟩⟩, .regular ⟨.polynomial 67,[444, 21, 53],⟨areaIndex (0,1,3),true,(50393/125000)⟩⟩,
   .regular ⟨.polynomial 68,[445, 430, 25],⟨areaIndex (0,1,7),true,(33443/100000)⟩⟩, .regular ⟨.polynomial 69,[446, 27, 419],⟨areaIndex (0,1,8),true,(286031/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[385, 441, 24],⟨areaIndex (2,3,6),false,(30657/50000)⟩⟩, .regular ⟨.polynomial 2,[442, 433, 27],⟨areaIndex (0,2,7),true,(443857/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[438, 56, 8],⟨areaIndex (0,3,4),true,(194241/500000)⟩⟩, .regular ⟨.polynomial 3,[61, 36, 397],⟨areaIndex (0,5,7),true,(486713/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 429, 422],⟨areaIndex (1,2,3),true,(45659/100000)⟩⟩, .regular ⟨.polynomial 73,[10, 427, 417],⟨areaIndex (1,2,4),true,(23099/50000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 428, 12],⟨areaIndex (1,3,4),true,(451187/1000000)⟩⟩, .regular ⟨.polynomial 74,[429, 41, 56],⟨areaIndex (1,4,7),true,(40707/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(40707/100000)⟩, ⟨areaIndex (1,3,4),true,(451187/1000000)⟩, ⟨areaIndex (1,2,4),true,(23099/50000)⟩,
   ⟨areaIndex (1,2,3),true,(45659/100000)⟩, ⟨areaIndex (0,5,7),true,(486713/1000000)⟩, ⟨areaIndex (0,3,4),true,(194241/500000)⟩,
   ⟨areaIndex (0,2,7),true,(443857/1000000)⟩, ⟨areaIndex (2,3,6),false,(30657/50000)⟩, ⟨areaIndex (0,1,8),true,(286031/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(33443/100000)⟩, ⟨areaIndex (0,1,3),true,(50393/125000)⟩, ⟨areaIndex (0,2,4),true,(699881/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 94,[426, 68, 23],⟨areaIndex (2,3,4),true,(36963/100000)⟩⟩, .regular ⟨.polynomial 76,[15, 30, 406],⟨areaIndex (3,4,6),true,(366963/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[63, 31, 67],⟨areaIndex (3,5,6),true,(466883/1000000)⟩⟩, .regular ⟨.polynomial 79,[405, 403, 23],⟨areaIndex (5,7,9),true,(15553/50000)⟩⟩,
   .regular ⟨.polynomial 80,[459, 45, 12, 444, 399],⟨areaIndex (0,6,8),true,(2501/25000)⟩⟩, .regular ⟨.polynomial 7,[17, 445, 454, 32, 395],⟨areaIndex (0,3,6),true,(27217/200000)⟩⟩,
   .regular ⟨.polynomial 8,[17, 446, 455, 32, 396],⟨areaIndex (0,4,6),true,(88569/500000)⟩⟩, .regular ⟨.polynomial 81,[465, 438, 462, 9, 404],⟨areaIndex (1,2,6),true,(109231/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[463, 50, 17, 436, 33],⟨areaIndex (1,6,7),true,(74361/500000)⟩⟩, .regular ⟨.polynomial 12,[467, 433, 21, 444, 393],⟨areaIndex (0,2,9),true,(26873/250000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 428, 0, 78, 400],⟨areaIndex (2,4,9),true,(279/2000)⟩⟩, .regular ⟨.polynomial 15,[21, 437, 23, 444, 395],⟨areaIndex (0,3,7),true,(149053/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(149053/1000000)⟩, ⟨areaIndex (2,4,9),true,(279/2000)⟩, ⟨areaIndex (0,2,9),true,(26873/250000)⟩,
   ⟨areaIndex (1,6,7),true,(74361/500000)⟩, ⟨areaIndex (1,2,6),true,(109231/1000000)⟩, ⟨areaIndex (0,4,6),true,(88569/500000)⟩,
   ⟨areaIndex (0,3,6),true,(27217/200000)⟩, ⟨areaIndex (0,6,8),true,(2501/25000)⟩, ⟨areaIndex (5,7,9),true,(15553/50000)⟩,
   ⟨areaIndex (3,5,6),true,(466883/1000000)⟩, ⟨areaIndex (3,4,6),true,(366963/1000000)⟩, ⟨areaIndex (2,3,4),true,(36963/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 96,[11, 50, 438, 10, 19],⟨areaIndex (3,4,7),true,(121549/1000000)⟩⟩, .regular ⟨.polynomial 28,[416, 25, 431, 18, 2, 1, 399],⟨areaIndex (2,4,7),true,(1561/10000)⟩⟩,
   .regular ⟨.polynomial 85,[463, 14, 454, 16, 20, 445, 411],⟨areaIndex (2,6,7),true,(258407/1000000)⟩⟩, .regular ⟨.polynomial 86,[19, 445, 417, 69, 56, 447, 48],⟨areaIndex (0,5,8),true,(113553/500000)⟩⟩,
   .regular ⟨.polynomial 87,[13, 446, 45, 448, 77, 447, 397],⟨areaIndex (5,6,8),true,(19377/125000)⟩⟩, .regular ⟨.polynomial 35,[29, 445, 63, 472, 461, 9, 36],⟨areaIndex (1,3,6),true,(43763/250000)⟩⟩,
   .regular ⟨.polynomial 103,[441, 26, 461, 31, 68, 448, 410],⟨areaIndex (1,5,8),true,(110851/500000)⟩⟩, .regular ⟨.polynomial 100,[29, 439, 463, 21, 27, 18, 411],⟨areaIndex (1,3,8),true,(217393/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[74, 422, 450, 24, 28, 297, 298],⟨areaIndex (0,4,8),true,(19091/125000)⟩⟩, .regular ⟨.polynomial 88,[33, 423, 447, 5, 9, 81, 411],⟨areaIndex (3,5,8),true,(3657/20000)⟩⟩,
   .regular ⟨.polynomial 39,[34, 422, 446, 6, 12, 0, 408],⟨areaIndex (2,5,8),true,(33897/250000)⟩⟩, .regular ⟨.polynomial 42,[481, 52, 26, 18, 35, 451, 421],⟨areaIndex (2,6,8),true,(111189/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(111189/500000)⟩, ⟨areaIndex (2,5,8),true,(33897/250000)⟩, ⟨areaIndex (3,5,8),true,(3657/20000)⟩,
   ⟨areaIndex (0,4,8),true,(19091/125000)⟩, ⟨areaIndex (1,3,8),true,(217393/1000000)⟩, ⟨areaIndex (1,5,8),true,(110851/500000)⟩,
   ⟨areaIndex (1,3,6),true,(43763/250000)⟩, ⟨areaIndex (5,6,8),true,(19377/125000)⟩, ⟨areaIndex (0,5,8),true,(113553/500000)⟩,
   ⟨areaIndex (2,6,7),true,(258407/1000000)⟩, ⟨areaIndex (2,4,7),true,(1561/10000)⟩, ⟨areaIndex (3,4,7),true,(121549/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 89,[36, 44, 448, 65, 14, 434, 410],⟨areaIndex (2,7,8),true,(145217/1000000)⟩⟩, .regular ⟨.polynomial 104,[26, 427, 442, 67, 457, 435, 405],⟨areaIndex (4,7,8),true,(47099/500000)⟩⟩,
   .regular ⟨.polynomial 98,[425, 80, 418],⟨areaIndex (1,2,4),false,(386011/500000)⟩⟩, .regular ⟨.polynomial 44,[482, 21, 9],⟨areaIndex (0,1,3),true,(404137/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[483, 21, 459],⟨areaIndex (0,1,4),true,(181569/500000)⟩⟩, .regular ⟨.polynomial 46,[484, 469, 20],⟨areaIndex (0,1,7),true,(167361/500000)⟩⟩,
   .regular ⟨.polynomial 90,[485, 25, 458],⟨areaIndex (0,1,8),true,(7151/25000)⟩⟩, .regular ⟨.polynomial 91,[424, 480, 25],⟨areaIndex (2,3,6),false,(153243/250000)⟩⟩,
   .regular ⟨.polynomial 102,[38, 36, 56],⟨areaIndex (0,2,5),true,(336909/1000000)⟩⟩, .regular ⟨.polynomial 48,[482, 473, 18],⟨areaIndex (0,2,7),true,(444407/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[478, 13, 48],⟨areaIndex (0,3,4),true,(77799/200000)⟩⟩, .regular ⟨.polynomial 54,[461, 21, 22],⟨areaIndex (2,3,4),true,(370649/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(370649/1000000)⟩, ⟨areaIndex (0,3,4),true,(77799/200000)⟩, ⟨areaIndex (0,2,7),true,(444407/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(336909/1000000)⟩, ⟨areaIndex (2,3,6),false,(153243/250000)⟩, ⟨areaIndex (0,1,8),true,(7151/25000)⟩,
   ⟨areaIndex (0,1,7),true,(167361/500000)⟩, ⟨areaIndex (0,1,4),true,(181569/500000)⟩, ⟨areaIndex (0,1,3),true,(404137/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(386011/500000)⟩, ⟨areaIndex (4,7,8),true,(47099/500000)⟩, ⟨areaIndex (2,7,8),true,(145217/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 55,[462, 11, 446],⟨areaIndex (2,3,8),true,(331217/1000000)⟩⟩, .regular ⟨.polynomial 93,[14, 12, 439],⟨areaIndex (2,5,7),true,(74761/200000)⟩⟩,
   .regular ⟨.polynomial 99,[16, 67, 21],⟨areaIndex (3,5,6),true,(234281/500000)⟩⟩, .regular ⟨.polynomial 57,[444, 13, 67],⟨areaIndex (4,6,7),true,(158789/500000)⟩⟩,
   .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [10, 65] ⟨areaIndex (1,7,8),true,(221191/1000000)⟩, .support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [10, 436] ⟨areaIndex (0,7,8),true,(21003/125000)⟩,
   .regular ⟨.polynomial 61,[45],⟨areaIndex (1,2,5),true,(45659/100000)⟩⟩, .regular ⟨.polynomial 63,[7],⟨areaIndex (2,4,5),false,(629351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[441, 475, 37, 499, 32, 477, 31],⟨areaIndex (3,6,7),true,(109651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,2, true⟩,[440, 36, 485, 500, 503, 435],⟨areaIndex (0,2,6),false,(230081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,8, true⟩,[441, 37, 486, 501, 15, 4],⟨areaIndex (0,6,8),true,(6253/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[72, 475, 0, 502, 17, 6],⟨areaIndex (1,6,7),true,(148999/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(148999/1000000)⟩, ⟨areaIndex (0,6,8),true,(6253/62500)⟩, ⟨areaIndex (0,2,6),false,(230081/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(109651/1000000)⟩, ⟨areaIndex (2,4,5),false,(629351/1000000)⟩, ⟨areaIndex (1,2,5),true,(45659/100000)⟩,
   ⟨areaIndex (0,7,8),true,(21003/125000)⟩, ⟨areaIndex (1,7,8),true,(221191/1000000)⟩, ⟨areaIndex (4,6,7),true,(158789/500000)⟩,
   ⟨areaIndex (3,5,6),true,(234281/500000)⟩, ⟨areaIndex (2,5,7),true,(74761/200000)⟩, ⟨areaIndex (2,3,8),true,(331217/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[73, 476, 1, 503, 14, 63, 23],⟨areaIndex (2,6,7),true,(261557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[442, 475, 37, 15, 20, 22, 430],⟨areaIndex (1,4,7),false,(9252/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[440, 1, 490, 499, 62, 38],⟨areaIndex (0,3,6),true,(136103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[441, 2, 491, 500, 443, 37],⟨areaIndex (2,4,6),false,(140007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[442, 3, 492, 501, 443, 14],⟨areaIndex (2,5,6),false,(470521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[443, 4, 493, 502, 497, 16, 463],⟨areaIndex (3,6,8),true,(130779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[442, 68, 33, 498, 494, 9, 14],⟨areaIndex (6,7,8),true,(65323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[439, 481, 488, 70, 27, 67],⟨areaIndex (0,3,7),true,(74593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[440, 482, 489, 71, 27, 67, 21],⟨areaIndex (0,4,7),true,(83669/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[335, 459, 16, 38, 453, 452],⟨areaIndex (0,1,8),false,(43361/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[26, 13, 9, 484, 365, 477],⟨areaIndex (2,5,7),false,(593033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[27, 14, 10, 485, 23, 57],⟨areaIndex (3,4,7),true,(60989/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(60989/500000)⟩, ⟨areaIndex (2,5,7),false,(593033/1000000)⟩, ⟨areaIndex (0,1,8),false,(43361/125000)⟩,
   ⟨areaIndex (0,4,7),true,(83669/200000)⟩, ⟨areaIndex (0,3,7),true,(74593/500000)⟩, ⟨areaIndex (6,7,8),true,(65323/500000)⟩,
   ⟨areaIndex (3,6,8),true,(130779/1000000)⟩, ⟨areaIndex (2,5,6),false,(470521/1000000)⟩, ⟨areaIndex (2,4,6),false,(140007/250000)⟩,
   ⟨areaIndex (0,3,6),true,(136103/1000000)⟩, ⟨areaIndex (1,4,7),false,(9252/15625)⟩, ⟨areaIndex (2,6,7),true,(261557/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,3,5, false⟩,[28, 15, 11, 486, 487, 21],⟨areaIndex (3,5,7),true,(207181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[29, 16, 12, 487, 8, 363],⟨areaIndex (5,6,7),false,(589779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[18, 79, 39, 482, 480, 465, 58],⟨areaIndex (7,8,9),true,(125223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[11, 468, 39, 483, 455, 17],⟨areaIndex (0,2,8),false,(122039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[5, 466, 39, 41, 487, 341],⟨areaIndex (4,5,8),true,(50557/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[368, 470, 11, 79, 442, 33],⟨areaIndex (2,3,8),false,(496077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[439, 62, 475, 5, 69, 23, 501],⟨areaIndex (1,2,7),true,(34359/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[5, 12, 469, 50, 484, 65, 7],⟨areaIndex (3,4,8),true,(17977/125000)⟩⟩,
   .support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [71, 2] ⟨areaIndex (1,2,8),true,(281073/1000000)⟩, .regular ⟨.polynomial 65,[509, 24],⟨areaIndex (0,2,3),true,(709501/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 475],⟨areaIndex (0,2,4),true,(349949/500000)⟩⟩, .regular ⟨.polynomial 67,[526, 20, 53],⟨areaIndex (0,1,3),true,(80831/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(80831/200000)⟩, ⟨areaIndex (0,2,4),true,(349949/500000)⟩, ⟨areaIndex (0,2,3),true,(709501/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(281073/1000000)⟩, ⟨areaIndex (3,4,8),true,(17977/125000)⟩, ⟨areaIndex (1,2,7),true,(34359/125000)⟩,
   ⟨areaIndex (2,3,8),false,(496077/1000000)⟩, ⟨areaIndex (4,5,8),true,(50557/500000)⟩, ⟨areaIndex (0,2,8),false,(122039/200000)⟩,
   ⟨areaIndex (7,8,9),true,(125223/1000000)⟩, ⟨areaIndex (5,6,7),false,(589779/1000000)⟩, ⟨areaIndex (3,5,7),true,(207181/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 68,[527, 512, 24],⟨areaIndex (0,1,7),true,(334999/1000000)⟩⟩, .regular ⟨.polynomial 69,[528, 26, 501],⟨areaIndex (0,1,8),true,(8939/31250)⟩⟩,
   .regular ⟨.polynomial 1,[467, 523, 23],⟨areaIndex (2,3,6),false,(306477/500000)⟩⟩, .regular ⟨.polynomial 2,[524, 515, 26],⟨areaIndex (0,2,7),true,(447557/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[520, 55, 8],⟨areaIndex (0,3,4),true,(48693/125000)⟩⟩, .regular ⟨.polynomial 3,[61, 35, 479],⟨areaIndex (0,5,7),true,(48813/100000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 511, 504],⟨areaIndex (1,2,3),true,(57609/125000)⟩⟩, .regular ⟨.polynomial 73,[10, 509, 499],⟨areaIndex (1,2,4),true,(467073/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 510, 12],⟨areaIndex (1,3,4),true,(454209/1000000)⟩⟩, .regular ⟨.polynomial 94,[507, 67, 21],⟨areaIndex (2,3,4),true,(185539/500000)⟩⟩,
   .regular ⟨.polynomial 76,[14, 28, 487],⟨areaIndex (3,4,6),true,(73519/200000)⟩⟩, .regular ⟨.polynomial 77,[61, 29, 66],⟨areaIndex (3,5,6),true,(93729/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(93729/200000)⟩, ⟨areaIndex (3,4,6),true,(73519/200000)⟩, ⟨areaIndex (2,3,4),true,(185539/500000)⟩,
   ⟨areaIndex (1,3,4),true,(454209/1000000)⟩, ⟨areaIndex (1,2,4),true,(467073/1000000)⟩, ⟨areaIndex (1,2,3),true,(57609/125000)⟩,
   ⟨areaIndex (0,5,7),true,(48813/100000)⟩, ⟨areaIndex (0,3,4),true,(48693/125000)⟩, ⟨areaIndex (0,2,7),true,(447557/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(306477/500000)⟩, ⟨areaIndex (0,1,8),true,(8939/31250)⟩, ⟨areaIndex (0,1,7),true,(334999/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 79,[486, 484, 21],⟨areaIndex (5,7,9),true,(311223/1000000)⟩⟩, .regular ⟨.polynomial 80,[540, 43, 11, 525, 480],⟨areaIndex (0,6,8),true,(2001/20000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 526, 535, 30, 476],⟨areaIndex (0,3,6),true,(6809/50000)⟩⟩, .regular ⟨.polynomial 8,[16, 527, 536, 30, 477],⟨areaIndex (0,4,6),true,(2771/15625)⟩⟩,
   .regular ⟨.polynomial 81,[546, 519, 543, 8, 485],⟨areaIndex (1,2,6),true,(55117/500000)⟩⟩, .regular ⟨.polynomial 95,[544, 48, 16, 517, 31],⟨areaIndex (1,6,7),true,(149113/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[548, 514, 20, 525, 474],⟨areaIndex (0,2,9),true,(107539/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 509, 0, 77, 481],⟨areaIndex (2,4,9),true,(17453/125000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 518, 22, 525, 476],⟨areaIndex (0,3,7),true,(37309/250000)⟩⟩, .regular ⟨.polynomial 96,[11, 48, 519, 10, 18],⟨areaIndex (3,4,7),true,(24431/200000)⟩⟩,
   .regular ⟨.polynomial 28,[497, 24, 512, 17, 2, 1, 480],⟨areaIndex (2,4,7),true,(156323/1000000)⟩⟩, .regular ⟨.polynomial 86,[17, 525, 497, 66, 53, 527, 45],⟨areaIndex (0,5,8),true,(56927/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(56927/250000)⟩, ⟨areaIndex (2,4,7),true,(156323/1000000)⟩, ⟨areaIndex (3,4,7),true,(24431/200000)⟩,
   ⟨areaIndex (0,3,7),true,(37309/250000)⟩, ⟨areaIndex (2,4,9),true,(17453/125000)⟩, ⟨areaIndex (0,2,9),true,(107539/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(149113/1000000)⟩, ⟨areaIndex (1,2,6),true,(55117/500000)⟩, ⟨areaIndex (0,4,6),true,(2771/15625)⟩,
   ⟨areaIndex (0,3,6),true,(6809/50000)⟩, ⟨areaIndex (0,6,8),true,(2001/20000)⟩, ⟨areaIndex (5,7,9),true,(311223/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 87,[12, 526, 42, 528, 74, 527, 477],⟨areaIndex (5,6,8),true,(31079/200000)⟩⟩, .regular ⟨.polynomial 35,[27, 525, 60, 552, 541, 8, 33],⟨areaIndex (1,3,6),true,(21927/125000)⟩⟩,
   .regular ⟨.polynomial 103,[521, 24, 541, 29, 65, 528, 490],⟨areaIndex (1,5,8),true,(224019/1000000)⟩⟩, .regular ⟨.polynomial 100,[27, 519, 543, 19, 25, 17, 491],⟨areaIndex (1,3,8),true,(218547/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[71, 502, 530, 22, 26, 377, 378],⟨areaIndex (0,4,8),true,(152947/1000000)⟩⟩, .regular ⟨.polynomial 88,[31, 503, 527, 5, 8, 78, 491],⟨areaIndex (3,5,8),true,(183139/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[32, 502, 526, 6, 11, 0, 488],⟨areaIndex (2,5,8),true,(135751/1000000)⟩⟩, .regular ⟨.polynomial 42,[561, 49, 24, 17, 33, 531, 501],⟨areaIndex (2,6,8),true,(223229/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[34, 41, 528, 62, 13, 514, 490],⟨areaIndex (2,7,8),true,(145429/1000000)⟩⟩, .regular ⟨.polynomial 104,[24, 507, 522, 64, 537, 515, 485],⟨areaIndex (4,7,8),true,(94551/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[505, 77, 498],⟨areaIndex (1,2,4),false,(771519/1000000)⟩⟩, .regular ⟨.polynomial 44,[562, 20, 9],⟨areaIndex (0,1,3),true,(101149/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(101149/250000)⟩, ⟨areaIndex (1,2,4),false,(771519/1000000)⟩, ⟨areaIndex (4,7,8),true,(94551/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(145429/1000000)⟩, ⟨areaIndex (2,6,8),true,(223229/1000000)⟩, ⟨areaIndex (2,5,8),true,(135751/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(183139/1000000)⟩, ⟨areaIndex (0,4,8),true,(152947/1000000)⟩, ⟨areaIndex (1,3,8),true,(218547/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(224019/1000000)⟩, ⟨areaIndex (1,3,6),true,(21927/125000)⟩, ⟨areaIndex (5,6,8),true,(31079/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 45,[563, 20, 539],⟨areaIndex (0,1,4),true,(22709/62500)⟩⟩, .regular ⟨.polynomial 46,[564, 549, 19],⟨areaIndex (0,1,7),true,(335113/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[565, 24, 538],⟨areaIndex (0,1,8),true,(5721/20000)⟩⟩, .regular ⟨.polynomial 91,[504, 560, 24],⟨areaIndex (2,3,6),false,(612877/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[36, 34, 53],⟨areaIndex (0,2,5),true,(171327/500000)⟩⟩, .regular ⟨.polynomial 92,[557, 12, 45],⟨areaIndex (0,3,4),true,(389763/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[540, 19, 20],⟨areaIndex (2,3,4),true,(185739/500000)⟩⟩, .regular ⟨.polynomial 55,[541, 10, 525],⟨areaIndex (2,3,8),true,(331429/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[13, 11, 518],⟨areaIndex (2,5,7),true,(18709/50000)⟩⟩, .regular ⟨.polynomial 99,[15, 63, 20],⟨areaIndex (3,5,6),true,(469313/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[523, 12, 63],⟨areaIndex (4,6,7),true,(318197/1000000)⟩⟩, .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [9, 61] ⟨areaIndex (1,7,8),true,(221479/1000000)⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(221479/1000000)⟩, ⟨areaIndex (4,6,7),true,(318197/1000000)⟩, ⟨areaIndex (3,5,6),true,(469313/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(18709/50000)⟩, ⟨areaIndex (2,3,8),true,(331429/1000000)⟩, ⟨areaIndex (2,3,4),true,(185739/500000)⟩,
   ⟨areaIndex (0,3,4),true,(389763/1000000)⟩, ⟨areaIndex (0,2,5),true,(171327/500000)⟩, ⟨areaIndex (2,3,6),false,(612877/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(5721/20000)⟩, ⟨areaIndex (0,1,7),true,(335113/1000000)⟩, ⟨areaIndex (0,1,4),true,(22709/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [9, 515] ⟨areaIndex (0,7,8),true,(16803/100000)⟩, .regular ⟨.polynomial 61,[42],⟨areaIndex (1,2,5),true,(57609/125000)⟩⟩,
   .regular ⟨.polynomial 63,[7],⟨areaIndex (2,4,5),false,(314261/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[520, 554, 35, 578, 30, 556, 29],⟨areaIndex (3,6,7),true,(54903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,0,2, true⟩,[519, 34, 564, 579, 582, 514],⟨areaIndex (0,2,6),false,(114769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,8, true⟩,[520, 35, 565, 580, 14, 4],⟨areaIndex (0,6,8),true,(25013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[68, 554, 0, 581, 16, 6],⟨areaIndex (1,6,7),true,(149221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[69, 555, 1, 582, 51, 60, 22],⟨areaIndex (2,6,7),true,(263763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[521, 554, 35, 52, 19, 21, 509],⟨areaIndex (1,4,7),false,(295769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[519, 1, 569, 578, 59, 36],⟨areaIndex (0,3,6),true,(34047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[520, 2, 570, 579, 522, 35],⟨areaIndex (2,4,6),false,(559993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[521, 3, 571, 580, 522, 14],⟨areaIndex (2,5,6),false,(235231/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,6),false,(235231/500000)⟩, ⟨areaIndex (2,4,6),false,(559993/1000000)⟩, ⟨areaIndex (0,3,6),true,(34047/250000)⟩,
   ⟨areaIndex (1,4,7),false,(295769/500000)⟩, ⟨areaIndex (2,6,7),true,(263763/1000000)⟩, ⟨areaIndex (1,6,7),true,(149221/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(25013/250000)⟩, ⟨areaIndex (0,2,6),false,(114769/500000)⟩, ⟨areaIndex (3,6,7),true,(54903/500000)⟩,
   ⟨areaIndex (2,4,5),false,(314261/500000)⟩, ⟨areaIndex (1,2,5),true,(57609/125000)⟩, ⟨areaIndex (0,7,8),true,(16803/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[522, 4, 572, 581, 576, 16, 542],⟨areaIndex (3,6,8),true,(32703/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[521, 65, 32, 577, 573, 9, 14],⟨areaIndex (6,7,8),true,(65391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[518, 560, 567, 67, 26, 64],⟨areaIndex (0,3,7),true,(29859/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[519, 561, 568, 68, 26, 64, 21],⟨areaIndex (0,4,7),true,(418907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[414, 538, 16, 37, 532, 531],⟨areaIndex (0,1,8),false,(86713/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[415, 539, 17, 38, 15, 78],⟨areaIndex (2,5,8),false,(4942/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[26, 14, 10, 564, 445, 557],⟨areaIndex (2,5,7),false,(118551/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[27, 15, 11, 565, 24, 56],⟨areaIndex (3,4,7),true,(24467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,5, false⟩,[28, 16, 12, 566, 567, 22],⟨areaIndex (3,5,7),true,(1297/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[29, 17, 13, 567, 9, 443],⟨areaIndex (5,6,7),false,(589671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[19, 77, 39, 562, 560, 545, 57],⟨areaIndex (7,8,9),true,(125289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[12, 548, 39, 563, 535, 18],⟨areaIndex (0,2,8),false,(610089/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(610089/1000000)⟩, ⟨areaIndex (7,8,9),true,(125289/1000000)⟩, ⟨areaIndex (5,6,7),false,(589671/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(1297/6250)⟩, ⟨areaIndex (3,4,7),true,(24467/200000)⟩, ⟨areaIndex (2,5,7),false,(118551/200000)⟩,
   ⟨areaIndex (2,5,8),false,(4942/15625)⟩, ⟨areaIndex (0,1,8),false,(86713/250000)⟩, ⟨areaIndex (0,4,7),true,(418907/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(29859/200000)⟩, ⟨areaIndex (6,7,8),true,(65391/500000)⟩, ⟨areaIndex (3,6,8),true,(32703/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 8,1,3, true⟩,[13, 549, 40, 564, 65, 525, 443],⟨areaIndex (1,3,8),false,(104591/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 547, 40, 42, 568, 422],⟨areaIndex (4,5,8),true,(12651/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[449, 551, 13, 78, 523, 34],⟨areaIndex (2,3,8),false,(24801/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[520, 62, 556, 6, 68, 25, 582],⟨areaIndex (1,2,7),true,(277089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[6, 14, 550, 51, 565, 65, 8],⟨areaIndex (3,4,8),true,(72019/500000)⟩⟩, .support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [70, 2] ⟨areaIndex (1,2,8),true,(283729/1000000)⟩,
   .regular ⟨.polynomial 65,[590, 26],⟨areaIndex (0,2,3),true,(88707/125000)⟩⟩, .regular ⟨.polynomial 66,[25, 556],⟨areaIndex (0,2,4),true,(349951/500000)⟩⟩,
   .regular ⟨.polynomial 67,[607, 22, 54],⟨areaIndex (0,1,3),true,(101151/250000)⟩⟩, .regular ⟨.polynomial 68,[608, 593, 26],⟨areaIndex (0,1,7),true,(335221/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[609, 28, 582],⟨areaIndex (0,1,8),true,(71513/250000)⟩⟩, .regular ⟨.polynomial 1,[548, 604, 25],⟨areaIndex (2,3,6),false,(612869/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(612869/1000000)⟩, ⟨areaIndex (0,1,8),true,(71513/250000)⟩, ⟨areaIndex (0,1,7),true,(335221/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(101151/250000)⟩, ⟨areaIndex (0,2,4),true,(349951/500000)⟩, ⟨areaIndex (0,2,3),true,(88707/125000)⟩,
   ⟨areaIndex (1,2,8),true,(283729/1000000)⟩, ⟨areaIndex (3,4,8),true,(72019/500000)⟩, ⟨areaIndex (1,2,7),true,(277089/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(24801/50000)⟩, ⟨areaIndex (4,5,8),true,(12651/125000)⟩, ⟨areaIndex (1,3,8),false,(104591/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 2,[605, 596, 28],⟨areaIndex (0,2,7),true,(449763/1000000)⟩⟩, .regular ⟨.polynomial 70,[601, 56, 8],⟨areaIndex (0,3,4),true,(77997/200000)⟩⟩,
   .regular ⟨.polynomial 3,[62, 37, 560],⟨areaIndex (0,5,7),true,(244369/500000)⟩⟩, .regular ⟨.polynomial 72,[11, 592, 585],⟨areaIndex (1,2,3),true,(463089/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[10, 590, 580],⟨areaIndex (1,2,4),true,(469729/1000000)⟩⟩, .regular ⟨.polynomial 4,[61, 591, 12],⟨areaIndex (1,3,4),true,(91117/200000)⟩⟩,
   .regular ⟨.polynomial 94,[588, 67, 22],⟨areaIndex (2,3,4),true,(185829/500000)⟩⟩, .regular ⟨.polynomial 76,[14, 30, 568],⟨areaIndex (3,4,6),true,(7357/20000)⟩⟩,
   .regular ⟨.polynomial 77,[62, 31, 67],⟨areaIndex (3,5,6),true,(234673/500000)⟩⟩, .regular ⟨.polynomial 79,[567, 565, 22],⟨areaIndex (5,7,9),true,(311289/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 606, 615, 31, 556],⟨areaIndex (0,3,6),true,(68111/500000)⟩⟩, .regular ⟨.polynomial 8,[15, 607, 616, 31, 557],⟨areaIndex (0,4,6),true,(177433/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(177433/1000000)⟩, ⟨areaIndex (0,3,6),true,(68111/500000)⟩, ⟨areaIndex (5,7,9),true,(311289/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(234673/500000)⟩, ⟨areaIndex (3,4,6),true,(7357/20000)⟩, ⟨areaIndex (2,3,4),true,(185829/500000)⟩,
   ⟨areaIndex (1,3,4),true,(91117/200000)⟩, ⟨areaIndex (1,2,4),true,(469729/1000000)⟩, ⟨areaIndex (1,2,3),true,(463089/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(244369/500000)⟩, ⟨areaIndex (0,3,4),true,(77997/200000)⟩, ⟨areaIndex (0,2,7),true,(449763/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 81,[626, 599, 623, 7, 565],⟨areaIndex (1,2,6),true,(27689/250000)⟩⟩, .regular ⟨.polynomial 95,[624, 49, 15, 597, 32],⟨areaIndex (1,6,7),true,(29853/200000)⟩⟩,
   .regular ⟨.polynomial 12,[628, 594, 19, 605, 554],⟨areaIndex (0,2,9),true,(2689/25000)⟩⟩, .regular ⟨.polynomial 13,[19, 589, 0, 76, 561],⟨areaIndex (2,4,9),true,(139671/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 598, 21, 605, 556],⟨areaIndex (0,3,7),true,(149317/1000000)⟩⟩, .regular ⟨.polynomial 96,[10, 49, 599, 9, 17],⟨areaIndex (3,4,7),true,(15301/125000)⟩⟩,
   .regular ⟨.polynomial 28,[577, 23, 592, 16, 2, 1, 560],⟨areaIndex (2,4,7),true,(156417/1000000)⟩⟩, .regular ⟨.polynomial 86,[16, 605, 577, 66, 54, 607, 46],⟨areaIndex (0,5,8),true,(114033/500000)⟩⟩,
   .regular ⟨.polynomial 87,[11, 606, 43, 608, 74, 607, 557],⟨areaIndex (5,6,8),true,(155549/1000000)⟩⟩, .regular ⟨.polynomial 35,[26, 605, 61, 632, 621, 8, 33],⟨areaIndex (1,3,6),true,(87791/500000)⟩⟩,
   .regular ⟨.polynomial 103,[601, 23, 621, 28, 65, 608, 570],⟨areaIndex (1,5,8),true,(112573/500000)⟩⟩, .regular ⟨.polynomial 100,[26, 599, 623, 18, 24, 16, 571],⟨areaIndex (1,3,8),true,(5477/25000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(5477/25000)⟩, ⟨areaIndex (1,5,8),true,(112573/500000)⟩, ⟨areaIndex (1,3,6),true,(87791/500000)⟩,
   ⟨areaIndex (5,6,8),true,(155549/1000000)⟩, ⟨areaIndex (0,5,8),true,(114033/500000)⟩, ⟨areaIndex (2,4,7),true,(156417/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(15301/125000)⟩, ⟨areaIndex (0,3,7),true,(149317/1000000)⟩, ⟨areaIndex (2,4,9),true,(139671/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(2689/25000)⟩, ⟨areaIndex (1,6,7),true,(29853/200000)⟩, ⟨areaIndex (1,2,6),true,(27689/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 105,[47, 58, 608, 607, 479, 42, 35],⟨areaIndex (2,5,6),true,(4667/50000)⟩⟩, .regular ⟨.polynomial 97,[72, 583, 611, 22, 26, 458, 459],⟨areaIndex (0,4,8),true,(153039/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[31, 584, 608, 6, 9, 79, 572],⟨areaIndex (3,5,8),true,(183281/1000000)⟩⟩, .regular ⟨.polynomial 39,[32, 583, 607, 7, 12, 0, 569],⟨areaIndex (2,5,8),true,(33959/250000)⟩⟩,
   .regular ⟨.polynomial 42,[642, 51, 24, 58, 33, 612, 582],⟨areaIndex (2,6,8),true,(223661/1000000)⟩⟩, .regular ⟨.polynomial 89,[34, 42, 609, 64, 14, 595, 571],⟨areaIndex (2,7,8),true,(145517/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[24, 588, 603, 66, 618, 596, 566],⟨areaIndex (4,7,8),true,(94707/1000000)⟩⟩, .regular ⟨.polynomial 98,[586, 78, 579],⟨areaIndex (1,2,4),false,(771313/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[643, 21, 10],⟨areaIndex (0,1,3),true,(101201/250000)⟩⟩, .regular ⟨.polynomial 45,[644, 21, 620],⟨areaIndex (0,1,4),true,(363433/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[645, 630, 20],⟨areaIndex (0,1,7),true,(67053/200000)⟩⟩, .regular ⟨.polynomial 91,[584, 640, 24],⟨areaIndex (2,3,6),false,(122567/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,3,6),false,(122567/200000)⟩, ⟨areaIndex (0,1,7),true,(67053/200000)⟩, ⟨areaIndex (0,1,4),true,(363433/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(101201/250000)⟩, ⟨areaIndex (1,2,4),false,(771313/1000000)⟩, ⟨areaIndex (4,7,8),true,(94707/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(145517/1000000)⟩, ⟨areaIndex (2,6,8),true,(223661/1000000)⟩, ⟨areaIndex (2,5,8),true,(33959/250000)⟩,
   ⟨areaIndex (3,5,8),true,(183281/1000000)⟩, ⟨areaIndex (0,4,8),true,(153039/1000000)⟩, ⟨areaIndex (2,5,6),true,(4667/50000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 102,[35, 33, 53],⟨areaIndex (0,2,5),true,(172873/500000)⟩⟩, .regular ⟨.polynomial 92,[637, 11, 44],⟨areaIndex (0,3,4),true,(390077/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[620, 19, 20],⟨areaIndex (2,3,4),true,(14873/40000)⟩⟩, .regular ⟨.polynomial 55,[621, 9, 605],⟨areaIndex (2,3,8),true,(331517/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[12, 10, 598],⟨areaIndex (2,5,7),true,(374353/1000000)⟩⟩, .regular ⟨.polynomial 99,[14, 64, 20],⟨areaIndex (3,5,6),true,(234821/500000)⟩⟩,
   .regular ⟨.polynomial 57,[603, 11, 64],⟨areaIndex (4,6,7),true,(318489/1000000)⟩⟩, .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [8, 62] ⟨areaIndex (1,7,8),true,(27699/125000)⟩,
   .support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [45, 595] ⟨areaIndex (0,7,8),true,(168031/1000000)⟩, .regular ⟨.polynomial 61,[41],⟨areaIndex (1,2,5),true,(463089/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[7],⟨areaIndex (2,4,5),false,(25127/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[600, 634, 35, 658, 30, 636, 29],⟨areaIndex (3,6,7),true,(6867/62500)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(6867/62500)⟩, ⟨areaIndex (2,4,5),false,(25127/40000)⟩, ⟨areaIndex (1,2,5),true,(463089/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(168031/1000000)⟩, ⟨areaIndex (1,7,8),true,(27699/125000)⟩, ⟨areaIndex (4,6,7),true,(318489/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(234821/500000)⟩, ⟨areaIndex (2,5,7),true,(374353/1000000)⟩, ⟨areaIndex (2,3,8),true,(331517/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(14873/40000)⟩, ⟨areaIndex (0,3,4),true,(390077/1000000)⟩, ⟨areaIndex (0,2,5),true,(172873/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,0,8, true⟩,[599, 34, 644, 659, 49, 3],⟨areaIndex (0,6,8),true,(100053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[68, 633, 0, 660, 14, 5],⟨areaIndex (1,6,7),true,(149307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[69, 634, 1, 661, 49, 58, 20],⟨areaIndex (2,6,7),true,(132523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[600, 633, 34, 50, 17, 19, 588],⟨areaIndex (1,4,7),false,(295593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,2, true⟩,[598, 1, 648, 657, 598],⟨areaIndex (0,2,6),false,(114183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[599, 2, 649, 658, 58, 36],⟨areaIndex (0,3,6),true,(68113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[600, 3, 650, 659, 602, 35],⟨areaIndex (2,4,6),false,(279989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[601, 4, 651, 660, 602, 14],⟨areaIndex (2,5,6),false,(235217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[602, 5, 652, 661, 656, 16, 622],⟨areaIndex (3,6,8),true,(65413/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[601, 64, 31, 657, 653, 9, 14],⟨areaIndex (6,7,8),true,(32711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[598, 640, 647, 66, 25, 63],⟨areaIndex (0,3,7),true,(4667/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[599, 641, 648, 67, 25, 63, 21],⟨areaIndex (0,4,7),true,(419159/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(419159/1000000)⟩, ⟨areaIndex (0,3,7),true,(4667/31250)⟩, ⟨areaIndex (6,7,8),true,(32711/250000)⟩,
   ⟨areaIndex (3,6,8),true,(65413/500000)⟩, ⟨areaIndex (2,5,6),false,(235217/500000)⟩, ⟨areaIndex (2,4,6),false,(279989/500000)⟩,
   ⟨areaIndex (0,3,6),true,(68113/500000)⟩, ⟨areaIndex (0,2,6),false,(114183/500000)⟩, ⟨areaIndex (1,4,7),false,(295593/500000)⟩,
   ⟨areaIndex (2,6,7),true,(132523/500000)⟩, ⟨areaIndex (1,6,7),true,(149307/1000000)⟩, ⟨areaIndex (0,6,8),true,(100053/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[494, 618, 16, 37, 612, 611],⟨areaIndex (0,1,8),false,(346837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[495, 619, 17, 38, 15, 78],⟨areaIndex (2,5,8),false,(157893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[26, 14, 11, 644, 525, 37],⟨areaIndex (2,5,7),false,(74073/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[27, 15, 12, 645, 24, 55],⟨areaIndex (3,4,7),true,(24497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,5, false⟩,[28, 16, 13, 646, 647, 22],⟨areaIndex (3,5,7),true,(103833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[29, 17, 14, 647, 9, 523],⟨areaIndex (5,6,7),false,(73703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[19, 76, 38, 642, 640, 625, 56],⟨areaIndex (7,8,9),true,(125317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[12, 628, 38, 643, 615, 14],⟨areaIndex (0,2,8),false,(19059/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,1,3, true⟩,[13, 629, 39, 644, 64, 605, 523],⟨areaIndex (1,3,8),false,(417989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 627, 39, 41, 648, 502],⟨areaIndex (4,5,8),true,(101261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[529, 631, 13, 77, 603, 34],⟨areaIndex (2,3,8),false,(99199/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[600, 61, 636, 6, 67, 25, 662],⟨areaIndex (1,2,7),true,(69557/250000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(69557/250000)⟩, ⟨areaIndex (2,3,8),false,(99199/200000)⟩, ⟨areaIndex (4,5,8),true,(101261/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(417989/1000000)⟩, ⟨areaIndex (0,2,8),false,(19059/31250)⟩, ⟨areaIndex (7,8,9),true,(125317/1000000)⟩,
   ⟨areaIndex (5,6,7),false,(73703/125000)⟩, ⟨areaIndex (3,5,7),true,(103833/500000)⟩, ⟨areaIndex (3,4,7),true,(24497/200000)⟩,
   ⟨areaIndex (2,5,7),false,(74073/125000)⟩, ⟨areaIndex (2,5,8),false,(157893/500000)⟩, ⟨areaIndex (0,1,8),false,(346837/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[6, 14, 630, 51, 645, 64, 8],⟨areaIndex (3,4,8),true,(144129/1000000)⟩⟩, .support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [69, 2] ⟨areaIndex (1,2,8),true,(285103/1000000)⟩,
   .regular ⟨.polynomial 65,[670, 26],⟨areaIndex (0,2,3),true,(354861/500000)⟩⟩, .regular ⟨.polynomial 66,[26, 636],⟨areaIndex (0,2,4),true,(699903/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[687, 22, 54],⟨areaIndex (0,1,3),true,(50601/125000)⟩⟩, .regular ⟨.polynomial 68,[688, 673, 27],⟨areaIndex (0,1,7),true,(335307/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[689, 29, 662],⟨areaIndex (0,1,8),true,(286053/1000000)⟩⟩, .regular ⟨.polynomial 1,[628, 684, 25],⟨areaIndex (2,3,6),false,(612831/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[685, 676, 29],⟨areaIndex (0,2,7),true,(225523/500000)⟩⟩, .regular ⟨.polynomial 70,[681, 55, 8],⟨areaIndex (0,3,4),true,(48771/125000)⟩⟩,
   .regular ⟨.polynomial 3,[62, 37, 640],⟨areaIndex (0,5,7),true,(489097/1000000)⟩⟩, .regular ⟨.polynomial 72,[11, 672, 665],⟨areaIndex (1,2,3),true,(116057/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(116057/250000)⟩, ⟨areaIndex (0,5,7),true,(489097/1000000)⟩, ⟨areaIndex (0,3,4),true,(48771/125000)⟩,
   ⟨areaIndex (0,2,7),true,(225523/500000)⟩, ⟨areaIndex (2,3,6),false,(612831/1000000)⟩, ⟨areaIndex (0,1,8),true,(286053/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(335307/1000000)⟩, ⟨areaIndex (0,1,3),true,(50601/125000)⟩, ⟨areaIndex (0,2,4),true,(699903/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(354861/500000)⟩, ⟨areaIndex (1,2,8),true,(285103/1000000)⟩, ⟨areaIndex (3,4,8),true,(144129/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 73,[10, 670, 660],⟨areaIndex (1,2,4),true,(471103/1000000)⟩⟩, .regular ⟨.polynomial 4,[61, 671, 12],⟨areaIndex (1,3,4),true,(456209/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[668, 67, 22],⟨areaIndex (2,3,4),true,(185951/500000)⟩⟩, .regular ⟨.polynomial 76,[14, 30, 648],⟨areaIndex (3,4,6),true,(73591/200000)⟩⟩,
   .regular ⟨.polynomial 77,[61, 31, 67],⟨areaIndex (3,5,6),true,(58707/125000)⟩⟩, .regular ⟨.polynomial 79,[647, 645, 22],⟨areaIndex (5,7,9),true,(311317/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 686, 695, 31, 636],⟨areaIndex (0,3,6),true,(1703/12500)⟩⟩, .regular ⟨.polynomial 8,[15, 687, 696, 31, 637],⟨areaIndex (0,4,6),true,(88737/500000)⟩⟩,
   .regular ⟨.polynomial 81,[706, 679, 703, 7, 645],⟨areaIndex (1,2,6),true,(111027/1000000)⟩⟩, .regular ⟨.polynomial 95,[704, 49, 15, 677, 32],⟨areaIndex (1,6,7),true,(5973/40000)⟩⟩,
   .regular ⟨.polynomial 12,[708, 674, 19, 685, 634],⟨areaIndex (0,2,9),true,(107569/1000000)⟩⟩, .regular ⟨.polynomial 13,[19, 669, 0, 76, 641],⟨areaIndex (2,4,9),true,(139691/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(139691/1000000)⟩, ⟨areaIndex (0,2,9),true,(107569/1000000)⟩, ⟨areaIndex (1,6,7),true,(5973/40000)⟩,
   ⟨areaIndex (1,2,6),true,(111027/1000000)⟩, ⟨areaIndex (0,4,6),true,(88737/500000)⟩, ⟨areaIndex (0,3,6),true,(1703/12500)⟩,
   ⟨areaIndex (5,7,9),true,(311317/1000000)⟩, ⟨areaIndex (3,5,6),true,(58707/125000)⟩, ⟨areaIndex (3,4,6),true,(73591/200000)⟩,
   ⟨areaIndex (2,3,4),true,(185951/500000)⟩, ⟨areaIndex (1,3,4),true,(456209/1000000)⟩, ⟨areaIndex (1,2,4),true,(471103/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 15,[19, 678, 21, 685, 636],⟨areaIndex (0,3,7),true,(149353/1000000)⟩⟩, .regular ⟨.polynomial 96,[10, 49, 679, 9, 17],⟨areaIndex (3,4,7),true,(24503/200000)⟩⟩,
   .regular ⟨.polynomial 28,[657, 23, 672, 16, 2, 1, 640],⟨areaIndex (2,4,7),true,(19557/125000)⟩⟩, .regular ⟨.polynomial 86,[16, 685, 657, 65, 54, 687, 47],⟨areaIndex (0,5,8),true,(228273/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[11, 686, 43, 688, 73, 687, 637],⟨areaIndex (5,6,8),true,(155619/1000000)⟩⟩, .regular ⟨.polynomial 35,[26, 685, 61, 712, 701, 8, 33],⟨areaIndex (1,3,6),true,(35141/200000)⟩⟩,
   .regular ⟨.polynomial 103,[681, 23, 701, 28, 65, 688, 650],⟨areaIndex (1,5,8),true,(112871/500000)⟩⟩, .regular ⟨.polynomial 100,[26, 679, 703, 18, 24, 16, 651],⟨areaIndex (1,3,8),true,(219333/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[47, 58, 688, 687, 559, 42, 35],⟨areaIndex (2,5,6),true,(47241/500000)⟩⟩, .regular ⟨.polynomial 97,[71, 663, 691, 22, 26, 538, 539],⟨areaIndex (0,4,8),true,(153089/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[31, 664, 688, 6, 9, 78, 652],⟨areaIndex (3,5,8),true,(91677/500000)⟩⟩, .regular ⟨.polynomial 39,[32, 663, 687, 7, 12, 0, 649],⟨areaIndex (2,5,8),true,(3397/25000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(3397/25000)⟩, ⟨areaIndex (3,5,8),true,(91677/500000)⟩, ⟨areaIndex (0,4,8),true,(153089/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(47241/500000)⟩, ⟨areaIndex (1,3,8),true,(219333/1000000)⟩, ⟨areaIndex (1,5,8),true,(112871/500000)⟩,
   ⟨areaIndex (1,3,6),true,(35141/200000)⟩, ⟨areaIndex (5,6,8),true,(155619/1000000)⟩, ⟨areaIndex (0,5,8),true,(228273/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(19557/125000)⟩, ⟨areaIndex (3,4,7),true,(24503/200000)⟩, ⟨areaIndex (0,3,7),true,(149353/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 42,[722, 51, 24, 59, 33, 692, 662],⟨areaIndex (2,6,8),true,(5597/25000)⟩⟩, .regular ⟨.polynomial 89,[34, 42, 689, 64, 14, 675, 651],⟨areaIndex (2,7,8),true,(72777/500000)⟩⟩,
   .regular ⟨.polynomial 104,[24, 668, 683, 66, 698, 676, 646],⟨areaIndex (4,7,8),true,(11847/125000)⟩⟩, .regular ⟨.polynomial 98,[666, 77, 659],⟨areaIndex (1,2,4),false,(96403/125000)⟩⟩,
   .regular ⟨.polynomial 44,[723, 21, 10],⟨areaIndex (0,1,3),true,(80989/200000)⟩⟩, .regular ⟨.polynomial 45,[724, 21, 700],⟨areaIndex (0,1,4),true,(181737/500000)⟩⟩,
   .regular ⟨.polynomial 46,[725, 710, 20],⟨areaIndex (0,1,7),true,(13413/40000)⟩⟩, .regular ⟨.polynomial 91,[664, 720, 24],⟨areaIndex (2,3,6),false,(612817/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[35, 33, 53],⟨areaIndex (0,2,5),true,(347559/1000000)⟩⟩, .regular ⟨.polynomial 92,[717, 11, 44],⟨areaIndex (0,3,4),true,(195109/500000)⟩⟩,
   .regular ⟨.polynomial 54,[700, 19, 20],⟨areaIndex (2,3,4),true,(371971/1000000)⟩⟩, .regular ⟨.polynomial 106,[3, 68, 71],⟨areaIndex (2,3,7),false,(237899/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(237899/1000000)⟩, ⟨areaIndex (2,3,4),true,(371971/1000000)⟩, ⟨areaIndex (0,3,4),true,(195109/500000)⟩,
   ⟨areaIndex (0,2,5),true,(347559/1000000)⟩, ⟨areaIndex (2,3,6),false,(612817/1000000)⟩, ⟨areaIndex (0,1,7),true,(13413/40000)⟩,
   ⟨areaIndex (0,1,4),true,(181737/500000)⟩, ⟨areaIndex (0,1,3),true,(80989/200000)⟩, ⟨areaIndex (1,2,4),false,(96403/125000)⟩,
   ⟨areaIndex (4,7,8),true,(11847/125000)⟩, ⟨areaIndex (2,7,8),true,(72777/500000)⟩, ⟨areaIndex (2,6,8),true,(5597/25000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 55,[702, 10, 686],⟨areaIndex (2,3,8),true,(165777/500000)⟩⟩, .regular ⟨.polynomial 93,[13, 11, 679],⟨areaIndex (2,5,7),true,(187217/500000)⟩⟩,
   .regular ⟨.polynomial 99,[15, 65, 21],⟨areaIndex (3,5,6),true,(469799/1000000)⟩⟩, .regular ⟨.polynomial 57,[684, 12, 65],⟨areaIndex (4,6,7),true,(15931/50000)⟩⟩,
   .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [9, 63] ⟨areaIndex (1,7,8),true,(55409/250000)⟩, .support 60 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [46, 676] ⟨areaIndex (0,7,8),true,(5251/31250)⟩,
   .regular ⟨.polynomial 61,[42],⟨areaIndex (1,2,5),true,(116057/250000)⟩⟩, .regular ⟨.polynomial 63,[8],⟨areaIndex (2,4,5),false,(628029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[681, 715, 36, 739, 31, 717, 30],⟨areaIndex (3,6,7),true,(1099/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[68, 713, 80, 740, 14, 4],⟨areaIndex (1,6,7),true,(74671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[69, 714, 81, 741, 49, 58, 20],⟨areaIndex (2,6,7),true,(13287/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[680, 713, 34, 50, 17, 19, 668],⟨areaIndex (1,4,7),false,(590993/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(590993/1000000)⟩, ⟨areaIndex (2,6,7),true,(13287/50000)⟩, ⟨areaIndex (1,6,7),true,(74671/500000)⟩,
   ⟨areaIndex (3,6,7),true,(1099/10000)⟩, ⟨areaIndex (2,4,5),false,(628029/1000000)⟩, ⟨areaIndex (1,2,5),true,(116057/250000)⟩,
   ⟨areaIndex (0,7,8),true,(5251/31250)⟩, ⟨areaIndex (1,7,8),true,(55409/250000)⟩, ⟨areaIndex (4,6,7),true,(15931/50000)⟩,
   ⟨areaIndex (3,5,6),true,(469799/1000000)⟩, ⟨areaIndex (2,5,7),true,(187217/500000)⟩, ⟨areaIndex (2,3,8),true,(165777/500000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,7), 6,0,2, true⟩,[678, 1, 728, 737, 678],⟨areaIndex (0,2,6),false,(28459/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[679, 2, 729, 738, 58, 36],⟨areaIndex (0,3,6),true,(68121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,3, true⟩,[680, 3, 730, 739, 683, 14],⟨areaIndex (2,3,6),false,(612699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[681, 4, 731, 740, 683, 36],⟨areaIndex (2,4,6),false,(559971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[682, 5, 732, 741, 683, 14],⟨areaIndex (2,5,6),false,(470421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[683, 6, 733, 742, 737, 16, 703],⟨areaIndex (3,6,8),true,(8177/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[682, 65, 32, 738, 734, 9, 14],⟨areaIndex (6,7,8),true,(16359/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[679, 721, 728, 67, 26, 64],⟨areaIndex (0,3,7),true,(149371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[680, 722, 729, 68, 26, 64, 22],⟨areaIndex (0,4,7),true,(419279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[575, 699, 16, 38, 693, 692],⟨areaIndex (0,1,8),false,(21677/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,5, false⟩,[576, 700, 17, 39, 15, 79],⟨areaIndex (2,5,8),false,(986/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,3, true⟩,[8, 14, 12, 725, 8],⟨areaIndex (2,3,7),false,(237059/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(237059/1000000)⟩, ⟨areaIndex (2,5,8),false,(986/3125)⟩, ⟨areaIndex (0,1,8),false,(21677/62500)⟩,
   ⟨areaIndex (0,4,7),true,(419279/1000000)⟩, ⟨areaIndex (0,3,7),true,(149371/1000000)⟩, ⟨areaIndex (6,7,8),true,(16359/125000)⟩,
   ⟨areaIndex (3,6,8),true,(8177/62500)⟩, ⟨areaIndex (2,5,6),false,(470421/1000000)⟩, ⟨areaIndex (2,4,6),false,(559971/1000000)⟩,
   ⟨areaIndex (2,3,6),false,(612699/1000000)⟩, ⟨areaIndex (0,3,6),true,(68121/500000)⟩, ⟨areaIndex (0,2,6),false,(28459/125000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[9, 15, 13, 726, 607, 39],⟨areaIndex (2,5,7),false,(592299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[10, 16, 14, 727, 26, 57],⟨areaIndex (3,4,7),true,(122571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,5, false⟩,[11, 17, 15, 728, 729, 23],⟨areaIndex (3,5,7),true,(20777/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[12, 18, 16, 729, 10, 605],⟨areaIndex (5,6,7),false,(147393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[20, 78, 40, 724, 722, 707, 58],⟨areaIndex (7,8,9),true,(7833/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[13, 710, 40, 725, 697, 16],⟨areaIndex (0,2,8),false,(60977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,1,3, true⟩,[14, 711, 41, 726, 66, 687, 605],⟨areaIndex (1,3,8),false,(417797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,5, false⟩,[6, 709, 41, 43, 730, 584],⟨areaIndex (4,5,8),true,(50661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[611, 713, 14, 79, 685, 17],⟨areaIndex (2,3,8),false,(123979/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[682, 63, 718, 6, 69, 26, 744],⟨areaIndex (1,2,7),true,(278811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[6, 15, 712, 53, 727, 66, 8],⟨areaIndex (3,4,8),true,(144177/1000000)⟩⟩, .support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [71, 2] ⟨areaIndex (1,2,8),true,(35729/125000)⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(35729/125000)⟩, ⟨areaIndex (3,4,8),true,(144177/1000000)⟩, ⟨areaIndex (1,2,7),true,(278811/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(123979/250000)⟩, ⟨areaIndex (4,5,8),true,(50661/500000)⟩, ⟨areaIndex (1,3,8),false,(417797/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(60977/100000)⟩, ⟨areaIndex (7,8,9),true,(7833/62500)⟩, ⟨areaIndex (5,6,7),false,(147393/250000)⟩,
   ⟨areaIndex (3,5,7),true,(20777/100000)⟩, ⟨areaIndex (3,4,7),true,(122571/1000000)⟩, ⟨areaIndex (2,5,7),false,(592299/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 65,[752, 27],⟨areaIndex (0,2,3),true,(2839/4000)⟩⟩, .regular ⟨.polynomial 67,[768, 23, 55],⟨areaIndex (0,1,3),true,(404947/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[769, 754, 28],⟨areaIndex (0,1,7),true,(167671/500000)⟩⟩, .regular ⟨.polynomial 2,[764, 755, 28],⟨areaIndex (0,2,7),true,(22587/50000)⟩⟩,
   .regular ⟨.polynomial 70,[760, 54, 5],⟨areaIndex (0,3,4),true,(195133/500000)⟩⟩, .regular ⟨.polynomial 3,[61, 35, 719],⟨areaIndex (0,5,7),true,(97861/200000)⟩⟩,
   .regular ⟨.polynomial 72,[8, 751, 744],⟨areaIndex (1,2,3),true,(464811/1000000)⟩⟩, .regular ⟨.polynomial 73,[7, 749, 739],⟨areaIndex (1,2,4),true,(58979/125000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 750, 9],⟨areaIndex (1,3,4),true,(45651/100000)⟩⟩, .regular ⟨.polynomial 94,[747, 66, 19],⟨areaIndex (2,3,4),true,(372027/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[11, 28, 727],⟨areaIndex (3,4,6),true,(368009/1000000)⟩⟩, .regular ⟨.polynomial 77,[60, 29, 66],⟨areaIndex (3,5,6),true,(93961/200000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(93961/200000)⟩, ⟨areaIndex (3,4,6),true,(368009/1000000)⟩, ⟨areaIndex (2,3,4),true,(372027/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(45651/100000)⟩, ⟨areaIndex (1,2,4),true,(58979/125000)⟩, ⟨areaIndex (1,2,3),true,(464811/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(97861/200000)⟩, ⟨areaIndex (0,3,4),true,(195133/500000)⟩, ⟨areaIndex (0,2,7),true,(22587/50000)⟩,
   ⟨areaIndex (0,1,7),true,(167671/500000)⟩, ⟨areaIndex (0,1,3),true,(404947/1000000)⟩, ⟨areaIndex (0,2,3),true,(2839/4000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 79,[726, 724, 19],⟨areaIndex (5,7,9),true,(9729/31250)⟩⟩, .regular ⟨.polynomial 7,[12, 765, 774, 29, 715],⟨areaIndex (0,3,6),true,(136249/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[94, 766, 775, 29, 716],⟨areaIndex (0,4,6),true,(177493/1000000)⟩⟩, .regular ⟨.polynomial 81,[785, 758, 782, 7, 724],⟨areaIndex (1,2,6),true,(11117/100000)⟩⟩,
   .regular ⟨.polynomial 95,[783, 47, 13, 756, 30],⟨areaIndex (1,6,7),true,(37337/250000)⟩⟩, .regular ⟨.polynomial 12,[787, 753, 16, 764, 713],⟨areaIndex (0,2,9),true,(107573/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[98, 748, 0, 75, 720],⟨areaIndex (2,4,9),true,(139699/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 757, 18, 764, 715],⟨areaIndex (0,3,7),true,(239/1600)⟩⟩,
   .regular ⟨.polynomial 96,[10, 47, 758, 9, 41],⟨areaIndex (3,4,7),true,(122589/1000000)⟩⟩, .regular ⟨.polynomial 28,[736, 20, 751, 16, 2, 1, 719],⟨areaIndex (2,4,7),true,(156477/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[16, 764, 736, 64, 52, 766, 46],⟨areaIndex (0,5,8),true,(228387/1000000)⟩⟩, .regular ⟨.polynomial 87,[11, 765, 41, 767, 72, 766, 716],⟨areaIndex (5,6,8),true,(38913/250000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(38913/250000)⟩, ⟨areaIndex (0,5,8),true,(228387/1000000)⟩, ⟨areaIndex (2,4,7),true,(156477/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(122589/1000000)⟩, ⟨areaIndex (0,3,7),true,(239/1600)⟩, ⟨areaIndex (2,4,9),true,(139699/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(107573/1000000)⟩, ⟨areaIndex (1,6,7),true,(37337/250000)⟩, ⟨areaIndex (1,2,6),true,(11117/100000)⟩,
   ⟨areaIndex (0,4,6),true,(177493/1000000)⟩, ⟨areaIndex (0,3,6),true,(136249/1000000)⟩, ⟨areaIndex (5,7,9),true,(9729/31250)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 35,[23, 764, 59, 791, 780, 8, 30],⟨areaIndex (1,3,6),true,(175771/1000000)⟩⟩, .regular ⟨.polynomial 103,[760, 102, 780, 25, 64, 767, 729],⟨areaIndex (1,5,8),true,(226077/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[24, 758, 782, 18, 103, 16, 730],⟨areaIndex (1,3,8),true,(219469/1000000)⟩⟩, .regular ⟨.polynomial 105,[45, 56, 767, 766, 638, 40, 32],⟨areaIndex (2,5,6),true,(47537/500000)⟩⟩,
   .regular ⟨.polynomial 97,[70, 742, 770, 22, 105, 617, 618],⟨areaIndex (0,4,8),true,(153117/1000000)⟩⟩, .regular ⟨.polynomial 88,[28, 743, 767, 6, 9, 77, 731],⟨areaIndex (3,5,8),true,(183393/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 742, 766, 7, 12, 0, 728],⟨areaIndex (2,5,8),true,(135903/1000000)⟩⟩, .regular ⟨.polynomial 42,[801, 49, 24, 138, 30, 771, 741],⟨areaIndex (2,6,8),true,(22399/100000)⟩⟩,
   .regular ⟨.polynomial 89,[31, 39, 768, 62, 14, 754, 730],⟨areaIndex (2,7,8),true,(145569/1000000)⟩⟩, .regular ⟨.polynomial 104,[24, 747, 762, 64, 777, 755, 725],⟨areaIndex (4,7,8),true,(94809/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[745, 76, 738],⟨areaIndex (1,2,4),false,(771183/1000000)⟩⟩, .regular ⟨.polynomial 44,[802, 21, 10],⟨areaIndex (0,1,3),true,(20251/50000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(20251/50000)⟩, ⟨areaIndex (1,2,4),false,(771183/1000000)⟩, ⟨areaIndex (4,7,8),true,(94809/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(145569/1000000)⟩, ⟨areaIndex (2,6,8),true,(22399/100000)⟩, ⟨areaIndex (2,5,8),true,(135903/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(183393/1000000)⟩, ⟨areaIndex (0,4,8),true,(153117/1000000)⟩, ⟨areaIndex (2,5,6),true,(47537/500000)⟩,
   ⟨areaIndex (1,3,8),true,(219469/1000000)⟩, ⟨areaIndex (1,5,8),true,(226077/1000000)⟩, ⟨areaIndex (1,3,6),true,(175771/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 45,[803, 21, 779],⟨areaIndex (0,1,4),true,(363493/1000000)⟩⟩, .regular ⟨.polynomial 46,[804, 789, 20],⟨areaIndex (0,1,7),true,(83837/250000)⟩⟩,
   .regular ⟨.polynomial 102,[34, 32, 49],⟨areaIndex (0,2,5),true,(174373/500000)⟩⟩, .regular ⟨.polynomial 92,[795, 10, 40],⟨areaIndex (0,3,4),true,(195147/500000)⟩⟩,
   .regular ⟨.polynomial 49,[796, 17, 10],⟨areaIndex (0,3,5),true,(25239/50000)⟩⟩, .regular ⟨.polynomial 51,[18, 71, 755],⟨areaIndex (0,5,7),true,(489419/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[780, 20, 21],⟨areaIndex (2,3,4),true,(186033/500000)⟩⟩, .regular ⟨.polynomial 55,[781, 10, 765],⟨areaIndex (2,3,8),true,(331569/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[13, 11, 758],⟨areaIndex (2,5,7),true,(46809/125000)⟩⟩, .regular ⟨.polynomial 99,[15, 63, 21],⟨areaIndex (3,5,6),true,(469877/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[763, 12, 63],⟨areaIndex (4,6,7),true,(318681/1000000)⟩⟩, .support 59 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [9, 61] ⟨areaIndex (1,7,8),true,(221653/1000000)⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(221653/1000000)⟩, ⟨areaIndex (4,6,7),true,(318681/1000000)⟩, ⟨areaIndex (3,5,6),true,(469877/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(46809/125000)⟩, ⟨areaIndex (2,3,8),true,(331569/1000000)⟩, ⟨areaIndex (2,3,4),true,(186033/500000)⟩,
   ⟨areaIndex (0,5,7),true,(489419/1000000)⟩, ⟨areaIndex (0,3,5),true,(25239/50000)⟩, ⟨areaIndex (0,3,4),true,(195147/500000)⟩,
   ⟨areaIndex (0,2,5),true,(174373/500000)⟩, ⟨areaIndex (0,1,7),true,(83837/250000)⟩, ⟨areaIndex (0,1,4),true,(363493/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 61,[41],⟨areaIndex (1,2,5),true,(464811/1000000)⟩⟩, .regular ⟨.polynomial 63,[6],⟨areaIndex (2,4,5),false,(313967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[759, 793, 35, 817, 30, 795, 29],⟨areaIndex (3,6,7),true,(109919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,1,7, false⟩,[65, 791, 158, 818, 13, 3],⟨areaIndex (1,6,7),true,(74677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[66, 792, 159, 819, 48, 54, 19],⟨areaIndex (2,6,7),true,(266103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,4, false⟩,[758, 791, 33, 49, 16, 18, 746],⟨areaIndex (1,4,7),false,(147723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,2, true⟩,[756, 1, 806, 815, 756],⟨areaIndex (0,2,6),false,(227309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[757, 2, 807, 816, 54, 35],⟨areaIndex (0,3,6),true,(109/800)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,3, true⟩,[758, 3, 808, 817, 761, 68],⟨areaIndex (2,3,6),false,(306283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,4, true⟩,[759, 4, 809, 818, 761, 35],⟨areaIndex (2,4,6),false,(17499/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[760, 5, 810, 819, 761, 13],⟨areaIndex (2,5,6),false,(94083/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,3,8, false⟩,[761, 6, 811, 820, 815, 15, 781],⟨areaIndex (3,6,8),true,(26167/200000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(26167/200000)⟩, ⟨areaIndex (2,5,6),false,(94083/200000)⟩, ⟨areaIndex (2,4,6),false,(17499/31250)⟩,
   ⟨areaIndex (2,3,6),false,(306283/500000)⟩, ⟨areaIndex (0,3,6),true,(109/800)⟩, ⟨areaIndex (0,2,6),false,(227309/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(147723/250000)⟩, ⟨areaIndex (2,6,7),true,(266103/1000000)⟩, ⟨areaIndex (1,6,7),true,(74677/500000)⟩,
   ⟨areaIndex (3,6,7),true,(109919/1000000)⟩, ⟨areaIndex (2,4,5),false,(313967/500000)⟩, ⟨areaIndex (1,2,5),true,(464811/1000000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[760, 61, 31, 816, 812, 9, 13],⟨areaIndex (6,7,8),true,(130887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,3, true⟩,[757, 799, 806, 63, 25, 60],⟨areaIndex (0,3,7),true,(29877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[758, 800, 807, 64, 25, 142, 22],⟨areaIndex (0,4,7),true,(419341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,0,1, true⟩,[653, 777, 15, 37, 771, 770],⟨areaIndex (0,1,8),false,(34683/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,2,3, true⟩,[7, 13, 11, 802, 7],⟨areaIndex (2,3,7),false,(3696/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,2,5, false⟩,[8, 14, 12, 803, 684, 37],⟨areaIndex (2,5,7),false,(592113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[9, 15, 13, 804, 23, 55],⟨areaIndex (3,4,7),true,(61317/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,5, false⟩,[10, 16, 14, 805, 806, 21],⟨areaIndex (3,5,7),true,(207851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[11, 17, 15, 806, 9, 682],⟨areaIndex (5,6,7),false,(294763/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[19, 73, 38, 801, 799, 784, 56],⟨areaIndex (7,8,9),true,(25067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 8,0,2, true⟩,[12, 787, 38, 802, 774, 15],⟨areaIndex (0,2,8),false,(152427/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 8,2,3, true⟩,[686, 788, 11, 72, 760, 14],⟨areaIndex (2,3,8),false,(495839/1000000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(495839/1000000)⟩, ⟨areaIndex (0,2,8),false,(152427/250000)⟩, ⟨areaIndex (7,8,9),true,(25067/200000)⟩,
   ⟨areaIndex (5,6,7),false,(294763/500000)⟩, ⟨areaIndex (3,5,7),true,(207851/1000000)⟩, ⟨areaIndex (3,4,7),true,(61317/500000)⟩,
   ⟨areaIndex (2,5,7),false,(592113/1000000)⟩, ⟨areaIndex (2,3,7),false,(3696/15625)⟩, ⟨areaIndex (0,1,8),false,(34683/100000)⟩,
   ⟨areaIndex (0,4,7),true,(419341/1000000)⟩, ⟨areaIndex (0,3,7),true,(29877/200000)⟩, ⟨areaIndex (6,7,8),true,(130887/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[757, 59, 793, 4, 65, 23, 819],⟨areaIndex (1,2,7),true,(69777/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[4, 12, 787, 49, 802, 62, 6],⟨areaIndex (3,4,8),true,(144207/1000000)⟩⟩,
   .support 64 ⟨areaIndex (1,2,3), areaIndex (2,3,8), areaIndex (1,2,8), (20164/15625)⟩ [67, 2] ⟨areaIndex (1,2,8),true,(286219/1000000)⟩, .regular ⟨.polynomial 65,[827, 24],⟨areaIndex (0,2,3),true,(709769/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[843, 20, 51],⟨areaIndex (0,1,3),true,(405021/1000000)⟩⟩, .regular ⟨.polynomial 68,[844, 829, 25],⟨areaIndex (0,1,7),true,(167677/500000)⟩⟩,
   .regular ⟨.polynomial 2,[839, 830, 25],⟨areaIndex (0,2,7),true,(452103/1000000)⟩⟩, .regular ⟨.polynomial 70,[835, 50, 5],⟨areaIndex (0,3,4),true,(97581/250000)⟩⟩,
   .regular ⟨.polynomial 72,[7, 825, 818],⟨areaIndex (1,2,3),true,(116277/250000)⟩⟩, .regular ⟨.polynomial 73,[6, 823, 813],⟨areaIndex (1,2,4),true,(472219/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 824, 8],⟨areaIndex (1,3,4),true,(114169/250000)⟩⟩, .regular ⟨.polynomial 94,[821, 61, 16],⟨areaIndex (2,3,4),true,(372111/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(372111/1000000)⟩, ⟨areaIndex (1,3,4),true,(114169/250000)⟩, ⟨areaIndex (1,2,4),true,(472219/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(116277/250000)⟩, ⟨areaIndex (0,3,4),true,(97581/250000)⟩, ⟨areaIndex (0,2,7),true,(452103/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(167677/500000)⟩, ⟨areaIndex (0,1,3),true,(405021/1000000)⟩, ⟨areaIndex (0,2,3),true,(709769/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(286219/1000000)⟩, ⟨areaIndex (3,4,8),true,(144207/1000000)⟩, ⟨areaIndex (1,2,7),true,(69777/250000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 76,[10, 24, 801],⟨areaIndex (3,4,6),true,(184021/500000)⟩⟩, .regular ⟨.polynomial 77,[55, 25, 61],⟨areaIndex (3,5,6),true,(11747/25000)⟩⟩,
   .regular ⟨.polynomial 107,[808, 807, 16],⟨areaIndex (3,8,9),true,(62267/200000)⟩⟩, .regular ⟨.polynomial 79,[801, 799, 17],⟨areaIndex (5,7,9),true,(62267/200000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 840, 849, 26, 790],⟨areaIndex (0,3,6),true,(68127/500000)⟩⟩, .regular ⟨.polynomial 8,[169, 841, 850, 26, 791],⟨areaIndex (0,4,6),true,(88751/500000)⟩⟩,
   .regular ⟨.polynomial 81,[860, 833, 857, 8, 799],⟨areaIndex (1,2,6),true,(55623/500000)⟩⟩, .regular ⟨.polynomial 95,[858, 43, 13, 831, 27],⟨areaIndex (1,6,7),true,(149357/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[862, 828, 16, 839, 788],⟨areaIndex (0,2,9),true,(4303/40000)⟩⟩, .regular ⟨.polynomial 13,[173, 823, 0, 71, 795],⟨areaIndex (2,4,9),true,(17463/125000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 832, 18, 839, 790],⟨areaIndex (0,3,7),true,(37347/250000)⟩⟩, .regular ⟨.polynomial 16,[19, 820, 54, 831, 714],⟨areaIndex (0,3,9),true,(148711/250000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(148711/250000)⟩, ⟨areaIndex (0,3,7),true,(37347/250000)⟩, ⟨areaIndex (2,4,9),true,(17463/125000)⟩,
   ⟨areaIndex (0,2,9),true,(4303/40000)⟩, ⟨areaIndex (1,6,7),true,(149357/1000000)⟩, ⟨areaIndex (1,2,6),true,(55623/500000)⟩,
   ⟨areaIndex (0,4,6),true,(88751/500000)⟩, ⟨areaIndex (0,3,6),true,(68127/500000)⟩, ⟨areaIndex (5,7,9),true,(62267/200000)⟩,
   ⟨areaIndex (3,8,9),true,(62267/200000)⟩, ⟨areaIndex (3,5,6),true,(11747/25000)⟩, ⟨areaIndex (3,4,6),true,(184021/500000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 96,[12, 45, 834, 11, 39],⟨areaIndex (3,4,7),true,(122647/1000000)⟩⟩, .regular ⟨.polynomial 28,[812, 21, 827, 17, 3, 2, 795],⟨areaIndex (2,4,7),true,(156489/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[56, 840, 812, 61, 128, 842, 44],⟨areaIndex (0,5,8),true,(228447/1000000)⟩⟩, .regular ⟨.polynomial 87,[13, 841, 39, 843, 69, 842, 792],⟨areaIndex (5,6,8),true,(15567/100000)⟩⟩,
   .regular ⟨.polynomial 35,[24, 840, 56, 867, 856, 9, 29],⟨areaIndex (1,3,6),true,(35161/200000)⟩⟩, .regular ⟨.polynomial 100,[24, 833, 857, 19, 178, 17, 805],⟨areaIndex (1,3,8),true,(219547/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[65, 816, 844, 60, 179, 691, 692],⟨areaIndex (0,4,8),true,(38283/250000)⟩⟩, .regular ⟨.polynomial 88,[27, 817, 841, 4, 8, 72, 805],⟨areaIndex (3,5,8),true,(91707/500000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 816, 840, 5, 11, 0, 802],⟨areaIndex (2,5,8),true,(33979/250000)⟩⟩, .regular ⟨.polynomial 89,[29, 35, 841, 135, 12, 827, 803],⟨areaIndex (2,7,8),true,(72789/500000)⟩⟩,
   .regular ⟨.polynomial 104,[23, 820, 835, 58, 850, 828, 798],⟨areaIndex (4,7,8),true,(47413/500000)⟩⟩, .regular ⟨.polynomial 43,[31, 19, 66, 837, 68, 828, 726],⟨areaIndex (0,7,9),true,(6623/20000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(6623/20000)⟩, ⟨areaIndex (4,7,8),true,(47413/500000)⟩, ⟨areaIndex (2,7,8),true,(72789/500000)⟩,
   ⟨areaIndex (2,5,8),true,(33979/250000)⟩, ⟨areaIndex (3,5,8),true,(91707/500000)⟩, ⟨areaIndex (0,4,8),true,(38283/250000)⟩,
   ⟨areaIndex (1,3,8),true,(219547/1000000)⟩, ⟨areaIndex (1,3,6),true,(35161/200000)⟩, ⟨areaIndex (5,6,8),true,(15567/100000)⟩,
   ⟨areaIndex (0,5,8),true,(228447/1000000)⟩, ⟨areaIndex (2,4,7),true,(156489/1000000)⟩, ⟨areaIndex (3,4,7),true,(122647/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 108,[27, 20, 854, 838, 59, 829, 727],⟨areaIndex (1,7,9),true,(285319/1000000)⟩⟩, .regular ⟨.polynomial 44,[876, 20, 8],⟨areaIndex (0,1,3),true,(405059/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[877, 20, 853],⟨areaIndex (0,1,4),true,(181751/500000)⟩⟩, .regular ⟨.polynomial 46,[878, 863, 19],⟨areaIndex (0,1,7),true,(335357/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[33, 70, 46],⟨areaIndex (0,2,5),true,(349409/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 143, 827],⟨areaIndex (0,5,7),true,(489479/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[12, 856, 40],⟨areaIndex (1,3,4),true,(228377/500000)⟩⟩, .regular ⟨.polynomial 110,[860, 6, 836],⟨areaIndex (1,3,9),true,(471319/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[854, 18, 19],⟨areaIndex (2,3,4),true,(46517/125000)⟩⟩, .regular ⟨.polynomial 93,[12, 11, 831],⟨areaIndex (2,5,7),true,(187247/500000)⟩⟩,
   .regular ⟨.polynomial 111,[21, 839, 833],⟨areaIndex (3,4,9),true,(308647/1000000)⟩⟩, .regular ⟨.polynomial 57,[836, 12, 58],⟨areaIndex (4,6,7),true,(318713/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(318713/1000000)⟩, ⟨areaIndex (3,4,9),true,(308647/1000000)⟩, ⟨areaIndex (2,5,7),true,(187247/500000)⟩,
   ⟨areaIndex (2,3,4),true,(46517/125000)⟩, ⟨areaIndex (1,3,9),true,(471319/1000000)⟩, ⟨areaIndex (1,3,4),true,(228377/500000)⟩,
   ⟨areaIndex (0,5,7),true,(489479/1000000)⟩, ⟨areaIndex (0,2,5),true,(349409/1000000)⟩, ⟨areaIndex (0,1,7),true,(335357/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(181751/500000)⟩, ⟨areaIndex (0,1,3),true,(405059/1000000)⟩, ⟨areaIndex (1,7,9),true,(285319/1000000)⟩] ++ state65

theorem steps66_checked : replay facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 6,2,3, false⟩,[829, 863, 30, 887, 44, 39, 3],⟨areaIndex (2,3,6),true,(236757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 6,3,7, true⟩,[830, 864, 31, 888, 26, 866, 24],⟨areaIndex (3,6,7),true,(109933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,2,7, false⟩,[58, 862, 229, 889, 43, 49, 16],⟨areaIndex (2,6,7),true,(266291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,9, true⟩,[59, 863, 230, 890, 27, 7, 36],⟨areaIndex (3,6,9),true,(433507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,0,3, true⟩,[826, 1, 876, 885, 48, 29],⟨areaIndex (0,3,6),true,(27251/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,0,5, true⟩,[827, 2, 877, 886, 12, 11],⟨areaIndex (0,5,6),true,(1663/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,7), 6,2,3, true⟩,[828, 3, 878, 887, 831, 61],⟨areaIndex (2,3,6),false,(153121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,7), 6,2,5, true⟩,[829, 4, 879, 888, 830, 9],⟨areaIndex (2,5,6),false,(117603/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,6,7, false⟩,[828, 54, 25, 884, 880, 6, 8],⟨areaIndex (6,7,8),true,(26179/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,3,4, false⟩,[2, 7, 6, 867, 12, 44],⟨areaIndex (3,4,7),true,(122677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,5,6, true⟩,[3, 8, 7, 868, 2, 744],⟨areaIndex (5,6,7),false,(589497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,6,7), 8,3,4, false⟩,[0, 2, 845, 31, 860, 46, 1],⟨areaIndex (3,4,8),true,(144227/1000000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(144227/1000000)⟩, ⟨areaIndex (5,6,7),false,(589497/1000000)⟩, ⟨areaIndex (3,4,7),true,(122677/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(26179/200000)⟩, ⟨areaIndex (2,5,6),false,(117603/250000)⟩, ⟨areaIndex (2,3,6),false,(153121/250000)⟩,
   ⟨areaIndex (0,5,6),true,(1663/12500)⟩, ⟨areaIndex (0,3,6),true,(27251/200000)⟩, ⟨areaIndex (3,6,9),true,(433507/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(266291/1000000)⟩, ⟨areaIndex (3,6,7),true,(109933/1000000)⟩, ⟨areaIndex (2,3,6),true,(236757/500000)⟩] ++ state66

theorem steps67_checked : replay facts clauses state66 steps67 = some state67 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(405059/1000000)⟩, ⟨areaIndex (0,1,4),true,(181751/500000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(335357/1000000)⟩, ⟨areaIndex (0,1,8),true,(286053/1000000)⟩, ⟨areaIndex (0,2,3),true,(709769/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(699903/1000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(452103/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,6),true,(27251/200000)⟩, ⟨areaIndex (0,5,6),true,(1663/12500)⟩,
   ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(5251/31250)⟩, ⟨areaIndex (0,7,9),true,(6623/20000)⟩,
   ⟨areaIndex (1,2,3),true,(116277/250000)⟩, ⟨areaIndex (1,2,6),true,(55623/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(228377/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(471319/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(46517/125000)⟩, ⟨areaIndex (2,3,6),true,(236757/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(184021/500000)⟩,
   ⟨areaIndex (3,4,8),true,(144227/1000000)⟩, ⟨areaIndex (3,4,9),true,(308647/1000000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,6,9),true,(433507/1000000)⟩, ⟨areaIndex (3,8,9),true,(62267/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hb67 := replay_sound hs hx hr hb66 steps66_checked
  have hb68 := replay_sound hs hx hr hb67 steps67_checked
  have hsub : exported.all (state67.contains) = true := by decide +kernel
  intro e he
  exact hb68 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlmStage0
