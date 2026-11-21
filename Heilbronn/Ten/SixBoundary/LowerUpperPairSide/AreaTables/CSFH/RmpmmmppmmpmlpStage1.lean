module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmLp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlpStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(304503/1000000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(458097/1000000)), ((813863/1000000),(1)), ((21133/200000),(235141/1000000)), ((525889/1000000),(774649/1000000)), ((277199/500000),(423883/500000)), ((212863/1000000),(5259/10000)), ((343913/1000000),(581843/1000000)), ((24409/50000),(862137/1000000)), ((417119/500000),(1)), ((119863/1000000),(553213/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) false, Bracket.fact (0,8,9) false, Bracket.fact (1,5,6) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (5,6,7) true, Bracket.fact (6,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(252028159/500000000)⟩, ⟨areaIndex (3,4,5),false,(140665236397/500000000000)⟩, ⟨areaIndex (2,4,6),false,(13830213157/25000000000)⟩,
   ⟨areaIndex (2,4,5),false,(13423057419/25000000000)⟩, ⟨areaIndex (2,3,4),false,(41379891/62500000)⟩, ⟨areaIndex (1,6,9),false,(138557814067/200000000000)⟩,
   ⟨areaIndex (1,5,9),false,(190555369607/200000000000)⟩, ⟨areaIndex (1,5,6),false,(42264505211/200000000000)⟩, ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(458097/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,6,9),false,(327393/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,6),false,(206956294317/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(403188119289/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(279/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(426832755087/1000000000000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(9376942807/25000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(146181635061/1000000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(375293333797/500000000000)⟩, ⟨areaIndex (1,3,4),true,(278093621/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(5797161909/50000000000)⟩, ⟨areaIndex (1,2,6),true,(124899163389/1000000000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,4),true,(7392993/15625000)⟩, ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,9),true,(49997134697/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(131022171763/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (252028159/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (140665236397/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,6) true false
      [((1),[4, 7]), ((-1),[2, 7]), ((-1),[6]), ((1),[2])] (13830213157/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (13423057419/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (41379891/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,6,9) false false
      [((-1),[6, 13]), ((1),[1, 13]), ((1),[7, 12]), ((-1),[1, 7])] (138557814067/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190555369607/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,6) false false
      [((1),[1, 7]), ((1),[5, 6]), ((-1),[1, 5])] (42264505211/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (327393/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (206956294317/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (403188119289/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,6) true true
      [((-1),[7]), ((1),[2, 7]), ((1),[3, 6]), ((-1),[2, 3])] (426832755087/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (9376942807/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,6,7) false true
      [((1),[6, 9]), ((-1),[1, 9]), ((-1),[7, 8]), ((1),[1, 7])] (146181635061/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (375293333797/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (278093621/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (5797161909/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (124899163389/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7392993/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (49997134697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (131022171763/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,2,5) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (1,5,7) 6

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,6,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,4,6,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,5,6,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 1 2 5 6

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 1 5 6 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 1 5 6 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 2 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 5 0 2 4 6

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 5 0 4 6 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 4 0 5 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 4 3 5 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 3 5 8 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 2 6 0 5 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 0 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 8 0 5 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 6 1 2 4 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 1 4 6

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 0 4 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 9 1 2 4 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 9 1 4 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 4 6 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,6,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,2,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,5,6)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,4,5,6)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,4,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,5,6,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,6,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,6,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,6,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (4,5,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (4,6,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(5,6,7)]), ((-1),[(6,7,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation55 : Relation := .fan (0,4,7) 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,5,7) 6

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (0,5,8) 6

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (0,6,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,5,8) 6

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,4,6) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,4,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (2,5,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,6,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (3,5,7) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (4,6,7) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (4,6,9) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 7 1 2 4 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 4 2 5 8 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 1 7 0 4 6 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 4 0 5 7 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 4 1 5 7 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 7 1 5 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 8 2 3 4 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,2,5,6)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,4,7,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def terms77 : SignedPoly := [((-1),[(4,6,7),(1,4,7)]), ((-1023/1000),[(4,6,7)]), ((1023/1000),[(1,4,6)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 6) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation78 : Relation := .fan (0,2,4) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,4,5) 6

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨6,1,4,5,7⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 0 6 1 2 4 5

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 4 8 0 1 3 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,2,4,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,3,4,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (4,5,7,8)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,4,7,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (1,4,9) 7

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .fan (4,5,7) 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨5,1,4,6,7⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨7,0,4,6,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (4,6,8,9)

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (0,4,9) 7

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 0 6 1 2 5 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,0,5,6,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (0,4,5,6)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .affine (0,5,7,9)

def clause100 : Clause := [(relation100.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   clause77_holds S hs,
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 74, 27],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 70, 24],⟨areaIndex (0,5,7),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[69, 64, 50],⟨areaIndex (1,2,4),true,(301943/1000000)⟩⟩, .regular ⟨.polynomial 3,[71, 63, 49],⟨areaIndex (1,2,5),true,(310899/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 66, 31],⟨areaIndex (1,8,9),false,(341489/500000)⟩⟩, .regular ⟨.polynomial 5,[65, 62, 31],⟨areaIndex (1,5,7),true,(332181/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[85, 55, 84, 58, 10],⟨areaIndex (0,2,7),true,(60157/500000)⟩⟩, .regular ⟨.polynomial 7,[60, 56, 59, 57, 11],⟨areaIndex (2,6,7),true,(49573/500000)⟩⟩,
   .regular ⟨.polynomial 8,[86, 42, 84, 57, 11],⟨areaIndex (0,4,7),true,(73547/250000)⟩⟩, .regular ⟨.polynomial 9,[73, 55, 69, 63, 20],⟨areaIndex (3,5,6),true,(173153/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[70, 55, 68, 56, 21],⟨areaIndex (5,6,9),true,(116627/1000000)⟩⟩, .regular ⟨.polynomial 11,[91, 58, 84, 77, 19],⟨areaIndex (0,2,9),true,(53189/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(53189/500000)⟩, ⟨areaIndex (5,6,9),true,(116627/1000000)⟩, ⟨areaIndex (3,5,6),true,(173153/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(73547/250000)⟩, ⟨areaIndex (2,6,7),true,(49573/500000)⟩, ⟨areaIndex (0,2,7),true,(60157/500000)⟩,
   ⟨areaIndex (1,5,7),true,(332181/1000000)⟩, ⟨areaIndex (1,8,9),false,(341489/500000)⟩, ⟨areaIndex (1,2,5),true,(310899/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(301943/1000000)⟩, ⟨areaIndex (0,5,7),false,(694137/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[85, 33, 81, 41, 26],⟨areaIndex (4,7,9),true,(34549/250000)⟩⟩, .regular ⟨.polynomial 13,[83, 34, 82, 2, 27],⟨areaIndex (5,7,9),true,(57567/500000)⟩⟩,
   .regular ⟨.polynomial 14,[80, 36, 72, 55, 9],⟨areaIndex (2,5,9),true,(148083/500000)⟩⟩, .regular ⟨.polynomial 15,[11, 90, 61, 100, 75, 93, 33],⟨areaIndex (1,2,6),true,(3298/15625)⟩⟩,
   .regular ⟨.polynomial 16,[76, 7, 42, 101, 10, 91, 34],⟨areaIndex (1,6,7),true,(174701/1000000)⟩⟩, .regular ⟨.polynomial 17,[77, 91, 42, 102, 76, 92, 35],⟨areaIndex (1,6,8),true,(116027/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 96, 59, 94, 3, 92, 35],⟨areaIndex (2,5,8),true,(42433/250000)⟩⟩, .regular ⟨.polynomial 19,[97, 79, 69, 103, 94, 15, 28],⟨areaIndex (0,2,6),true,(215813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 14, 51, 104, 11, 80, 29],⟨areaIndex (0,6,7),true,(91901/500000)⟩⟩, .regular ⟨.polynomial 21,[92, 68, 43, 99, 91, 69, 24],⟨areaIndex (0,8,9),true,(347137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[60, 70, 46, 77, 59, 71, 25],⟨areaIndex (3,7,8),true,(647/5000)⟩⟩, .regular ⟨.polynomial 23,[60, 70, 45, 78, 59, 71, 26],⟨areaIndex (3,8,9),true,(161617/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(161617/1000000)⟩, ⟨areaIndex (3,7,8),true,(647/5000)⟩, ⟨areaIndex (0,8,9),true,(347137/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(91901/500000)⟩, ⟨areaIndex (0,2,6),true,(215813/1000000)⟩, ⟨areaIndex (2,5,8),true,(42433/250000)⟩,
   ⟨areaIndex (1,6,8),true,(116027/1000000)⟩, ⟨areaIndex (1,6,7),true,(174701/1000000)⟩, ⟨areaIndex (1,2,6),true,(3298/15625)⟩,
   ⟨areaIndex (2,5,9),true,(148083/500000)⟩, ⟨areaIndex (5,7,9),true,(57567/500000)⟩, ⟨areaIndex (4,7,9),true,(34549/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[95, 68, 46, 4, 2, 70, 39],⟨areaIndex (2,6,8),true,(73963/500000)⟩⟩, .regular ⟨.polynomial 25,[96, 67, 47, 18, 95, 68, 24],⟨areaIndex (2,5,7),true,(146481/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 100, 95, 59, 96, 54, 24],⟨areaIndex (4,8,9),true,(120867/1000000)⟩⟩, .regular ⟨.polynomial 27,[74, 87, 88, 73, 93, 62, 39],⟨areaIndex (5,6,9),true,(63887/500000)⟩⟩,
   .regular ⟨.polynomial 28,[113, 0, 103, 86, 111, 60, 43],⟨areaIndex (1,4,6),true,(121833/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 51, 57, 99, 103, 15, 29],⟨areaIndex (0,7,8),true,(101783/500000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 52, 78, 88, 92, 15, 30],⟨areaIndex (1,2,8),true,(119199/500000)⟩⟩, .regular ⟨.polynomial 31,[94, 53, 59, 89, 93, 17, 31],⟨areaIndex (1,7,8),true,(50191/250000)⟩⟩,
   .regular ⟨.polynomial 32,[63, 54, 60, 4, 62, 18, 32],⟨areaIndex (6,7,8),true,(96293/1000000)⟩⟩, .regular ⟨.polynomial 33,[107, 3, 61],⟨areaIndex (0,4,7),true,(194783/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 103, 55],⟨areaIndex (0,6,9),true,(184901/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 104, 55],⟨areaIndex (0,8,9),true,(194783/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(194783/500000)⟩, ⟨areaIndex (0,6,9),true,(184901/500000)⟩, ⟨areaIndex (0,4,7),true,(194783/500000)⟩,
   ⟨areaIndex (6,7,8),true,(96293/1000000)⟩, ⟨areaIndex (1,7,8),true,(50191/250000)⟩, ⟨areaIndex (1,2,8),true,(119199/500000)⟩,
   ⟨areaIndex (0,7,8),true,(101783/500000)⟩, ⟨areaIndex (1,4,6),true,(121833/1000000)⟩, ⟨areaIndex (5,6,9),true,(63887/500000)⟩,
   ⟨areaIndex (4,8,9),true,(120867/1000000)⟩, ⟨areaIndex (2,5,7),true,(146481/1000000)⟩, ⟨areaIndex (2,6,8),true,(73963/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[5, 98, 84],⟨areaIndex (1,2,4),true,(212199/500000)⟩⟩, .regular ⟨.polynomial 37,[21, 97, 83],⟨areaIndex (1,2,5),true,(24817/62500)⟩⟩,
   .regular ⟨.polynomial 38,[9, 98, 73],⟨areaIndex (1,4,5),true,(307833/1000000)⟩⟩, .regular ⟨.polynomial 39,[101, 7, 67],⟨areaIndex (1,4,7),true,(96691/250000)⟩⟩,
   .regular ⟨.polynomial 40,[100, 23, 66],⟨areaIndex (1,5,7),true,(360701/1000000)⟩⟩, .regular ⟨.polynomial 41,[101, 23, 66],⟨areaIndex (1,5,8),true,(302027/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 98, 62],⟨areaIndex (1,8,9),true,(96691/250000)⟩⟩, .regular ⟨.polynomial 43,[91, 24, 76],⟨areaIndex (2,4,5),true,(88933/250000)⟩⟩,
   .regular ⟨.polynomial 44,[92, 19, 74],⟨areaIndex (2,4,6),true,(166963/500000)⟩⟩, .regular ⟨.polynomial 45,[94, 87, 32],⟨areaIndex (2,4,9),true,(81049/250000)⟩⟩,
   .regular ⟨.polynomial 46,[38, 88, 67],⟨areaIndex (2,6,9),true,(142573/500000)⟩⟩, .regular ⟨.polynomial 47,[84, 23, 69],⟨areaIndex (3,5,9),true,(347617/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(347617/1000000)⟩, ⟨areaIndex (2,6,9),true,(142573/500000)⟩, ⟨areaIndex (2,4,9),true,(81049/250000)⟩,
   ⟨areaIndex (2,4,6),true,(166963/500000)⟩, ⟨areaIndex (2,4,5),true,(88933/250000)⟩, ⟨areaIndex (1,8,9),true,(96691/250000)⟩,
   ⟨areaIndex (1,5,8),true,(302027/1000000)⟩, ⟨areaIndex (1,5,7),true,(360701/1000000)⟩, ⟨areaIndex (1,4,7),true,(96691/250000)⟩,
   ⟨areaIndex (1,4,5),true,(307833/1000000)⟩, ⟨areaIndex (1,2,5),true,(24817/62500)⟩, ⟨areaIndex (1,2,4),true,(212199/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 48,[81, 21, 70],⟨areaIndex (4,5,9),true,(306867/1000000)⟩⟩, .regular ⟨.polynomial 49,[79, 77, 16],⟨areaIndex (4,6,7),true,(282293/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[90],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (2,3,4),false,(161067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,4,9, true⟩,[71, 98, 124, 32, 125, 6, 3],⟨areaIndex (4,6,9),true,(71069/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,8,9, true⟩,[72, 99, 125, 33, 17, 94, 75],⟨areaIndex (6,8,9),true,(3771/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[72, 89, 126, 129, 141, 17, 16],⟨areaIndex (1,2,6),true,(119789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[73, 90, 127, 130, 137, 15, 14],⟨areaIndex (1,6,7),true,(55627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[74, 91, 128, 131, 137, 118, 14],⟨areaIndex (1,6,8),true,(70607/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[74, 44, 126, 23, 144, 20, 123],⟨areaIndex (1,2,7),true,(128017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[72, 79, 127, 37, 74, 73],⟨areaIndex (0,5,7),false,(329759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[73, 80, 128, 38, 144, 30, 67],⟨areaIndex (1,4,7),false,(586221/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(586221/1000000)⟩, ⟨areaIndex (0,5,7),false,(329759/500000)⟩, ⟨areaIndex (1,2,7),true,(128017/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(70607/500000)⟩, ⟨areaIndex (1,6,7),true,(55627/250000)⟩, ⟨areaIndex (1,2,6),true,(119789/500000)⟩,
   ⟨areaIndex (6,8,9),true,(3771/25000)⟩, ⟨areaIndex (4,6,9),true,(71069/200000)⟩, ⟨areaIndex (2,3,4),false,(161067/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,6,7),true,(282293/1000000)⟩, ⟨areaIndex (4,5,9),true,(306867/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[74, 81, 129, 39, 144, 67, 66],⟨areaIndex (1,5,7),false,(139787/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[75, 82, 130, 40, 134, 8],⟨areaIndex (4,7,9),true,(149039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[76, 83, 131, 41, 132, 34],⟨areaIndex (5,7,9),true,(116717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,0,9, true⟩,[74, 109, 123, 8, 143, 51, 78],⟨areaIndex (0,6,9),false,(80551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[75, 110, 124, 9, 129, 119, 104],⟨areaIndex (3,4,6),true,(18233/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,5, false⟩,[5, 93, 33, 127, 74, 4],⟨areaIndex (1,5,8),false,(252787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[6, 94, 34, 128, 6],⟨areaIndex (1,7,8),false,(400221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[7, 95, 35, 129, 28, 101],⟨areaIndex (4,5,8),true,(93097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[8, 96, 36, 130, 129, 6],⟨areaIndex (4,8,9),true,(66871/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[77, 7, 125, 29, 152, 144, 34],⟨areaIndex (0,6,7),true,(108099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[78, 1, 27, 132, 155, 143],⟨areaIndex (0,4,8),true,(47219/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[79, 2, 28, 133, 154, 146, 36],⟨areaIndex (0,6,8),true,(122623/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(122623/1000000)⟩, ⟨areaIndex (0,4,8),true,(47219/500000)⟩, ⟨areaIndex (0,6,7),true,(108099/500000)⟩,
   ⟨areaIndex (4,8,9),true,(66871/500000)⟩, ⟨areaIndex (4,5,8),true,(93097/1000000)⟩, ⟨areaIndex (1,7,8),false,(400221/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(252787/500000)⟩, ⟨areaIndex (3,4,6),true,(18233/100000)⟩, ⟨areaIndex (0,6,9),false,(80551/125000)⟩,
   ⟨areaIndex (5,7,9),true,(116717/1000000)⟩, ⟨areaIndex (4,7,9),true,(149039/1000000)⟩, ⟨areaIndex (1,5,7),false,(139787/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[80, 3, 29, 134, 152, 89],⟨areaIndex (0,8,9),false,(317547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[81, 4, 30, 135, 81],⟨areaIndex (1,8,9),false,(160559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[82, 5, 31, 136, 87, 22, 125],⟨areaIndex (2,3,8),false,(587639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,2,7, false⟩,[9, 100, 18, 135, 17, 49, 118],⟨areaIndex (2,6,7),true,(114379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,3,4, false⟩,[81, 97, 132, 20, 141, 11, 115],⟨areaIndex (3,4,7),true,(167169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[82, 98, 133, 21, 35, 102, 99],⟨areaIndex (5,7,8),true,(121059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[26, 1, 127, 130, 165, 164, 163],⟨areaIndex (0,1,7),true,(13723/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[27, 2, 128, 131, 133, 35],⟨areaIndex (2,5,7),true,(18941/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[28, 3, 129, 132, 29, 120],⟨areaIndex (3,5,7),false,(25269/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[29, 4, 130, 133, 84, 82],⟨areaIndex (4,5,7),false,(422523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[7, 59, 125, 134, 128, 72, 107],⟨areaIndex (5,6,7),true,(21137/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,5, false⟩,[85, 113, 58, 131, 86, 129],⟨areaIndex (2,5,8),false,(85191/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(85191/250000)⟩, ⟨areaIndex (5,6,7),true,(21137/200000)⟩, ⟨areaIndex (4,5,7),false,(422523/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(25269/40000)⟩, ⟨areaIndex (2,5,7),true,(18941/125000)⟩, ⟨areaIndex (0,1,7),true,(13723/125000)⟩,
   ⟨areaIndex (5,7,8),true,(121059/1000000)⟩, ⟨areaIndex (3,4,7),true,(167169/1000000)⟩, ⟨areaIndex (2,6,7),true,(114379/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(587639/1000000)⟩, ⟨areaIndex (1,8,9),false,(160559/250000)⟩, ⟨areaIndex (0,8,9),false,(317547/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 6, 61, 121, 170, 168, 5],⟨areaIndex (0,1,8),true,(55233/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 7, 113, 17, 103, 26],⟨areaIndex (0,5,8),false,(27557/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[4, 8, 114, 18, 159, 156, 155],⟨areaIndex (0,8,9),true,(397479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 9, 115, 19, 50, 49, 29],⟨areaIndex (1,2,8),true,(54431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[6, 10, 116, 20, 97, 27],⟨areaIndex (1,5,8),false,(119023/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,6, true⟩,[89, 111, 20, 21, 44, 135, 42],⟨areaIndex (2,6,8),true,(8647/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[90, 112, 21, 22, 40, 7, 111],⟨areaIndex (6,7,8),true,(13129/100000)⟩⟩, .regular ⟨.polynomial 52,[8, 112],⟨areaIndex (0,5,9),true,(141107/200000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 113],⟨areaIndex (1,5,9),true,(141107/200000)⟩⟩, .regular ⟨.polynomial 54,[136, 15],⟨areaIndex (2,3,5),true,(720909/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[23, 64, 122],⟨areaIndex (0,4,7),true,(97751/250000)⟩⟩, .regular ⟨.polynomial 56,[167, 25, 12],⟨areaIndex (0,5,7),true,(414883/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(414883/1000000)⟩, ⟨areaIndex (0,4,7),true,(97751/250000)⟩, ⟨areaIndex (2,3,5),true,(720909/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(141107/200000)⟩, ⟨areaIndex (0,5,9),true,(141107/200000)⟩, ⟨areaIndex (6,7,8),true,(13129/100000)⟩,
   ⟨areaIndex (2,6,8),true,(8647/50000)⟩, ⟨areaIndex (1,5,8),false,(119023/250000)⟩, ⟨areaIndex (1,2,8),true,(54431/200000)⟩,
   ⟨areaIndex (0,8,9),true,(397479/1000000)⟩, ⟨areaIndex (0,5,8),false,(27557/62500)⟩, ⟨areaIndex (0,1,8),true,(55233/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[168, 24, 121],⟨areaIndex (0,5,8),true,(308623/1000000)⟩⟩, .regular ⟨.polynomial 58,[27, 166, 118],⟨areaIndex (0,6,9),true,(201099/500000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 160, 146],⟨areaIndex (1,2,4),true,(91631/200000)⟩⟩, .regular ⟨.polynomial 3,[44, 159, 145],⟨areaIndex (1,2,5),true,(212789/500000)⟩⟩,
   .regular ⟨.polynomial 5,[160, 44, 17],⟨areaIndex (1,5,7),true,(421193/1000000)⟩⟩, .regular ⟨.polynomial 59,[161, 44, 126],⟨areaIndex (1,5,8),true,(163607/500000)⟩⟩,
   .regular ⟨.polynomial 60,[150, 12, 132],⟨areaIndex (2,4,6),true,(17947/50000)⟩⟩, .regular ⟨.polynomial 61,[152, 145, 41],⟨areaIndex (2,4,9),true,(335039/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[24, 146, 41],⟨areaIndex (2,5,9),true,(72249/200000)⟩⟩, .regular ⟨.polynomial 63,[29, 147, 126],⟨areaIndex (2,6,9),true,(300379/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[143, 83, 28],⟨areaIndex (3,5,7),true,(343459/1000000)⟩⟩, .regular ⟨.polynomial 65,[137, 135, 16],⟨areaIndex (4,6,7),true,(31729/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(31729/100000)⟩, ⟨areaIndex (3,5,7),true,(343459/1000000)⟩, ⟨areaIndex (2,6,9),true,(300379/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(72249/200000)⟩, ⟨areaIndex (2,4,9),true,(335039/1000000)⟩, ⟨areaIndex (2,4,6),true,(17947/50000)⟩,
   ⟨areaIndex (1,5,8),true,(163607/500000)⟩, ⟨areaIndex (1,5,7),true,(421193/1000000)⟩, ⟨areaIndex (1,2,5),true,(212789/500000)⟩,
   ⟨areaIndex (1,2,4),true,(91631/200000)⟩, ⟨areaIndex (0,6,9),true,(201099/500000)⟩, ⟨areaIndex (0,5,8),true,(308623/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 66,[138, 39, 54],⟨areaIndex (4,6,9),true,(188791/500000)⟩⟩, .regular ⟨.polynomial 9,[173, 155, 169, 15, 120],⟨areaIndex (3,5,6),true,(88189/500000)⟩⟩,
   .regular ⟨.polynomial 67,[172, 32, 8, 138, 43],⟨areaIndex (4,5,8),true,(20833/200000)⟩⟩, .regular ⟨.polynomial 12,[184, 132, 180, 2, 47],⟨areaIndex (4,7,9),true,(154649/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 181, 8, 33, 178, 17, 120],⟨areaIndex (0,2,7),true,(66603/500000)⟩⟩, .regular ⟨.polynomial 69,[135, 14, 154, 74, 8, 175, 121],⟨areaIndex (2,5,8),true,(186529/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[192, 174, 11, 198, 189, 14, 123],⟨areaIndex (0,2,6),true,(63831/250000)⟩⟩, .regular ⟨.polynomial 20,[190, 14, 7, 199, 20, 175, 124],⟨areaIndex (0,6,7),true,(229301/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[191, 172, 7, 37, 18, 76, 133],⟨areaIndex (1,6,7),true,(3651/15625)⟩⟩, .regular ⟨.polynomial 71,[21, 165, 39, 195, 20, 166, 120],⟨areaIndex (0,7,8),true,(115999/500000)⟩⟩,
   .regular ⟨.polynomial 72,[17, 166, 40, 19, 16, 167, 121],⟨areaIndex (1,7,8),true,(23293/100000)⟩⟩, .regular ⟨.polynomial 22,[12, 167, 41, 174, 156, 168, 122],⟨areaIndex (3,7,8),true,(80083/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(80083/500000)⟩, ⟨areaIndex (1,7,8),true,(23293/100000)⟩, ⟨areaIndex (0,7,8),true,(115999/500000)⟩,
   ⟨areaIndex (1,6,7),true,(3651/15625)⟩, ⟨areaIndex (0,6,7),true,(229301/1000000)⟩, ⟨areaIndex (0,2,6),true,(63831/250000)⟩,
   ⟨areaIndex (2,5,8),true,(186529/1000000)⟩, ⟨areaIndex (0,2,7),true,(66603/500000)⟩, ⟨areaIndex (4,7,9),true,(154649/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(20833/200000)⟩, ⟨areaIndex (3,5,6),true,(88189/500000)⟩, ⟨areaIndex (4,6,9),true,(188791/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[157, 16, 142, 175, 72, 168, 123],⟨areaIndex (3,8,9),true,(183209/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 15, 143, 6, 34, 167, 136],⟨areaIndex (2,6,8),true,(174307/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[20, 164, 144, 64, 29, 165, 48],⟨areaIndex (2,5,7),true,(84043/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 183, 184, 169, 189, 158, 135],⟨areaIndex (5,6,9),true,(134491/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[179, 46, 173, 161, 176, 13, 40],⟨areaIndex (3,4,7),true,(93529/500000)⟩⟩, .regular ⟨.polynomial 30,[26, 147, 173, 32, 187, 20, 125],⟨areaIndex (1,2,8),true,(56271/200000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 198, 172],⟨areaIndex (0,2,5),true,(110331/250000)⟩⟩, .regular ⟨.polynomial 33,[56, 9, 155],⟨areaIndex (0,4,7),true,(104859/250000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 145, 16],⟨areaIndex (0,7,9),false,(76513/250000)⟩⟩, .regular ⟨.polynomial 34,[13, 198, 150],⟨areaIndex (0,6,9),true,(415301/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 192, 178],⟨areaIndex (1,2,4),true,(93471/200000)⟩⟩, .regular ⟨.polynomial 39,[193, 12, 159],⟨areaIndex (1,4,7),true,(41893/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(41893/100000)⟩, ⟨areaIndex (1,2,4),true,(93471/200000)⟩, ⟨areaIndex (0,6,9),true,(415301/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(76513/250000)⟩, ⟨areaIndex (0,4,7),true,(104859/250000)⟩, ⟨areaIndex (0,2,5),true,(110331/250000)⟩,
   ⟨areaIndex (1,2,8),true,(56271/200000)⟩, ⟨areaIndex (3,4,7),true,(93529/500000)⟩, ⟨areaIndex (5,6,9),true,(134491/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(84043/500000)⟩, ⟨areaIndex (2,6,8),true,(174307/1000000)⟩, ⟨areaIndex (3,8,9),true,(183209/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[192, 15, 49],⟨areaIndex (1,5,7),true,(432349/1000000)⟩⟩, .regular ⟨.polynomial 42,[14, 189, 153],⟨areaIndex (1,8,9),true,(41893/100000)⟩⟩,
   .regular ⟨.polynomial 43,[182, 20, 23],⟨areaIndex (2,4,5),true,(191847/500000)⟩⟩, .regular ⟨.polynomial 47,[172, 14, 157],⟨areaIndex (3,5,9),true,(369209/1000000)⟩⟩,
   .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [28, 76] ⟨areaIndex (1,4,6),true,(135469/1000000)⟩, .regular ⟨.polynomial 50,[43],⟨areaIndex (3,4,5),false,(279091/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,3,4),false,(308153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[157, 174, 211, 214, 226, 8, 39],⟨areaIndex (1,2,6),true,(128031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[158, 175, 212, 215, 61, 8, 7],⟨areaIndex (1,6,7),true,(51099/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[159, 176, 213, 216, 56, 203, 39],⟨areaIndex (1,6,8),true,(37763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[159, 30, 211, 14, 229, 11, 208],⟨areaIndex (1,2,7),true,(33139/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, true⟩,[57, 168, 71, 215, 158, 70],⟨areaIndex (0,6,9),false,(642807/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(642807/1000000)⟩, ⟨areaIndex (1,2,7),true,(33139/250000)⟩, ⟨areaIndex (1,6,8),true,(37763/250000)⟩,
   ⟨areaIndex (1,6,7),true,(51099/200000)⟩, ⟨areaIndex (1,2,6),true,(128031/500000)⟩, ⟨areaIndex (2,3,4),false,(308153/500000)⟩,
   ⟨areaIndex (3,4,5),false,(279091/1000000)⟩, ⟨areaIndex (1,4,6),true,(135469/1000000)⟩, ⟨areaIndex (3,5,9),true,(369209/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(191847/500000)⟩, ⟨areaIndex (1,8,9),true,(41893/100000)⟩, ⟨areaIndex (1,5,7),true,(432349/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[0, 165, 213, 28, 160, 159],⟨areaIndex (0,5,7),false,(655407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[1, 166, 214, 29, 230, 8, 153],⟨areaIndex (1,4,7),false,(578979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[2, 167, 215, 30, 230, 153, 152],⟨areaIndex (1,5,7),false,(173551/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,6, false⟩,[3, 168, 216, 31, 230, 152],⟨areaIndex (1,6,7),false,(59859/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[4, 169, 217, 32, 221, 39],⟨areaIndex (4,7,9),true,(77517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[5, 170, 218, 33, 57, 25],⟨areaIndex (5,7,9),true,(121533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[161, 196, 210, 10, 16, 191, 172],⟨areaIndex (6,8,9),true,(154361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,2,4, true⟩,[160, 186, 211, 14, 163, 154],⟨areaIndex (2,4,6),false,(273851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[6, 180, 33, 214, 232, 169, 23],⟨areaIndex (0,8,9),false,(630487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[7, 181, 34, 215, 7],⟨areaIndex (1,7,8),false,(392979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[8, 182, 35, 216, 219, 29],⟨areaIndex (3,4,8),true,(23877/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[9, 183, 36, 217, 216, 6],⟨areaIndex (4,8,9),true,(68189/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(68189/500000)⟩, ⟨areaIndex (3,4,8),true,(23877/200000)⟩, ⟨areaIndex (1,7,8),false,(392979/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(630487/1000000)⟩, ⟨areaIndex (2,4,6),false,(273851/500000)⟩, ⟨areaIndex (6,8,9),true,(154361/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(121533/1000000)⟩, ⟨areaIndex (4,7,9),true,(77517/500000)⟩, ⟨areaIndex (1,6,7),false,(59859/125000)⟩,
   ⟨areaIndex (1,5,7),false,(173551/250000)⟩, ⟨areaIndex (1,4,7),false,(578979/1000000)⟩, ⟨areaIndex (0,5,7),false,(655407/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[164, 7, 212, 24, 239, 231, 26],⟨areaIndex (0,6,7),true,(248379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[165, 8, 213, 25, 237, 174],⟨areaIndex (0,7,9),false,(280963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[166, 2, 24, 220, 243, 231],⟨areaIndex (0,4,8),true,(23709/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[167, 3, 25, 221, 242, 234, 29],⟨areaIndex (0,6,8),true,(127493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[168, 4, 26, 222, 173, 21, 211],⟨areaIndex (2,3,8),false,(286159/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[72, 186, 19, 221, 241, 176, 8],⟨areaIndex (0,6,9),false,(79989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[167, 183, 218, 21, 60, 187, 184],⟨areaIndex (5,7,8),true,(3111/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[24, 38, 212, 215, 250, 249, 248],⟨areaIndex (0,1,7),true,(22109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[25, 39, 213, 216, 113, 204],⟨areaIndex (3,5,7),false,(154809/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[26, 40, 214, 217, 168, 27],⟨areaIndex (4,5,7),false,(83399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[5, 46, 209, 218, 212, 56, 191],⟨areaIndex (5,6,7),true,(26637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 8,2,5, false⟩,[15, 197, 45, 215, 170, 213],⟨areaIndex (2,5,8),false,(42349/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(42349/125000)⟩, ⟨areaIndex (5,6,7),true,(26637/250000)⟩, ⟨areaIndex (4,5,7),false,(83399/200000)⟩,
   ⟨areaIndex (3,5,7),false,(154809/250000)⟩, ⟨areaIndex (0,1,7),true,(22109/200000)⟩, ⟨areaIndex (5,7,8),true,(3111/25000)⟩,
   ⟨areaIndex (0,6,9),false,(79989/125000)⟩, ⟨areaIndex (2,3,8),false,(286159/500000)⟩, ⟨areaIndex (0,6,8),true,(127493/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(23709/250000)⟩, ⟨areaIndex (0,7,9),false,(280963/1000000)⟩, ⟨areaIndex (0,6,7),true,(248379/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 5, 48, 205, 254, 252, 4],⟨areaIndex (0,1,8),true,(348/3125)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 6, 197, 58, 247, 42, 56],⟨areaIndex (0,2,8),true,(30337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[4, 7, 198, 59, 188, 25],⟨areaIndex (0,5,8),false,(27123/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 8, 199, 60, 40, 71, 28],⟨areaIndex (1,2,8),true,(148909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[6, 9, 200, 61, 181, 25],⟨areaIndex (1,5,8),false,(468921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[173, 195, 17, 62, 65, 6, 194],⟨areaIndex (6,7,8),true,(138047/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 195],⟨areaIndex (0,5,9),true,(353199/500000)⟩⟩, .regular ⟨.polynomial 54,[218, 12],⟨areaIndex (2,3,5),true,(72429/100000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 17, 224],⟨areaIndex (0,2,4),true,(245603/500000)⟩⟩, .regular ⟨.polynomial 55,[18, 59, 205],⟨areaIndex (0,4,7),true,(209917/500000)⟩⟩,
   .regular ⟨.polynomial 56,[250, 21, 11],⟨areaIndex (0,5,7),true,(447927/1000000)⟩⟩, .regular ⟨.polynomial 57,[251, 19, 204],⟨areaIndex (0,5,8),true,(313493/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(313493/1000000)⟩, ⟨areaIndex (0,5,7),true,(447927/1000000)⟩, ⟨areaIndex (0,4,7),true,(209917/500000)⟩,
   ⟨areaIndex (0,2,4),true,(245603/500000)⟩, ⟨areaIndex (2,3,5),true,(72429/100000)⟩, ⟨areaIndex (0,5,9),true,(353199/500000)⟩,
   ⟨areaIndex (6,7,8),true,(138047/1000000)⟩, ⟨areaIndex (1,5,8),false,(468921/1000000)⟩, ⟨areaIndex (1,2,8),true,(148909/500000)⟩,
   ⟨areaIndex (0,5,8),false,(27123/62500)⟩, ⟨areaIndex (0,2,8),true,(30337/100000)⟩, ⟨areaIndex (0,1,8),true,(348/3125)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 58,[23, 249, 201],⟨areaIndex (0,6,9),true,(434379/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 243, 229],⟨areaIndex (1,2,4),true,(241909/500000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 242, 228],⟨areaIndex (1,2,5),true,(221031/500000)⟩⟩, .regular ⟨.polynomial 79,[46, 243, 218],⟨areaIndex (1,4,5),true,(321469/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[244, 43, 17],⟨areaIndex (1,5,7),true,(455043/1000000)⟩⟩, .regular ⟨.polynomial 59,[245, 43, 210],⟨areaIndex (1,5,8),true,(84263/250000)⟩⟩,
   .regular ⟨.polynomial 61,[235, 228, 37],⟨areaIndex (2,4,9),true,(170517/500000)⟩⟩, .regular ⟨.polynomial 62,[64, 229, 37],⟨areaIndex (2,5,9),true,(382619/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[225, 68, 25],⟨areaIndex (3,5,7),true,(188803/500000)⟩⟩, .regular ⟨.polynomial 65,[219, 217, 15],⟨areaIndex (4,6,7),true,(324047/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[220, 34, 39],⟨areaIndex (4,6,9),true,(383739/1000000)⟩⟩, .regular ⟨.polynomial 9,[255, 237, 251, 15, 202],⟨areaIndex (3,5,6),true,(11049/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(11049/62500)⟩, ⟨areaIndex (4,6,9),true,(383739/1000000)⟩, ⟨areaIndex (4,6,7),true,(324047/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(188803/500000)⟩, ⟨areaIndex (2,5,9),true,(382619/1000000)⟩, ⟨areaIndex (2,4,9),true,(170517/500000)⟩,
   ⟨areaIndex (1,5,8),true,(84263/250000)⟩, ⟨areaIndex (1,5,7),true,(455043/1000000)⟩, ⟨areaIndex (1,4,5),true,(321469/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(221031/500000)⟩, ⟨areaIndex (1,2,4),true,(241909/500000)⟩, ⟨areaIndex (0,6,9),true,(434379/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 80,[55, 25, 252, 2, 44],⟨areaIndex (4,5,6),true,(93073/1000000)⟩⟩, .regular ⟨.polynomial 67,[255, 30, 7, 221, 39],⟨areaIndex (4,5,8),true,(109213/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[267, 215, 263, 3, 32],⟨areaIndex (4,7,9),true,(15663/100000)⟩⟩, .regular ⟨.polynomial 81,[13, 267, 60, 278, 12, 270, 204],⟨areaIndex (0,2,6),true,(265861/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 265, 9, 32, 262, 18, 204],⟨areaIndex (0,2,7),true,(70047/500000)⟩⟩, .regular ⟨.polynomial 69,[219, 15, 238, 13, 9, 259, 205],⟨areaIndex (2,5,8),true,(195941/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[273, 254, 7, 34, 17, 66, 215],⟨areaIndex (1,6,7),true,(264781/1000000)⟩⟩, .regular ⟨.polynomial 71,[20, 247, 36, 22, 19, 248, 202],⟨areaIndex (0,7,8),true,(245729/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[15, 248, 37, 18, 14, 249, 203],⟨areaIndex (1,7,8),true,(24933/100000)⟩⟩, .regular ⟨.polynomial 22,[12, 249, 38, 256, 238, 250, 204],⟨areaIndex (3,7,8),true,(168443/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[239, 15, 224, 257, 66, 250, 205],⟨areaIndex (3,8,9),true,(187987/1000000)⟩⟩, .regular ⟨.polynomial 82,[289, 9, 280, 265, 287, 48, 213],⟨areaIndex (0,4,8),true,(23821/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(23821/250000)⟩, ⟨areaIndex (3,8,9),true,(187987/1000000)⟩, ⟨areaIndex (3,7,8),true,(168443/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(24933/100000)⟩, ⟨areaIndex (0,7,8),true,(245729/1000000)⟩, ⟨areaIndex (1,6,7),true,(264781/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(195941/1000000)⟩, ⟨areaIndex (0,2,7),true,(70047/500000)⟩, ⟨areaIndex (0,2,6),true,(265861/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15663/100000)⟩, ⟨areaIndex (4,5,8),true,(109213/1000000)⟩, ⟨areaIndex (4,5,6),true,(93073/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[17, 264, 265, 250, 270, 11, 216],⟨areaIndex (5,6,9),true,(67609/500000)⟩⟩, .regular ⟨.polynomial 74,[260, 42, 254, 242, 257, 11, 37],⟨areaIndex (3,4,7),true,(48319/250000)⟩⟩,
   .regular ⟨.polynomial 83,[36, 2, 254],⟨areaIndex (0,2,4),true,(245827/500000)⟩⟩, .regular ⟨.polynomial 75,[11, 279, 253],⟨areaIndex (0,2,5),true,(451861/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 8, 236],⟨areaIndex (0,4,7),true,(434013/1000000)⟩⟩, .regular ⟨.polynomial 38,[72, 269, 16],⟨areaIndex (1,4,5),true,(160771/500000)⟩⟩,
   .regular ⟨.polynomial 39,[272, 9, 238],⟨areaIndex (1,4,7),true,(43533/100000)⟩⟩, .regular ⟨.polynomial 40,[271, 12, 44],⟨areaIndex (1,5,7),true,(464329/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 268, 232],⟨areaIndex (1,8,9),true,(43533/100000)⟩⟩, .regular ⟨.polynomial 84,[265, 262, 7],⟨areaIndex (2,3,4),true,(94819/250000)⟩⟩,
   .regular ⟨.polynomial 43,[262, 16, 20],⟨areaIndex (2,4,5),true,(199077/500000)⟩⟩, .regular ⟨.polynomial 43,[218, 263, 21],⟨areaIndex (2,5,8),false,(33471/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(33471/100000)⟩, ⟨areaIndex (2,4,5),true,(199077/500000)⟩, ⟨areaIndex (2,3,4),true,(94819/250000)⟩,
   ⟨areaIndex (1,8,9),true,(43533/100000)⟩, ⟨areaIndex (1,5,7),true,(464329/1000000)⟩, ⟨areaIndex (1,4,7),true,(43533/100000)⟩,
   ⟨areaIndex (1,4,5),true,(160771/500000)⟩, ⟨areaIndex (0,4,7),true,(434013/1000000)⟩, ⟨areaIndex (0,2,5),true,(451861/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(245827/500000)⟩, ⟨areaIndex (3,4,7),true,(48319/250000)⟩, ⟨areaIndex (5,6,9),true,(67609/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[253, 13, 238],⟨areaIndex (3,5,9),true,(373987/1000000)⟩⟩, .regular ⟨.polynomial 85,[23, 245, 54],⟨areaIndex (4,5,7),true,(326653/1000000)⟩⟩,
   .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [28, 72] ⟨areaIndex (1,4,6),true,(17581/125000)⟩, .regular ⟨.polynomial 50,[43],⟨areaIndex (3,4,5),false,(27571/100000)⟩⟩,
   .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(300923/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[239, 28, 293, 296, 57, 10, 9],⟨areaIndex (1,6,7),true,(33383/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[240, 29, 294, 297, 53, 284, 36],⟨areaIndex (1,6,8),true,(153531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[240, 28, 292, 14, 310, 41, 289],⟨areaIndex (1,2,7),true,(26859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, true⟩,[53, 249, 64, 296, 239, 71],⟨areaIndex (0,6,9),false,(319011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[54, 250, 65, 297, 309, 52],⟨areaIndex (1,5,6),false,(210739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[241, 21, 45, 298, 313, 43, 292],⟨areaIndex (1,2,6),true,(132637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[2, 248, 296, 70, 302, 244],⟨areaIndex (0,4,7),false,(609999/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(609999/1000000)⟩, ⟨areaIndex (1,2,6),true,(132637/500000)⟩, ⟨areaIndex (1,5,6),false,(210739/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(319011/500000)⟩, ⟨areaIndex (1,2,7),true,(26859/200000)⟩, ⟨areaIndex (1,6,8),true,(153531/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(33383/125000)⟩, ⟨areaIndex (2,3,4),false,(300923/500000)⟩, ⟨areaIndex (3,4,5),false,(27571/100000)⟩,
   ⟨areaIndex (1,4,6),true,(17581/125000)⟩, ⟨areaIndex (4,5,7),true,(326653/1000000)⟩, ⟨areaIndex (3,5,9),true,(373987/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[3, 249, 297, 71, 244, 243],⟨areaIndex (0,5,7),false,(653721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[4, 250, 298, 72, 314, 10, 237],⟨areaIndex (1,4,7),false,(576049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[5, 251, 299, 73, 314, 4, 236],⟨areaIndex (1,5,7),false,(34609/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,6, false⟩,[6, 252, 300, 74, 314, 236],⟨areaIndex (1,6,7),false,(119317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[7, 253, 301, 75, 305, 41],⟨areaIndex (4,7,9),true,(78547/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[8, 254, 302, 76, 58, 28],⟨areaIndex (5,7,9),true,(30669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[245, 280, 294, 7, 21, 275, 256],⟨areaIndex (6,8,9),true,(156327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[5, 263, 34, 297, 315, 252, 77],⟨areaIndex (0,8,9),false,(625167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[6, 264, 35, 298, 6],⟨areaIndex (1,7,8),false,(390049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[7, 265, 36, 299, 302, 31],⟨areaIndex (3,4,8),true,(30249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[8, 266, 37, 300, 299, 5],⟨areaIndex (4,8,9),true,(34351/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[247, 6, 295, 28, 322, 314, 58],⟨areaIndex (0,6,7),true,(264019/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(264019/1000000)⟩, ⟨areaIndex (4,8,9),true,(34351/250000)⟩, ⟨areaIndex (3,4,8),true,(30249/250000)⟩,
   ⟨areaIndex (1,7,8),false,(390049/1000000)⟩, ⟨areaIndex (0,8,9),false,(625167/1000000)⟩, ⟨areaIndex (6,8,9),true,(156327/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(30669/250000)⟩, ⟨areaIndex (4,7,9),true,(78547/500000)⟩, ⟨areaIndex (1,6,7),false,(119317/250000)⟩,
   ⟨areaIndex (1,5,7),false,(34609/50000)⟩, ⟨areaIndex (1,4,7),false,(576049/1000000)⟩, ⟨areaIndex (0,5,7),false,(653721/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[248, 7, 296, 29, 320, 257],⟨areaIndex (0,7,9),false,(262029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[249, 2, 28, 303, 324, 316, 60],⟨areaIndex (0,6,8),true,(25907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[250, 3, 29, 304, 255, 21, 293],⟨areaIndex (2,3,8),false,(70451/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[12, 76, 21, 303, 33, 25],⟨areaIndex (4,5,6),true,(93383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[71, 269, 21, 304, 324, 259, 8],⟨areaIndex (0,6,9),false,(635183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[250, 266, 301, 23, 59, 270, 267],⟨areaIndex (5,7,8),true,(125761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[25, 40, 295, 298, 333, 332, 331],⟨areaIndex (0,1,7),true,(110967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[26, 41, 296, 299, 71, 32],⟨areaIndex (2,5,7),true,(34689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[27, 42, 297, 300, 197, 288],⟨areaIndex (3,5,7),false,(306161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[28, 43, 298, 301, 252, 29],⟨areaIndex (4,5,7),false,(413591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[7, 48, 293, 302, 296, 58, 275],⟨areaIndex (5,6,7),true,(4273/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 5, 49, 288, 337, 335, 4],⟨areaIndex (0,1,8),true,(559/5000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(559/5000)⟩, ⟨areaIndex (5,6,7),true,(4273/40000)⟩, ⟨areaIndex (4,5,7),false,(413591/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(306161/500000)⟩, ⟨areaIndex (2,5,7),true,(34689/200000)⟩, ⟨areaIndex (0,1,7),true,(110967/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125761/1000000)⟩, ⟨areaIndex (0,6,9),false,(635183/1000000)⟩, ⟨areaIndex (4,5,6),true,(93383/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(70451/125000)⟩, ⟨areaIndex (0,6,8),true,(25907/200000)⟩, ⟨areaIndex (0,7,9),false,(262029/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 6, 280, 58, 45, 44, 55],⟨areaIndex (0,2,8),true,(317097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 7, 281, 59, 271, 24],⟨areaIndex (0,5,8),false,(215273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 8, 282, 60, 72, 71, 30],⟨areaIndex (1,2,8),true,(309779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 9, 283, 61, 264, 24],⟨areaIndex (1,5,8),false,(465359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[256, 278, 17, 62, 66, 5, 277],⟨areaIndex (6,7,8),true,(139397/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 278],⟨areaIndex (0,5,9),true,(28267/40000)⟩⟩,
   .regular ⟨.polynomial 54,[301, 12],⟨areaIndex (2,3,5),true,(725611/1000000)⟩⟩, .regular ⟨.polynomial 78,[6, 55, 307],⟨areaIndex (0,2,4),true,(505381/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[332, 20, 9],⟨areaIndex (0,5,7),true,(115961/250000)⟩⟩, .regular ⟨.polynomial 57,[333, 19, 286],⟨areaIndex (0,5,8),true,(63107/200000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 331, 283],⟨areaIndex (0,6,9),true,(450019/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 325, 311],⟨areaIndex (1,2,4),true,(495779/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(495779/1000000)⟩, ⟨areaIndex (0,6,9),true,(450019/1000000)⟩, ⟨areaIndex (0,5,8),true,(63107/200000)⟩,
   ⟨areaIndex (0,5,7),true,(115961/250000)⟩, ⟨areaIndex (0,2,4),true,(505381/1000000)⟩, ⟨areaIndex (2,3,5),true,(725611/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(28267/40000)⟩, ⟨areaIndex (6,7,8),true,(139397/1000000)⟩, ⟨areaIndex (1,5,8),false,(465359/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(309779/1000000)⟩, ⟨areaIndex (0,5,8),false,(215273/500000)⟩, ⟨areaIndex (0,2,8),true,(317097/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 3,[37, 324, 310],⟨areaIndex (1,2,5),true,(225637/500000)⟩⟩, .regular ⟨.polynomial 79,[46, 325, 21],⟨areaIndex (1,4,5),true,(327031/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[326, 44, 15],⟨areaIndex (1,5,7),true,(466889/1000000)⟩⟩, .regular ⟨.polynomial 59,[327, 44, 292],⟨areaIndex (1,5,8),true,(339531/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[317, 310, 35],⟨areaIndex (2,4,9),true,(171547/500000)⟩⟩, .regular ⟨.polynomial 62,[21, 311, 35],⟨areaIndex (2,5,9),true,(389121/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[307, 68, 24],⟨areaIndex (3,5,7),true,(96801/250000)⟩⟩, .regular ⟨.polynomial 65,[301, 299, 14],⟨areaIndex (4,6,7),true,(325397/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[302, 33, 37],⟨areaIndex (4,6,9),true,(386731/1000000)⟩⟩, .regular ⟨.polynomial 9,[337, 319, 333, 14, 284],⟨areaIndex (3,5,6),true,(88471/500000)⟩⟩,
   .regular ⟨.polynomial 80,[55, 23, 334, 2, 42],⟨areaIndex (4,5,6),true,(94887/1000000)⟩⟩, .regular ⟨.polynomial 86,[28, 42, 344, 64, 47],⟨areaIndex (1,7,9),true,(94947/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(94947/1000000)⟩, ⟨areaIndex (4,5,6),true,(94887/1000000)⟩, ⟨areaIndex (3,5,6),true,(88471/500000)⟩,
   ⟨areaIndex (4,6,9),true,(386731/1000000)⟩, ⟨areaIndex (4,6,7),true,(325397/1000000)⟩, ⟨areaIndex (3,5,7),true,(96801/250000)⟩,
   ⟨areaIndex (2,5,9),true,(389121/1000000)⟩, ⟨areaIndex (2,4,9),true,(171547/500000)⟩, ⟨areaIndex (1,5,8),true,(339531/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(466889/1000000)⟩, ⟨areaIndex (1,4,5),true,(327031/1000000)⟩, ⟨areaIndex (1,2,5),true,(225637/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 67,[338, 30, 8, 304, 39],⟨areaIndex (4,5,8),true,(5547/50000)⟩⟩, .regular ⟨.polynomial 12,[350, 298, 346, 4, 32],⟨areaIndex (4,7,9),true,(79117/500000)⟩⟩,
   .regular ⟨.polynomial 81,[14, 350, 63, 361, 13, 353, 287],⟨areaIndex (0,2,6),true,(54619/200000)⟩⟩, .regular ⟨.polynomial 68,[15, 348, 10, 32, 345, 70, 287],⟨areaIndex (0,2,7),true,(3583/25000)⟩⟩,
   .regular ⟨.polynomial 69,[302, 16, 321, 14, 10, 342, 288],⟨areaIndex (2,5,8),true,(99851/500000)⟩⟩, .regular ⟨.polynomial 70,[356, 5, 8, 34, 18, 70, 298],⟨areaIndex (1,6,7),true,(140689/500000)⟩⟩,
   .regular ⟨.polynomial 71,[21, 330, 36, 22, 20, 331, 285],⟨areaIndex (0,7,8),true,(253369/1000000)⟩⟩, .regular ⟨.polynomial 72,[16, 331, 37, 19, 15, 332, 286],⟨areaIndex (1,7,8),true,(255803/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 332, 38, 70, 321, 333, 287],⟨areaIndex (3,7,8),true,(43003/250000)⟩⟩, .regular ⟨.polynomial 23,[322, 16, 307, 71, 68, 333, 288],⟨areaIndex (3,8,9),true,(189899/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[372, 9, 363, 348, 370, 48, 296],⟨areaIndex (0,4,8),true,(47867/500000)⟩⟩, .regular ⟨.polynomial 27,[18, 347, 348, 333, 353, 12, 299],⟨areaIndex (5,6,9),true,(135683/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(135683/1000000)⟩, ⟨areaIndex (0,4,8),true,(47867/500000)⟩, ⟨areaIndex (3,8,9),true,(189899/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(43003/250000)⟩, ⟨areaIndex (1,7,8),true,(255803/1000000)⟩, ⟨areaIndex (0,7,8),true,(253369/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(140689/500000)⟩, ⟨areaIndex (2,5,8),true,(99851/500000)⟩, ⟨areaIndex (0,2,7),true,(3583/25000)⟩,
   ⟨areaIndex (0,2,6),true,(54619/200000)⟩, ⟨areaIndex (4,7,9),true,(79117/500000)⟩, ⟨areaIndex (4,5,8),true,(5547/50000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 74,[74, 42, 337, 325, 340, 11, 72],⟨areaIndex (3,4,7),true,(199171/1000000)⟩⟩, .regular ⟨.polynomial 83,[36, 2, 337],⟨areaIndex (0,2,4),true,(505831/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 362, 336],⟨areaIndex (0,2,5),true,(91819/200000)⟩⟩, .regular ⟨.polynomial 33,[4, 8, 319],⟨areaIndex (0,4,7),true,(442103/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[73, 352, 17],⟨areaIndex (1,4,5),true,(65707/200000)⟩⟩, .regular ⟨.polynomial 39,[355, 9, 321],⟨areaIndex (1,4,7),true,(441803/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[0, 18, 16],⟨areaIndex (1,4,9),true,(86873/125000)⟩⟩, .regular ⟨.polynomial 42,[11, 19, 315],⟨areaIndex (1,8,9),true,(71/160)⟩⟩,
   .regular ⟨.polynomial 84,[348, 345, 7],⟨areaIndex (2,3,4),true,(385171/1000000)⟩⟩, .regular ⟨.polynomial 43,[345, 16, 20],⟨areaIndex (2,4,5),true,(201821/500000)⟩⟩,
   .regular ⟨.polynomial 43,[301, 346, 21],⟨areaIndex (2,5,8),false,(332983/1000000)⟩⟩, .regular ⟨.polynomial 47,[336, 13, 321],⟨areaIndex (3,5,9),true,(375899/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(375899/1000000)⟩, ⟨areaIndex (2,5,8),false,(332983/1000000)⟩, ⟨areaIndex (2,4,5),true,(201821/500000)⟩,
   ⟨areaIndex (2,3,4),true,(385171/1000000)⟩, ⟨areaIndex (1,8,9),true,(71/160)⟩, ⟨areaIndex (1,4,9),true,(86873/125000)⟩,
   ⟨areaIndex (1,4,7),true,(441803/1000000)⟩, ⟨areaIndex (1,4,5),true,(65707/200000)⟩, ⟨areaIndex (0,4,7),true,(442103/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(91819/200000)⟩, ⟨areaIndex (0,2,4),true,(505831/1000000)⟩, ⟨areaIndex (3,4,7),true,(199171/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 85,[23, 328, 54],⟨areaIndex (4,5,7),true,(329701/1000000)⟩⟩, .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [29, 71] ⟨areaIndex (1,4,6),true,(71083/500000)⟩,
   .regular ⟨.polynomial 50,[43],⟨areaIndex (3,4,5),false,(274389/1000000)⟩⟩, .regular ⟨.polynomial 51,[5],⟨areaIndex (2,3,4),false,(298179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[322, 29, 376, 379, 52, 366, 36],⟨areaIndex (1,6,8),true,(154289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[322, 27, 374, 13, 392, 41, 371],⟨areaIndex (1,2,7),true,(135559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,0,9, true⟩,[52, 331, 64, 378, 321, 70],⟨areaIndex (0,6,9),false,(634949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[53, 332, 65, 379, 391, 51],⟨areaIndex (1,5,6),false,(102371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[323, 20, 45, 380, 395, 43, 374],⟨areaIndex (1,2,6),true,(276187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[2, 330, 378, 69, 384, 326],⟨areaIndex (0,4,7),false,(608691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[3, 331, 379, 70, 326, 325],⟨areaIndex (0,5,7),false,(5221/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[4, 332, 380, 71, 396, 9, 319],⟨areaIndex (1,4,7),false,(574409/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(574409/1000000)⟩, ⟨areaIndex (0,5,7),false,(5221/8000)⟩, ⟨areaIndex (0,4,7),false,(608691/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(276187/1000000)⟩, ⟨areaIndex (1,5,6),false,(102371/500000)⟩, ⟨areaIndex (0,6,9),false,(634949/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(135559/1000000)⟩, ⟨areaIndex (1,6,8),true,(154289/1000000)⟩, ⟨areaIndex (2,3,4),false,(298179/500000)⟩,
   ⟨areaIndex (3,4,5),false,(274389/1000000)⟩, ⟨areaIndex (1,4,6),true,(71083/500000)⟩, ⟨areaIndex (4,5,7),true,(329701/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[5, 333, 381, 72, 396, 4, 318],⟨areaIndex (1,5,7),false,(690041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[6, 334, 382, 73, 386, 40],⟨areaIndex (4,7,9),true,(158293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[7, 335, 383, 74, 56, 26],⟨areaIndex (5,7,9),true,(61689/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[326, 361, 375, 6, 19, 356, 337],⟨areaIndex (6,8,9),true,(19667/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[4, 344, 32, 378, 396, 333, 75],⟨areaIndex (0,8,9),false,(310687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[5, 345, 33, 379, 5],⟨areaIndex (1,7,8),false,(388409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[6, 346, 34, 380, 383, 29],⟨areaIndex (3,4,8),true,(15287/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[7, 347, 35, 381, 24, 5],⟨areaIndex (4,8,9),true,(2763/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[328, 6, 44, 26, 403, 395, 57],⟨areaIndex (0,6,7),true,(137257/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[329, 7, 45, 27, 401, 338],⟨areaIndex (0,7,9),false,(6353/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[330, 2, 26, 384, 405, 397, 59],⟨areaIndex (0,6,8),true,(16401/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[331, 3, 27, 385, 336, 19, 374],⟨areaIndex (2,3,8),false,(69989/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(69989/125000)⟩, ⟨areaIndex (0,6,8),true,(16401/125000)⟩, ⟨areaIndex (0,7,9),false,(6353/25000)⟩,
   ⟨areaIndex (0,6,7),true,(137257/500000)⟩, ⟨areaIndex (4,8,9),true,(2763/20000)⟩, ⟨areaIndex (3,4,8),true,(15287/125000)⟩,
   ⟨areaIndex (1,7,8),false,(388409/1000000)⟩, ⟨areaIndex (0,8,9),false,(310687/500000)⟩, ⟨areaIndex (6,8,9),true,(19667/125000)⟩,
   ⟨areaIndex (5,7,9),true,(61689/500000)⟩, ⟨areaIndex (4,7,9),true,(158293/1000000)⟩, ⟨areaIndex (1,5,7),false,(690041/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,0,7, true⟩,[11, 73, 42, 384, 77, 13],⟨areaIndex (0,6,7),false,(446457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[12, 74, 43, 385, 32, 24],⟨areaIndex (4,5,6),true,(19059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[70, 351, 21, 386, 406, 341, 9],⟨areaIndex (0,6,9),false,(12651/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[332, 348, 51, 45, 59, 352, 349],⟨areaIndex (5,7,8),true,(63047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[24, 39, 377, 380, 415, 414, 413],⟨areaIndex (0,1,7),true,(27783/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[25, 40, 378, 381, 70, 31],⟨areaIndex (2,5,7),true,(176103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[26, 41, 379, 382, 279, 370],⟨areaIndex (3,5,7),false,(60961/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[27, 42, 380, 383, 334, 28],⟨areaIndex (4,5,7),false,(1649/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[8, 47, 375, 384, 378, 58, 357],⟨areaIndex (5,6,7),true,(53471/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 5, 48, 370, 419, 417, 4],⟨areaIndex (0,1,8),true,(6997/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 6, 362, 57, 44, 43, 54],⟨areaIndex (0,2,8),true,(81359/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 7, 363, 58, 353, 24],⟨areaIndex (0,5,8),false,(26819/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(26819/62500)⟩, ⟨areaIndex (0,2,8),true,(81359/250000)⟩, ⟨areaIndex (0,1,8),true,(6997/62500)⟩,
   ⟨areaIndex (5,6,7),true,(53471/500000)⟩, ⟨areaIndex (4,5,7),false,(1649/4000)⟩, ⟨areaIndex (3,5,7),false,(60961/100000)⟩,
   ⟨areaIndex (2,5,7),true,(176103/1000000)⟩, ⟨areaIndex (0,1,7),true,(27783/250000)⟩, ⟨areaIndex (5,7,8),true,(63047/500000)⟩,
   ⟨areaIndex (0,6,9),false,(12651/20000)⟩, ⟨areaIndex (4,5,6),true,(19059/200000)⟩, ⟨areaIndex (0,6,7),false,(446457/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 8, 364, 59, 72, 71, 30],⟨areaIndex (1,2,8),true,(316961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 9, 365, 60, 346, 24],⟨areaIndex (1,5,8),false,(46343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[338, 360, 18, 61, 66, 5, 359],⟨areaIndex (6,7,8),true,(139699/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 360],⟨areaIndex (0,5,9),true,(88349/125000)⟩⟩,
   .regular ⟨.polynomial 54,[383, 12],⟨areaIndex (2,3,5),true,(90743/125000)⟩⟩, .regular ⟨.polynomial 78,[6, 54, 389],⟨areaIndex (0,2,4),true,(51417/100000)⟩⟩,
   .regular ⟨.polynomial 56,[414, 21, 9],⟨areaIndex (0,5,7),true,(59307/125000)⟩⟩, .regular ⟨.polynomial 57,[415, 20, 368],⟨areaIndex (0,5,8),true,(39651/125000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 21, 369],⟨areaIndex (0,5,6),false,(6403/31250)⟩⟩, .regular ⟨.polynomial 58,[24, 414, 366],⟨areaIndex (0,6,9),true,(230257/500000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 408, 394],⟨areaIndex (1,2,4),true,(502961/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 407, 393],⟨areaIndex (1,2,5),true,(462187/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(462187/1000000)⟩, ⟨areaIndex (1,2,4),true,(502961/1000000)⟩, ⟨areaIndex (0,6,9),true,(230257/500000)⟩,
   ⟨areaIndex (0,5,6),false,(6403/31250)⟩, ⟨areaIndex (0,5,8),true,(39651/125000)⟩, ⟨areaIndex (0,5,7),true,(59307/125000)⟩,
   ⟨areaIndex (0,2,4),true,(51417/100000)⟩, ⟨areaIndex (2,3,5),true,(90743/125000)⟩, ⟨areaIndex (0,5,9),true,(88349/125000)⟩,
   ⟨areaIndex (6,7,8),true,(139699/1000000)⟩, ⟨areaIndex (1,5,8),false,(46343/100000)⟩, ⟨areaIndex (1,2,8),true,(316961/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 79,[46, 408, 22],⟨areaIndex (1,4,5),true,(330461/1000000)⟩⟩, .regular ⟨.polynomial 88,[55, 73, 35],⟨areaIndex (1,4,9),true,(695043/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[410, 68, 17],⟨areaIndex (1,5,7),true,(12033/25000)⟩⟩, .regular ⟨.polynomial 59,[411, 46, 376],⟨areaIndex (1,5,8),true,(340289/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[401, 394, 38],⟨areaIndex (2,4,9),true,(344293/1000000)⟩⟩, .regular ⟨.polynomial 62,[23, 395, 38],⟨areaIndex (2,5,9),true,(392481/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[391, 69, 26],⟨areaIndex (3,5,7),true,(195553/500000)⟩⟩, .regular ⟨.polynomial 89,[78, 383, 27],⟨areaIndex (4,5,7),true,(165017/500000)⟩⟩,
   .regular ⟨.polynomial 65,[386, 384, 17],⟨areaIndex (4,6,7),true,(325699/1000000)⟩⟩, .regular ⟨.polynomial 66,[387, 37, 41],⟨areaIndex (4,6,9),true,(194243/500000)⟩⟩,
   .regular ⟨.polynomial 90,[420, 44, 8, 386, 46],⟨areaIndex (4,8,9),true,(138159/1000000)⟩⟩, .regular ⟨.polynomial 9,[423, 405, 419, 18, 370],⟨areaIndex (3,5,6),true,(88491/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(88491/500000)⟩, ⟨areaIndex (4,8,9),true,(138159/1000000)⟩, ⟨areaIndex (4,6,9),true,(194243/500000)⟩,
   ⟨areaIndex (4,6,7),true,(325699/1000000)⟩, ⟨areaIndex (4,5,7),true,(165017/500000)⟩, ⟨areaIndex (3,5,7),true,(195553/500000)⟩,
   ⟨areaIndex (2,5,9),true,(392481/1000000)⟩, ⟨areaIndex (2,4,9),true,(344293/1000000)⟩, ⟨areaIndex (1,5,8),true,(340289/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(12033/25000)⟩, ⟨areaIndex (1,4,9),true,(695043/1000000)⟩, ⟨areaIndex (1,4,5),true,(330461/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 91,[11, 27, 420, 4, 47],⟨areaIndex (4,5,6),true,(47847/500000)⟩⟩, .regular ⟨.polynomial 86,[32, 47, 430, 67, 51],⟨areaIndex (1,7,9),true,(48201/500000)⟩⟩,
   .regular ⟨.polynomial 92,[70, 383, 431, 5, 37],⟨areaIndex (4,7,9),true,(79969/500000)⟩⟩, .regular ⟨.polynomial 67,[425, 35, 11, 391, 45],⟨areaIndex (4,5,8),true,(111669/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[17, 436, 66, 447, 16, 439, 373],⟨areaIndex (0,2,6),true,(277883/1000000)⟩⟩, .regular ⟨.polynomial 68,[18, 434, 12, 36, 431, 73, 373],⟨areaIndex (0,2,7),true,(145173/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[388, 19, 407, 17, 12, 428, 374],⟨areaIndex (2,5,8),true,(50483/250000)⟩⟩, .regular ⟨.polynomial 70,[442, 5, 9, 38, 21, 73, 384],⟨areaIndex (1,6,7),true,(290403/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[25, 416, 40, 26, 24, 417, 371],⟨areaIndex (0,7,8),true,(128937/500000)⟩⟩, .regular ⟨.polynomial 72,[18, 417, 41, 22, 17, 418, 372],⟨areaIndex (1,7,8),true,(65107/250000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 418, 42, 73, 407, 419, 373],⟨areaIndex (3,7,8),true,(174307/1000000)⟩⟩, .regular ⟨.polynomial 23,[408, 18, 393, 74, 71, 419, 374],⟨areaIndex (3,8,9),true,(191459/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(191459/1000000)⟩, ⟨areaIndex (3,7,8),true,(174307/1000000)⟩, ⟨areaIndex (1,7,8),true,(65107/250000)⟩,
   ⟨areaIndex (0,7,8),true,(128937/500000)⟩, ⟨areaIndex (1,6,7),true,(290403/1000000)⟩, ⟨areaIndex (2,5,8),true,(50483/250000)⟩,
   ⟨areaIndex (0,2,7),true,(145173/1000000)⟩, ⟨areaIndex (0,2,6),true,(277883/1000000)⟩, ⟨areaIndex (4,5,8),true,(111669/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(79969/500000)⟩, ⟨areaIndex (1,7,9),true,(48201/500000)⟩, ⟨areaIndex (4,5,6),true,(47847/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 82,[458, 8, 449, 434, 456, 53, 382],⟨areaIndex (0,4,8),true,(47991/500000)⟩⟩, .regular ⟨.polynomial 27,[20, 433, 23, 419, 439, 12, 385],⟨areaIndex (5,6,9),true,(8503/62500)⟩⟩,
   .regular ⟨.polynomial 74,[77, 46, 423, 411, 426, 10, 75],⟨areaIndex (3,4,7),true,(203019/1000000)⟩⟩, .regular ⟨.polynomial 83,[40, 2, 423],⟨areaIndex (0,2,4),true,(257209/500000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 448, 422],⟨areaIndex (0,2,5),true,(463883/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 8, 405],⟨areaIndex (0,4,7),true,(55857/125000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 447, 15],⟨areaIndex (0,4,9),true,(349897/500000)⟩⟩, .regular ⟨.polynomial 38,[77, 439, 18],⟨areaIndex (1,4,5),true,(16543/50000)⟩⟩,
   .regular ⟨.polynomial 39,[442, 10, 408],⟨areaIndex (1,4,7),true,(111607/250000)⟩⟩, .regular ⟨.polynomial 87,[0, 19, 18],⟨areaIndex (1,4,9),true,(43923/62500)⟩⟩,
   .regular ⟨.polynomial 42,[12, 20, 402],⟨areaIndex (1,8,9),true,(44983/100000)⟩⟩, .regular ⟨.polynomial 84,[435, 432, 8],⟨areaIndex (2,3,4),true,(389019/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(389019/1000000)⟩, ⟨areaIndex (1,8,9),true,(44983/100000)⟩, ⟨areaIndex (1,4,9),true,(43923/62500)⟩,
   ⟨areaIndex (1,4,7),true,(111607/250000)⟩, ⟨areaIndex (1,4,5),true,(16543/50000)⟩, ⟨areaIndex (0,4,9),true,(349897/500000)⟩,
   ⟨areaIndex (0,4,7),true,(55857/125000)⟩, ⟨areaIndex (0,2,5),true,(463883/1000000)⟩, ⟨areaIndex (0,2,4),true,(257209/500000)⟩,
   ⟨areaIndex (3,4,7),true,(203019/1000000)⟩, ⟨areaIndex (5,6,9),true,(8503/62500)⟩, ⟨areaIndex (0,4,8),true,(47991/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 43,[432, 17, 20],⟨areaIndex (2,4,5),true,(406601/1000000)⟩⟩, .regular ⟨.polynomial 43,[388, 433, 21],⟨areaIndex (2,5,8),false,(166127/500000)⟩⟩,
   .regular ⟨.polynomial 47,[423, 14, 408],⟨areaIndex (3,5,9),true,(377459/1000000)⟩⟩, .regular ⟨.polynomial 85,[23, 415, 59],⟨areaIndex (4,5,7),true,(330763/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[418, 29, 72],⟨areaIndex (4,6,9),true,(77699/200000)⟩⟩, .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [32, 77] ⟨areaIndex (1,4,6),true,(7141/50000)⟩,
   .regular ⟨.polynomial 50,[49],⟨areaIndex (3,4,5),false,(34257/125000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,3,4),false,(593399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[410, 31, 464, 467, 58, 454, 40],⟨areaIndex (1,6,8),true,(77269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[410, 30, 462, 15, 480, 46, 459],⟨areaIndex (1,2,7),true,(68159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[58, 419, 71, 466, 478, 56],⟨areaIndex (1,5,6),false,(201131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[410, 21, 49, 467, 482, 47, 461],⟨areaIndex (1,2,6),true,(286169/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(286169/1000000)⟩, ⟨areaIndex (1,5,6),false,(201131/1000000)⟩, ⟨areaIndex (1,2,7),true,(68159/500000)⟩,
   ⟨areaIndex (1,6,8),true,(77269/500000)⟩, ⟨areaIndex (2,3,4),false,(593399/1000000)⟩, ⟨areaIndex (3,4,5),false,(34257/125000)⟩,
   ⟨areaIndex (1,4,6),true,(7141/50000)⟩, ⟨areaIndex (4,6,9),true,(77699/200000)⟩, ⟨areaIndex (4,5,7),true,(330763/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(377459/1000000)⟩, ⟨areaIndex (2,5,8),false,(166127/500000)⟩, ⟨areaIndex (2,4,5),true,(406601/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[69, 417, 465, 75, 471, 413],⟨areaIndex (0,4,7),false,(303831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[70, 418, 466, 76, 52, 412],⟨areaIndex (0,5,7),false,(32573/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[71, 419, 467, 77, 483, 8, 406],⟨areaIndex (1,4,7),false,(143299/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[72, 420, 468, 78, 483, 4, 405],⟨areaIndex (1,5,7),false,(688513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,4,9, true⟩,[73, 421, 469, 79, 21, 11],⟨areaIndex (4,7,9),true,(40001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[74, 422, 470, 80, 61, 27],⟨areaIndex (5,7,9),true,(123917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[413, 448, 462, 6, 19, 443, 424],⟨areaIndex (6,8,9),true,(31613/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[4, 431, 33, 465, 483, 420, 81],⟨areaIndex (0,8,9),false,(619543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[5, 432, 34, 466, 5],⟨areaIndex (1,7,8),false,(96799/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[6, 433, 35, 467, 470, 30],⟨areaIndex (3,4,8),true,(123179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[7, 434, 36, 468, 24, 5],⟨areaIndex (4,8,9),true,(139983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[415, 6, 45, 26, 490, 482, 61],⟨areaIndex (0,6,7),true,(140903/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(140903/500000)⟩, ⟨areaIndex (4,8,9),true,(139983/1000000)⟩, ⟨areaIndex (3,4,8),true,(123179/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(96799/250000)⟩, ⟨areaIndex (0,8,9),false,(619543/1000000)⟩, ⟨areaIndex (6,8,9),true,(31613/200000)⟩,
   ⟨areaIndex (5,7,9),true,(123917/1000000)⟩, ⟨areaIndex (4,7,9),true,(40001/250000)⟩, ⟨areaIndex (1,5,7),false,(688513/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(143299/250000)⟩, ⟨areaIndex (0,5,7),false,(32573/50000)⟩, ⟨areaIndex (0,4,7),false,(303831/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[416, 7, 46, 27, 488, 425],⟨areaIndex (0,7,9),false,(123753/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[417, 2, 26, 471, 494, 30],⟨areaIndex (0,4,8),true,(95999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[418, 3, 27, 472, 493, 485, 64],⟨areaIndex (0,6,8),true,(33083/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[419, 4, 28, 473, 424, 19, 462],⟨areaIndex (2,3,8),false,(557697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,7, true⟩,[12, 79, 44, 472, 83, 14],⟨areaIndex (0,6,7),false,(445017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[13, 80, 45, 473, 33, 25],⟨areaIndex (4,5,6),true,(96067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[76, 439, 21, 474, 494, 429, 10],⟨areaIndex (0,6,9),false,(39447/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[420, 436, 53, 47, 63, 440, 437],⟨areaIndex (5,7,8),true,(31549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[24, 41, 465, 468, 503, 502, 501],⟨areaIndex (0,1,7),true,(55611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[25, 42, 466, 469, 76, 32],⟨areaIndex (2,5,7),true,(177497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[26, 43, 467, 470, 367, 458],⟨areaIndex (3,5,7),false,(608127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[27, 44, 468, 471, 422, 28],⟨areaIndex (4,5,7),false,(411577/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(411577/1000000)⟩, ⟨areaIndex (3,5,7),false,(608127/1000000)⟩, ⟨areaIndex (2,5,7),true,(177497/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(55611/500000)⟩, ⟨areaIndex (5,7,8),true,(31549/250000)⟩, ⟨areaIndex (0,6,9),false,(39447/62500)⟩,
   ⟨areaIndex (4,5,6),true,(96067/1000000)⟩, ⟨areaIndex (0,6,7),false,(445017/1000000)⟩, ⟨areaIndex (2,3,8),false,(557697/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(33083/250000)⟩, ⟨areaIndex (0,4,8),true,(95999/1000000)⟩, ⟨areaIndex (0,7,9),false,(123753/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[8, 49, 463, 472, 466, 60, 445],⟨areaIndex (5,6,7),true,(26751/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 5, 50, 458, 507, 505, 4],⟨areaIndex (0,1,8),true,(4481/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 6, 450, 58, 46, 45, 56],⟨areaIndex (0,2,8),true,(66081/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 7, 451, 59, 441, 25],⟨areaIndex (0,5,8),false,(107033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 8, 452, 60, 77, 76, 30],⟨areaIndex (1,2,8),true,(322369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 9, 453, 61, 434, 25],⟨areaIndex (1,5,8),false,(28893/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[426, 448, 19, 62, 69, 5, 447],⟨areaIndex (6,7,8),true,(69911/500000)⟩⟩, .regular ⟨.polynomial 52,[6, 448],⟨areaIndex (0,5,9),true,(353427/500000)⟩⟩,
   .regular ⟨.polynomial 54,[471, 12],⟨areaIndex (2,3,5),true,(363023/500000)⟩⟩, .regular ⟨.polynomial 78,[6, 19, 477],⟨areaIndex (0,2,4),true,(129851/250000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 61, 458],⟨areaIndex (0,4,7),true,(446873/1000000)⟩⟩, .regular ⟨.polynomial 56,[503, 23, 10],⟨areaIndex (0,5,7),true,(48181/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(48181/100000)⟩, ⟨areaIndex (0,4,7),true,(446873/1000000)⟩, ⟨areaIndex (0,2,4),true,(129851/250000)⟩,
   ⟨areaIndex (2,3,5),true,(363023/500000)⟩, ⟨areaIndex (0,5,9),true,(353427/500000)⟩, ⟨areaIndex (6,7,8),true,(69911/500000)⟩,
   ⟨areaIndex (1,5,8),false,(28893/62500)⟩, ⟨areaIndex (1,2,8),true,(322369/1000000)⟩, ⟨areaIndex (0,5,8),false,(107033/250000)⟩,
   ⟨areaIndex (0,2,8),true,(66081/200000)⟩, ⟨areaIndex (0,1,8),true,(4481/40000)⟩, ⟨areaIndex (5,6,7),true,(26751/250000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 57,[504, 21, 457],⟨areaIndex (0,5,8),true,(79583/250000)⟩⟩, .regular ⟨.polynomial 57,[9, 22, 458],⟨areaIndex (0,5,6),false,(507/2500)⟩⟩,
   .regular ⟨.polynomial 58,[26, 503, 455],⟨areaIndex (0,6,9),true,(233903/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 497, 483],⟨areaIndex (1,2,4),true,(508369/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[40, 496, 482],⟨areaIndex (1,2,5),true,(472169/1000000)⟩⟩, .regular ⟨.polynomial 79,[47, 497, 23],⟨areaIndex (1,4,5),true,(331887/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[57, 76, 37],⟨areaIndex (1,4,9),true,(351417/500000)⟩⟩, .regular ⟨.polynomial 5,[499, 71, 18],⟨areaIndex (1,5,7),true,(490407/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[500, 47, 465],⟨areaIndex (1,5,8),true,(170269/500000)⟩⟩, .regular ⟨.polynomial 61,[490, 483, 40],⟨areaIndex (2,4,9),true,(86501/250000)⟩⟩,
   .regular ⟨.polynomial 62,[24, 484, 40],⟨areaIndex (2,5,9),true,(197207/500000)⟩⟩, .regular ⟨.polynomial 64,[480, 72, 27],⟨areaIndex (3,5,7),true,(393503/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(393503/1000000)⟩, ⟨areaIndex (2,5,9),true,(197207/500000)⟩, ⟨areaIndex (2,4,9),true,(86501/250000)⟩,
   ⟨areaIndex (1,5,8),true,(170269/500000)⟩, ⟨areaIndex (1,5,7),true,(490407/1000000)⟩, ⟨areaIndex (1,4,9),true,(351417/500000)⟩,
   ⟨areaIndex (1,4,5),true,(331887/1000000)⟩, ⟨areaIndex (1,2,5),true,(472169/1000000)⟩, ⟨areaIndex (1,2,4),true,(508369/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(233903/500000)⟩, ⟨areaIndex (0,5,6),false,(507/2500)⟩, ⟨areaIndex (0,5,8),true,(79583/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 89,[80, 472, 28],⟨areaIndex (4,5,7),true,(66173/200000)⟩⟩, .regular ⟨.polynomial 65,[475, 473, 18],⟨areaIndex (4,6,7),true,(162911/500000)⟩⟩,
   .regular ⟨.polynomial 66,[476, 39, 43],⟨areaIndex (4,6,9),true,(48881/125000)⟩⟩, .regular ⟨.polynomial 9,[511, 493, 507, 18, 458],⟨areaIndex (3,5,6),true,(88497/500000)⟩⟩,
   .regular ⟨.polynomial 91,[10, 27, 508, 3, 48],⟨areaIndex (4,5,6),true,(9627/100000)⟩⟩, .regular ⟨.polynomial 86,[32, 48, 518, 68, 52],⟨areaIndex (1,7,9),true,(97609/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[19, 471, 519, 4, 37],⟨areaIndex (4,7,9),true,(80739/500000)⟩⟩, .regular ⟨.polynomial 67,[513, 35, 10, 479, 46],⟨areaIndex (4,5,8),true,(14013/125000)⟩⟩,
   .regular ⟨.polynomial 81,[16, 524, 67, 535, 15, 527, 461],⟨areaIndex (0,2,6),true,(35201/125000)⟩⟩, .regular ⟨.polynomial 68,[17, 522, 11, 36, 519, 22, 461],⟨areaIndex (0,2,7),true,(146517/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[476, 18, 495, 16, 11, 516, 462],⟨areaIndex (2,5,8),true,(8127/40000)⟩⟩, .regular ⟨.polynomial 70,[530, 5, 8, 38, 20, 74, 472],⟨areaIndex (1,6,7),true,(297013/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(297013/1000000)⟩, ⟨areaIndex (2,5,8),true,(8127/40000)⟩, ⟨areaIndex (0,2,7),true,(146517/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(35201/125000)⟩, ⟨areaIndex (4,5,8),true,(14013/125000)⟩, ⟨areaIndex (4,7,9),true,(80739/500000)⟩,
   ⟨areaIndex (1,7,9),true,(97609/1000000)⟩, ⟨areaIndex (4,5,6),true,(9627/100000)⟩, ⟨areaIndex (3,5,6),true,(88497/500000)⟩,
   ⟨areaIndex (4,6,9),true,(48881/125000)⟩, ⟨areaIndex (4,6,7),true,(162911/500000)⟩, ⟨areaIndex (4,5,7),true,(66173/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 71,[24, 504, 40, 26, 23, 505, 459],⟨areaIndex (0,7,8),true,(26067/100000)⟩⟩, .regular ⟨.polynomial 72,[17, 505, 41, 21, 16, 506, 460],⟨areaIndex (1,7,8),true,(65853/250000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 506, 42, 74, 495, 507, 461],⟨areaIndex (3,7,8),true,(1757/10000)⟩⟩, .regular ⟨.polynomial 23,[496, 17, 481, 75, 72, 507, 462],⟨areaIndex (3,8,9),true,(48173/250000)⟩⟩,
   .regular ⟨.polynomial 82,[546, 8, 537, 522, 544, 54, 470],⟨areaIndex (0,4,8),true,(4807/50000)⟩⟩, .regular ⟨.polynomial 27,[19, 521, 22, 507, 527, 12, 473],⟨areaIndex (5,6,9),true,(17157/125000)⟩⟩,
   .regular ⟨.polynomial 74,[78, 46, 511, 499, 514, 10, 76],⟨areaIndex (3,4,7),true,(102583/500000)⟩⟩, .regular ⟨.polynomial 83,[40, 2, 511],⟨areaIndex (0,2,4),true,(103909/200000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 536, 510],⟨areaIndex (0,2,5),true,(58451/125000)⟩⟩, .regular ⟨.polynomial 33,[4, 8, 493],⟨areaIndex (0,4,7),true,(44981/100000)⟩⟩,
   .regular ⟨.polynomial 76,[0, 535, 15],⟨areaIndex (0,4,9),true,(22009/31250)⟩⟩, .regular ⟨.polynomial 38,[77, 527, 18],⟨areaIndex (1,4,5),true,(33209/100000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(33209/100000)⟩, ⟨areaIndex (0,4,9),true,(22009/31250)⟩, ⟨areaIndex (0,4,7),true,(44981/100000)⟩,
   ⟨areaIndex (0,2,5),true,(58451/125000)⟩, ⟨areaIndex (0,2,4),true,(103909/200000)⟩, ⟨areaIndex (3,4,7),true,(102583/500000)⟩,
   ⟨areaIndex (5,6,9),true,(17157/125000)⟩, ⟨areaIndex (0,4,8),true,(4807/50000)⟩, ⟨areaIndex (3,8,9),true,(48173/250000)⟩,
   ⟨areaIndex (3,7,8),true,(1757/10000)⟩, ⟨areaIndex (1,7,8),true,(65853/250000)⟩, ⟨areaIndex (0,7,8),true,(26067/100000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 39,[530, 10, 496],⟨areaIndex (1,4,7),true,(112353/250000)⟩⟩, .regular ⟨.polynomial 87,[0, 19, 18],⟨areaIndex (1,4,9),true,(708499/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 20, 490],⟨areaIndex (1,8,9),true,(454021/1000000)⟩⟩, .regular ⟨.polynomial 84,[523, 520, 8],⟨areaIndex (2,3,4),true,(195583/500000)⟩⟩,
   .regular ⟨.polynomial 43,[520, 17, 20],⟨areaIndex (2,4,5),true,(408279/1000000)⟩⟩, .regular ⟨.polynomial 43,[476, 521, 21],⟨areaIndex (2,5,8),false,(331819/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[523, 516, 23],⟨areaIndex (2,4,9),true,(173739/500000)⟩⟩, .regular ⟨.polynomial 47,[512, 15, 497],⟨areaIndex (3,5,9),true,(94673/250000)⟩⟩,
   .regular ⟨.polynomial 85,[24, 504, 60],⟨areaIndex (4,5,7),true,(3313/10000)⟩⟩, .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [31, 78] ⟨areaIndex (1,4,6),true,(143261/1000000)⟩,
   .regular ⟨.polynomial 50,[49],⟨areaIndex (3,4,5),false,(136977/500000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,3,4),false,(591721/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(591721/1000000)⟩, ⟨areaIndex (3,4,5),false,(136977/500000)⟩, ⟨areaIndex (1,4,6),true,(143261/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(3313/10000)⟩, ⟨areaIndex (3,5,9),true,(94673/250000)⟩, ⟨areaIndex (2,4,9),true,(173739/500000)⟩,
   ⟨areaIndex (2,5,8),false,(331819/1000000)⟩, ⟨areaIndex (2,4,5),true,(408279/1000000)⟩, ⟨areaIndex (2,3,4),true,(195583/500000)⟩,
   ⟨areaIndex (1,8,9),true,(454021/1000000)⟩, ⟨areaIndex (1,4,9),true,(708499/1000000)⟩, ⟨areaIndex (1,4,7),true,(112353/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[498, 31, 552, 555, 58, 542, 39],⟨areaIndex (1,6,8),true,(1933/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[498, 30, 550, 15, 568, 45, 547],⟨areaIndex (1,2,7),true,(13689/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[58, 507, 71, 554, 566, 56],⟨areaIndex (1,5,6),false,(99389/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[498, 21, 48, 555, 570, 46, 549],⟨areaIndex (1,2,6),true,(147267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[69, 505, 553, 76, 559, 501],⟨areaIndex (0,4,7),false,(303529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[70, 506, 554, 77, 51, 500],⟨areaIndex (0,5,7),false,(162661/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[71, 507, 555, 78, 571, 8, 494],⟨areaIndex (1,4,7),false,(143119/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[72, 508, 556, 79, 571, 4, 493],⟨areaIndex (1,5,7),false,(687581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[73, 509, 557, 80, 60, 26],⟨areaIndex (5,7,9),true,(124379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[500, 535, 549, 5, 18, 530, 511],⟨areaIndex (6,8,9),true,(158567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[3, 518, 32, 552, 570, 507, 81],⟨areaIndex (0,8,9),false,(618141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 519, 33, 553, 4],⟨areaIndex (1,7,8),false,(96619/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(96619/250000)⟩, ⟨areaIndex (0,8,9),false,(618141/1000000)⟩, ⟨areaIndex (6,8,9),true,(158567/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(124379/1000000)⟩, ⟨areaIndex (1,5,7),false,(687581/1000000)⟩, ⟨areaIndex (1,4,7),false,(143119/250000)⟩,
   ⟨areaIndex (0,5,7),false,(162661/250000)⟩, ⟨areaIndex (0,4,7),false,(303529/500000)⟩, ⟨areaIndex (1,2,6),true,(147267/500000)⟩,
   ⟨areaIndex (1,5,6),false,(99389/500000)⟩, ⟨areaIndex (1,2,7),true,(13689/100000)⟩, ⟨areaIndex (1,6,8),true,(1933/12500)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 520, 34, 554, 22, 41],⟨areaIndex (4,8,9),true,(141329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[501, 42, 43, 24, 576, 568, 58],⟨areaIndex (0,6,7),true,(286839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[502, 43, 44, 25, 574, 511],⟨areaIndex (0,7,9),false,(242821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[503, 2, 24, 557, 580, 28],⟨areaIndex (0,4,8),true,(96683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[504, 3, 25, 558, 579, 571, 61],⟨areaIndex (0,6,8),true,(16639/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[505, 4, 26, 559, 510, 17, 548],⟨areaIndex (2,3,8),false,(34771/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,7, true⟩,[10, 77, 42, 558, 81, 12],⟨areaIndex (0,6,7),false,(111019/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[11, 78, 43, 559, 31, 22],⟨areaIndex (4,5,6),true,(96491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[74, 525, 19, 560, 580, 515, 9],⟨areaIndex (0,6,9),false,(126051/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,6), 7,5,8, true⟩,[506, 522, 51, 45, 60, 526, 523],⟨areaIndex (5,7,8),true,(126229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[22, 39, 551, 554, 589, 588, 587],⟨areaIndex (0,1,7),true,(55637/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[23, 40, 552, 555, 74, 30],⟨areaIndex (2,5,7),true,(4457/25000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4457/25000)⟩, ⟨areaIndex (0,1,7),true,(55637/500000)⟩, ⟨areaIndex (5,7,8),true,(126229/1000000)⟩,
   ⟨areaIndex (0,6,9),false,(126051/200000)⟩, ⟨areaIndex (4,5,6),true,(96491/1000000)⟩, ⟨areaIndex (0,6,7),false,(111019/250000)⟩,
   ⟨areaIndex (2,3,8),false,(34771/62500)⟩, ⟨areaIndex (0,6,8),true,(16639/125000)⟩, ⟨areaIndex (0,4,8),true,(96683/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(242821/1000000)⟩, ⟨areaIndex (0,6,7),true,(286839/1000000)⟩, ⟨areaIndex (4,8,9),true,(141329/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[24, 41, 553, 556, 453, 544],⟨areaIndex (3,5,7),false,(7591/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[25, 42, 554, 557, 508, 26],⟨areaIndex (4,5,7),false,(82241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[8, 47, 549, 558, 552, 58, 531],⟨areaIndex (5,6,7),true,(669/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 5, 48, 544, 593, 591, 4],⟨areaIndex (0,1,8),true,(112063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 6, 536, 56, 44, 43, 54],⟨areaIndex (0,2,8),true,(166823/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 7, 537, 57, 527, 23],⟨areaIndex (0,5,8),false,(42753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 8, 538, 58, 74, 73, 28],⟨areaIndex (1,2,8),true,(10211/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 9, 539, 59, 520, 23],⟨areaIndex (1,5,8),false,(46163/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[512, 534, 19, 60, 66, 5, 533],⟨areaIndex (6,7,8),true,(34973/250000)⟩⟩, .regular ⟨.polynomial 52,[6, 534],⟨areaIndex (0,5,9),true,(70689/100000)⟩⟩,
   .regular ⟨.polynomial 54,[557, 12],⟨areaIndex (2,3,5),true,(726079/1000000)⟩⟩, .regular ⟨.polynomial 78,[6, 19, 563],⟨areaIndex (0,2,4),true,(523329/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(523329/1000000)⟩, ⟨areaIndex (2,3,5),true,(726079/1000000)⟩, ⟨areaIndex (0,5,9),true,(70689/100000)⟩,
   ⟨areaIndex (6,7,8),true,(34973/250000)⟩, ⟨areaIndex (1,5,8),false,(46163/100000)⟩, ⟨areaIndex (1,2,8),true,(10211/31250)⟩,
   ⟨areaIndex (0,5,8),false,(42753/100000)⟩, ⟨areaIndex (0,2,8),true,(166823/500000)⟩, ⟨areaIndex (0,1,8),true,(112063/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(669/6250)⟩, ⟨areaIndex (4,5,7),false,(82241/200000)⟩, ⟨areaIndex (3,5,7),false,(7591/12500)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 55,[20, 59, 544],⟨areaIndex (0,4,7),true,(450353/1000000)⟩⟩, .regular ⟨.polynomial 94,[0, 586, 66],⟨areaIndex (0,4,9),true,(704831/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[590, 24, 11],⟨areaIndex (0,5,7),true,(486879/1000000)⟩⟩, .regular ⟨.polynomial 57,[591, 22, 544],⟨areaIndex (0,5,8),true,(39889/125000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 23, 545],⟨areaIndex (0,5,6),false,(100709/500000)⟩⟩, .regular ⟨.polynomial 58,[27, 590, 542],⟨areaIndex (0,6,9),true,(472839/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 584, 570],⟨areaIndex (1,2,4),true,(32047/62500)⟩⟩, .regular ⟨.polynomial 3,[39, 583, 569],⟨areaIndex (1,2,5),true,(240267/500000)⟩⟩,
   .regular ⟨.polynomial 79,[46, 584, 24],⟨areaIndex (1,4,5),true,(20797/62500)⟩⟩, .regular ⟨.polynomial 5,[585, 69, 18],⟨areaIndex (1,5,7),true,(497053/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[586, 45, 551],⟨areaIndex (1,5,8),true,(2129/6250)⟩⟩, .regular ⟨.polynomial 62,[23, 569, 38],⟨areaIndex (2,5,9),true,(395659/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(395659/1000000)⟩, ⟨areaIndex (1,5,8),true,(2129/6250)⟩, ⟨areaIndex (1,5,7),true,(497053/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(20797/62500)⟩, ⟨areaIndex (1,2,5),true,(240267/500000)⟩, ⟨areaIndex (1,2,4),true,(32047/62500)⟩,
   ⟨areaIndex (0,6,9),true,(472839/1000000)⟩, ⟨areaIndex (0,5,6),false,(100709/500000)⟩, ⟨areaIndex (0,5,8),true,(39889/125000)⟩,
   ⟨areaIndex (0,5,7),true,(486879/1000000)⟩, ⟨areaIndex (0,4,9),true,(704831/1000000)⟩, ⟨areaIndex (0,4,7),true,(450353/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 64,[565, 69, 26],⟨areaIndex (3,5,7),true,(394929/1000000)⟩⟩, .regular ⟨.polynomial 89,[77, 557, 27],⟨areaIndex (4,5,7),true,(331333/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[560, 558, 17],⟨areaIndex (4,6,7),true,(81473/250000)⟩⟩, .regular ⟨.polynomial 66,[561, 38, 41],⟨areaIndex (4,6,9),true,(6139/15625)⟩⟩,
   .regular ⟨.polynomial 95,[619, 62, 617, 598, 544],⟨areaIndex (0,1,9),true,(25157/250000)⟩⟩, .regular ⟨.polynomial 96,[618, 40, 15, 595, 541],⟨areaIndex (0,4,8),true,(96741/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[598, 580, 594, 19, 545],⟨areaIndex (3,5,6),true,(88499/500000)⟩⟩, .regular ⟨.polynomial 91,[10, 28, 595, 5, 47],⟨areaIndex (4,5,6),true,(12077/125000)⟩⟩,
   .regular ⟨.polynomial 86,[33, 85, 605, 67, 51],⟨areaIndex (1,7,9),true,(98447/1000000)⟩⟩, .regular ⟨.polynomial 92,[20, 558, 606, 6, 38],⟨areaIndex (4,7,9),true,(40641/250000)⟩⟩,
   .regular ⟨.polynomial 67,[600, 36, 11, 566, 46],⟨areaIndex (4,5,8),true,(22469/200000)⟩⟩, .regular ⟨.polynomial 97,[15, 17, 11, 622, 605, 611, 545],⟨areaIndex (0,2,6),true,(143087/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(143087/500000)⟩, ⟨areaIndex (4,5,8),true,(22469/200000)⟩, ⟨areaIndex (4,7,9),true,(40641/250000)⟩,
   ⟨areaIndex (1,7,9),true,(98447/1000000)⟩, ⟨areaIndex (4,5,6),true,(12077/125000)⟩, ⟨areaIndex (3,5,6),true,(88499/500000)⟩,
   ⟨areaIndex (0,4,8),true,(96741/1000000)⟩, ⟨areaIndex (0,1,9),true,(25157/250000)⟩, ⟨areaIndex (4,6,9),true,(6139/15625)⟩,
   ⟨areaIndex (4,6,7),true,(81473/250000)⟩, ⟨areaIndex (4,5,7),true,(331333/1000000)⟩, ⟨areaIndex (3,5,7),true,(394929/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 68,[17, 609, 65, 37, 606, 23, 548],⟨areaIndex (0,2,7),true,(9223/62500)⟩⟩, .regular ⟨.polynomial 69,[563, 18, 582, 16, 13, 603, 549],⟨areaIndex (2,5,8),true,(40811/200000)⟩⟩,
   .regular ⟨.polynomial 70,[617, 5, 10, 39, 20, 73, 559],⟨areaIndex (1,6,7),true,(150757/500000)⟩⟩, .regular ⟨.polynomial 71,[24, 591, 41, 27, 23, 592, 546],⟨areaIndex (0,7,8),true,(131319/500000)⟩⟩,
   .regular ⟨.polynomial 72,[18, 592, 42, 21, 17, 593, 547],⟨areaIndex (1,7,8),true,(132821/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 593, 43, 73, 582, 594, 548],⟨areaIndex (3,7,8),true,(7059/40000)⟩⟩,
   .regular ⟨.polynomial 23,[583, 71, 568, 74, 70, 594, 549],⟨areaIndex (3,8,9),true,(193533/1000000)⟩⟩, .regular ⟨.polynomial 27,[72, 607, 77, 593, 613, 11, 559],⟨areaIndex (5,6,9),true,(138153/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[76, 46, 597, 585, 600, 9, 74],⟨areaIndex (3,4,7),true,(103179/500000)⟩⟩, .regular ⟨.polynomial 83,[40, 15, 597],⟨areaIndex (0,2,4),true,(523387/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 622, 596],⟨areaIndex (0,2,5),true,(236087/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 7, 579],⟨areaIndex (0,4,7),true,(452379/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(452379/1000000)⟩, ⟨areaIndex (0,2,5),true,(236087/500000)⟩, ⟨areaIndex (0,2,4),true,(523387/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(103179/500000)⟩, ⟨areaIndex (5,6,9),true,(138153/1000000)⟩, ⟨areaIndex (3,8,9),true,(193533/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(7059/40000)⟩, ⟨areaIndex (1,7,8),true,(132821/500000)⟩, ⟨areaIndex (0,7,8),true,(131319/500000)⟩,
   ⟨areaIndex (1,6,7),true,(150757/500000)⟩, ⟨areaIndex (2,5,8),true,(40811/200000)⟩, ⟨areaIndex (0,2,7),true,(9223/62500)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 76,[0, 621, 14],⟨areaIndex (0,4,9),true,(707943/1000000)⟩⟩, .regular ⟨.polynomial 38,[75, 613, 17],⟨areaIndex (1,4,5),true,(332877/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[616, 9, 582],⟨areaIndex (1,4,7),true,(225821/500000)⟩⟩, .regular ⟨.polynomial 87,[0, 18, 17],⟨areaIndex (1,4,9),true,(712653/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 19, 576],⟨areaIndex (1,8,9),true,(457089/1000000)⟩⟩, .regular ⟨.polynomial 84,[609, 606, 8],⟨areaIndex (2,3,4),true,(196179/500000)⟩⟩,
   .regular ⟨.polynomial 43,[606, 16, 19],⟨areaIndex (2,4,5),true,(2047/5000)⟩⟩, .regular ⟨.polynomial 43,[562, 607, 20],⟨areaIndex (2,5,8),false,(165789/500000)⟩⟩,
   .regular ⟨.polynomial 45,[609, 602, 22],⟨areaIndex (2,4,9),true,(87141/250000)⟩⟩, .regular ⟨.polynomial 47,[598, 14, 583],⟨areaIndex (3,5,9),true,(379533/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[23, 590, 60],⟨areaIndex (4,5,7),true,(165787/500000)⟩⟩, .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [32, 76] ⟨areaIndex (1,4,6),true,(143521/1000000)⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(143521/1000000)⟩, ⟨areaIndex (4,5,7),true,(165787/500000)⟩, ⟨areaIndex (3,5,9),true,(379533/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(87141/250000)⟩, ⟨areaIndex (2,5,8),false,(165789/500000)⟩, ⟨areaIndex (2,4,5),true,(2047/5000)⟩,
   ⟨areaIndex (2,3,4),true,(196179/500000)⟩, ⟨areaIndex (1,8,9),true,(457089/1000000)⟩, ⟨areaIndex (1,4,9),true,(712653/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(225821/500000)⟩, ⟨areaIndex (1,4,5),true,(332877/1000000)⟩, ⟨areaIndex (0,4,9),true,(707943/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 50,[49],⟨areaIndex (3,4,5),false,(273921/1000000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,3,4),false,(2953/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[584, 30, 638, 641, 58, 628, 39],⟨areaIndex (1,6,8),true,(154689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[584, 29, 636, 15, 654, 44, 633],⟨areaIndex (1,2,7),true,(137353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[58, 593, 71, 640, 652, 56],⟨areaIndex (1,5,6),false,(98627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[584, 21, 47, 641, 656, 45, 635],⟨areaIndex (1,2,6),true,(75299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[69, 591, 639, 76, 645, 587],⟨areaIndex (0,4,7),false,(60667/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[70, 592, 640, 77, 50, 586],⟨areaIndex (0,5,7),false,(325057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[71, 593, 641, 78, 657, 8, 580],⟨areaIndex (1,4,7),false,(114403/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[72, 594, 642, 79, 657, 4, 579],⟨areaIndex (1,5,7),false,(686979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[73, 595, 643, 80, 54, 599, 596],⟨areaIndex (5,7,8),true,(31591/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,9, true⟩,[74, 596, 644, 81, 61, 27],⟨areaIndex (5,7,9),true,(124693/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(124693/1000000)⟩, ⟨areaIndex (5,7,8),true,(31591/250000)⟩, ⟨areaIndex (1,5,7),false,(686979/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(114403/200000)⟩, ⟨areaIndex (0,5,7),false,(325057/500000)⟩, ⟨areaIndex (0,4,7),false,(60667/100000)⟩,
   ⟨areaIndex (1,2,6),true,(75299/250000)⟩, ⟨areaIndex (1,5,6),false,(98627/500000)⟩, ⟨areaIndex (1,2,7),true,(137353/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(154689/1000000)⟩, ⟨areaIndex (2,3,4),false,(2953/5000)⟩, ⟨areaIndex (3,4,5),false,(273921/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[587, 622, 636, 6, 19, 617, 598],⟨areaIndex (6,8,9),true,(31787/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[4, 605, 32, 639, 44, 594, 82],⟨areaIndex (0,8,9),false,(123413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[5, 606, 33, 640, 5],⟨areaIndex (1,7,8),false,(77203/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[6, 607, 34, 641, 23, 41],⟨areaIndex (4,8,9),true,(28459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[588, 42, 43, 25, 663, 655, 58],⟨areaIndex (0,6,7),true,(290417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[589, 43, 44, 26, 48, 598],⟨areaIndex (0,7,9),false,(239219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[590, 2, 25, 644, 667, 29],⟨areaIndex (0,4,8),true,(4861/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[591, 3, 26, 645, 666, 658, 61],⟨areaIndex (0,6,8),true,(133651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[592, 4, 27, 646, 597, 18, 635],⟨areaIndex (2,3,8),false,(111077/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,7, true⟩,[11, 78, 42, 645, 82, 13],⟨areaIndex (0,6,7),false,(443471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[12, 79, 43, 646, 32, 23],⟨areaIndex (4,5,6),true,(96753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[75, 612, 20, 647, 54, 602, 9],⟨areaIndex (0,6,9),false,(314777/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,6,9),false,(314777/500000)⟩, ⟨areaIndex (4,5,6),true,(96753/1000000)⟩, ⟨areaIndex (0,6,7),false,(443471/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(111077/200000)⟩, ⟨areaIndex (0,6,8),true,(133651/1000000)⟩, ⟨areaIndex (0,4,8),true,(4861/50000)⟩,
   ⟨areaIndex (0,7,9),false,(239219/1000000)⟩, ⟨areaIndex (0,6,7),true,(290417/1000000)⟩, ⟨areaIndex (4,8,9),true,(28459/200000)⟩,
   ⟨areaIndex (1,7,8),false,(77203/200000)⟩, ⟨areaIndex (0,8,9),false,(123413/200000)⟩, ⟨areaIndex (6,8,9),true,(31787/200000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[22, 39, 637, 640, 675, 674, 673],⟨areaIndex (0,1,7),true,(111309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[23, 40, 638, 641, 74, 30],⟨areaIndex (2,5,7),true,(447/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[24, 41, 639, 642, 539, 630],⟨areaIndex (3,5,7),false,(606711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[25, 42, 640, 643, 594, 26],⟨areaIndex (4,5,7),false,(410961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[7, 46, 635, 644, 638, 57, 617],⟨areaIndex (5,6,7),true,(21413/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 18, 47, 630, 679, 677, 4],⟨areaIndex (0,1,8),true,(14013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 19, 622, 55, 44, 43, 53],⟨areaIndex (0,2,8),true,(42073/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 20, 623, 56, 613, 23],⟨areaIndex (0,5,8),false,(427069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 21, 624, 57, 73, 72, 28],⟨areaIndex (1,2,8),true,(330443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 22, 625, 58, 606, 23],⟨areaIndex (1,5,8),false,(461139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[598, 620, 18, 59, 67, 5, 619],⟨areaIndex (6,7,8),true,(139939/1000000)⟩⟩, .regular ⟨.polynomial 54,[642, 24],⟨areaIndex (2,3,5),true,(363107/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(363107/500000)⟩, ⟨areaIndex (6,7,8),true,(139939/1000000)⟩, ⟨areaIndex (1,5,8),false,(461139/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(330443/1000000)⟩, ⟨areaIndex (0,5,8),false,(427069/1000000)⟩, ⟨areaIndex (0,2,8),true,(42073/125000)⟩,
   ⟨areaIndex (0,1,8),true,(14013/125000)⟩, ⟨areaIndex (5,6,7),true,(21413/200000)⟩, ⟨areaIndex (4,5,7),false,(410961/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(606711/1000000)⟩, ⟨areaIndex (2,5,7),true,(447/2500)⟩, ⟨areaIndex (0,1,7),true,(111309/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 78,[5, 17, 648],⟨areaIndex (0,2,4),true,(131701/250000)⟩⟩, .regular ⟨.polynomial 55,[18, 57, 629],⟨areaIndex (0,4,7),true,(226429/500000)⟩⟩,
   .regular ⟨.polynomial 94,[0, 671, 64],⟨areaIndex (0,4,9),true,(354211/500000)⟩⟩, .regular ⟨.polynomial 56,[675, 22, 10],⟨areaIndex (0,5,7),true,(245241/500000)⟩⟩,
   .regular ⟨.polynomial 57,[676, 20, 629],⟨areaIndex (0,5,8),true,(319651/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 21, 630],⟨areaIndex (0,5,6),false,(100209/500000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 675, 627],⟨areaIndex (0,6,9),true,(476417/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 669, 655],⟨areaIndex (1,2,4),true,(516443/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[38, 668, 654],⟨areaIndex (1,2,5),true,(121799/250000)⟩⟩, .regular ⟨.polynomial 79,[45, 669, 22],⟨areaIndex (1,4,5),true,(166637/500000)⟩⟩,
   .regular ⟨.polynomial 5,[670, 67, 17],⟨areaIndex (1,5,7),true,(501579/1000000)⟩⟩, .regular ⟨.polynomial 59,[671, 44, 636],⟨areaIndex (1,5,8),true,(340689/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(340689/1000000)⟩, ⟨areaIndex (1,5,7),true,(501579/1000000)⟩, ⟨areaIndex (1,4,5),true,(166637/500000)⟩,
   ⟨areaIndex (1,2,5),true,(121799/250000)⟩, ⟨areaIndex (1,2,4),true,(516443/1000000)⟩, ⟨areaIndex (0,6,9),true,(476417/1000000)⟩,
   ⟨areaIndex (0,5,6),false,(100209/500000)⟩, ⟨areaIndex (0,5,8),true,(319651/1000000)⟩, ⟨areaIndex (0,5,7),true,(245241/500000)⟩,
   ⟨areaIndex (0,4,9),true,(354211/500000)⟩, ⟨areaIndex (0,4,7),true,(226429/500000)⟩, ⟨areaIndex (0,2,4),true,(131701/250000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 62,[22, 654, 36],⟨areaIndex (2,5,9),true,(396493/1000000)⟩⟩, .regular ⟨.polynomial 64,[650, 67, 38],⟨areaIndex (3,5,7),true,(395839/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[75, 642, 39],⟨areaIndex (4,5,7),true,(331709/1000000)⟩⟩, .regular ⟨.polynomial 65,[645, 643, 16],⟨areaIndex (4,6,7),true,(325939/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[646, 36, 39],⟨areaIndex (4,6,9),true,(39423/100000)⟩⟩, .regular ⟨.polynomial 95,[704, 61, 702, 683, 629],⟨areaIndex (0,1,9),true,(809/8000)⟩⟩,
   .regular ⟨.polynomial 96,[703, 38, 15, 680, 626],⟨areaIndex (0,4,8),true,(97271/1000000)⟩⟩, .regular ⟨.polynomial 9,[683, 665, 679, 19, 630],⟨areaIndex (3,5,6),true,(88507/500000)⟩⟩,
   .regular ⟨.polynomial 91,[10, 27, 680, 5, 46],⟨areaIndex (4,5,6),true,(19369/200000)⟩⟩, .regular ⟨.polynomial 86,[32, 83, 690, 66, 50],⟨areaIndex (1,7,9),true,(99061/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[20, 643, 691, 6, 36],⟨areaIndex (4,7,9),true,(4083/25000)⟩⟩, .regular ⟨.polynomial 98,[19, 644, 692, 30, 37],⟨areaIndex (5,7,9),true,(125311/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(125311/1000000)⟩, ⟨areaIndex (4,7,9),true,(4083/25000)⟩, ⟨areaIndex (1,7,9),true,(99061/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(19369/200000)⟩, ⟨areaIndex (3,5,6),true,(88507/500000)⟩, ⟨areaIndex (0,4,8),true,(97271/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(809/8000)⟩, ⟨areaIndex (4,6,9),true,(39423/100000)⟩, ⟨areaIndex (4,6,7),true,(325939/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(331709/1000000)⟩, ⟨areaIndex (3,5,7),true,(395839/1000000)⟩, ⟨areaIndex (2,5,9),true,(396493/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 67,[686, 49, 12, 652, 45],⟨areaIndex (4,5,8),true,(112523/1000000)⟩⟩, .regular ⟨.polynomial 97,[16, 18, 12, 708, 691, 697, 631],⟨areaIndex (0,2,6),true,(291391/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 695, 65, 37, 692, 24, 634],⟨areaIndex (0,2,7),true,(29677/200000)⟩⟩, .regular ⟨.polynomial 69,[649, 19, 668, 17, 14, 689, 635],⟨areaIndex (2,5,8),true,(204707/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[703, 6, 11, 39, 21, 73, 645],⟨areaIndex (1,6,7),true,(304797/1000000)⟩⟩, .regular ⟨.polynomial 71,[25, 677, 54, 28, 24, 678, 632],⟨areaIndex (0,7,8),true,(52861/200000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 678, 55, 22, 18, 679, 633],⟨areaIndex (1,7,8),true,(33429/125000)⟩⟩, .regular ⟨.polynomial 22,[17, 679, 56, 73, 668, 680, 634],⟨areaIndex (3,7,8),true,(44253/250000)⟩⟩,
   .regular ⟨.polynomial 23,[669, 71, 654, 74, 70, 680, 635],⟨areaIndex (3,8,9),true,(194073/1000000)⟩⟩, .regular ⟨.polynomial 27,[72, 693, 77, 679, 699, 12, 645],⟨areaIndex (5,6,9),true,(138809/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[76, 59, 683, 671, 686, 9, 74],⟨areaIndex (3,4,7),true,(207171/1000000)⟩⟩, .regular ⟨.polynomial 83,[40, 16, 683],⟨areaIndex (0,2,4),true,(105371/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(105371/200000)⟩, ⟨areaIndex (3,4,7),true,(207171/1000000)⟩, ⟨areaIndex (5,6,9),true,(138809/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(194073/1000000)⟩, ⟨areaIndex (3,7,8),true,(44253/250000)⟩, ⟨areaIndex (1,7,8),true,(33429/125000)⟩,
   ⟨areaIndex (0,7,8),true,(52861/200000)⟩, ⟨areaIndex (1,6,7),true,(304797/1000000)⟩, ⟨areaIndex (2,5,8),true,(204707/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(29677/200000)⟩, ⟨areaIndex (0,2,6),true,(291391/1000000)⟩, ⟨areaIndex (4,5,8),true,(112523/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 75,[10, 708, 682],⟨areaIndex (0,2,5),true,(477391/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 7, 665],⟨areaIndex (0,4,7),true,(28411/62500)⟩⟩,
   .regular ⟨.polynomial 76,[0, 707, 15],⟨areaIndex (0,4,9),true,(44431/62500)⟩⟩, .regular ⟨.polynomial 38,[75, 699, 18],⟨areaIndex (1,4,5),true,(166683/500000)⟩⟩,
   .regular ⟨.polynomial 39,[702, 9, 668],⟨areaIndex (1,4,7),true,(56679/125000)⟩⟩, .regular ⟨.polynomial 87,[0, 19, 18],⟨areaIndex (1,4,9),true,(715813/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 20, 662],⟨areaIndex (1,8,9),true,(459493/1000000)⟩⟩, .regular ⟨.polynomial 84,[695, 692, 8],⟨areaIndex (2,3,4),true,(393171/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[692, 16, 19],⟨areaIndex (2,4,5),true,(41023/100000)⟩⟩, .regular ⟨.polynomial 43,[648, 693, 20],⟨areaIndex (2,5,8),false,(1657/5000)⟩⟩,
   .regular ⟨.polynomial 45,[695, 688, 23],⟨areaIndex (2,4,9),true,(8733/25000)⟩⟩, .regular ⟨.polynomial 47,[684, 14, 669],⟨areaIndex (3,5,9),true,(380073/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(380073/1000000)⟩, ⟨areaIndex (2,4,9),true,(8733/25000)⟩, ⟨areaIndex (2,5,8),false,(1657/5000)⟩,
   ⟨areaIndex (2,4,5),true,(41023/100000)⟩, ⟨areaIndex (2,3,4),true,(393171/1000000)⟩, ⟨areaIndex (1,8,9),true,(459493/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(715813/1000000)⟩, ⟨areaIndex (1,4,7),true,(56679/125000)⟩, ⟨areaIndex (1,4,5),true,(166683/500000)⟩,
   ⟨areaIndex (0,4,9),true,(44431/62500)⟩, ⟨areaIndex (0,4,7),true,(28411/62500)⟩, ⟨areaIndex (0,2,5),true,(477391/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 85,[23, 676, 73],⟨areaIndex (4,5,7),true,(331887/1000000)⟩⟩, .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [33, 76] ⟨areaIndex (1,4,6),true,(17961/125000)⟩,
   .regular ⟨.polynomial 50,[50],⟨areaIndex (3,4,5),false,(136893/500000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,3,4),false,(58977/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[670, 31, 724, 727, 58, 714, 40],⟨areaIndex (1,6,8),true,(154721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[670, 30, 722, 15, 740, 45, 719],⟨areaIndex (1,2,7),true,(137743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[58, 679, 70, 726, 738, 56],⟨areaIndex (1,5,6),false,(39231/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[670, 21, 48, 727, 742, 46, 721],⟨areaIndex (1,2,6),true,(306377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[68, 677, 725, 75, 731, 673],⟨areaIndex (0,4,7),false,(121273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,0,5, false⟩,[69, 678, 726, 76, 51, 672],⟨areaIndex (0,5,7),false,(64971/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[70, 679, 727, 77, 743, 8, 666],⟨areaIndex (1,4,7),false,(28583/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[71, 680, 728, 78, 743, 4, 665],⟨areaIndex (1,5,7),false,(17163/25000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(17163/25000)⟩, ⟨areaIndex (1,4,7),false,(28583/50000)⟩, ⟨areaIndex (0,5,7),false,(64971/100000)⟩,
   ⟨areaIndex (0,4,7),false,(121273/200000)⟩, ⟨areaIndex (1,2,6),true,(306377/1000000)⟩, ⟨areaIndex (1,5,6),false,(39231/200000)⟩,
   ⟨areaIndex (1,2,7),true,(137743/1000000)⟩, ⟨areaIndex (1,6,8),true,(154721/1000000)⟩, ⟨areaIndex (2,3,4),false,(58977/100000)⟩,
   ⟨areaIndex (3,4,5),false,(136893/500000)⟩, ⟨areaIndex (1,4,6),true,(17961/125000)⟩, ⟨areaIndex (4,5,7),true,(331887/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[72, 681, 729, 79, 55, 685, 682],⟨areaIndex (5,7,8),true,(126481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,8,9, true⟩,[672, 707, 721, 5, 18, 702, 683],⟨areaIndex (6,8,9),true,(159223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[3, 690, 31, 724, 44, 679, 80],⟨areaIndex (0,8,9),false,(123247/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[4, 691, 32, 725, 4],⟨areaIndex (1,7,8),false,(19283/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[5, 692, 33, 726, 22, 41],⟨areaIndex (4,8,9),true,(7151/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[673, 42, 43, 24, 748, 740, 58],⟨areaIndex (0,6,7),true,(146533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[674, 43, 44, 25, 48, 683],⟨areaIndex (0,7,9),false,(236459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[675, 2, 24, 729, 752, 28],⟨areaIndex (0,4,8),true,(19529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[676, 3, 25, 730, 751, 743, 61],⟨areaIndex (0,6,8),true,(67017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[677, 4, 26, 731, 682, 17, 720],⟨areaIndex (2,3,8),false,(27733/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,7, true⟩,[10, 77, 41, 730, 81, 12],⟨areaIndex (0,6,7),false,(221507/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[11, 78, 42, 731, 31, 22],⟨areaIndex (4,5,6),true,(24237/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(24237/250000)⟩, ⟨areaIndex (0,6,7),false,(221507/500000)⟩, ⟨areaIndex (2,3,8),false,(27733/50000)⟩,
   ⟨areaIndex (0,6,8),true,(67017/500000)⟩, ⟨areaIndex (0,4,8),true,(19529/200000)⟩, ⟨areaIndex (0,7,9),false,(236459/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(146533/500000)⟩, ⟨areaIndex (4,8,9),true,(7151/50000)⟩, ⟨areaIndex (1,7,8),false,(19283/50000)⟩,
   ⟨areaIndex (0,8,9),false,(123247/200000)⟩, ⟨areaIndex (6,8,9),true,(159223/1000000)⟩, ⟨areaIndex (5,7,8),true,(126481/1000000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[74, 697, 19, 732, 54, 687, 9],⟨areaIndex (0,6,9),false,(31451/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[21, 38, 722, 725, 760, 759, 758],⟨areaIndex (0,1,7),true,(22267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[22, 39, 723, 726, 74, 29],⟨areaIndex (2,5,7),true,(44801/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[23, 40, 724, 727, 624, 715],⟨areaIndex (3,5,7),false,(37893/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[24, 41, 725, 728, 679, 25],⟨areaIndex (4,5,7),false,(410763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[7, 45, 720, 729, 723, 57, 702],⟨areaIndex (5,6,7),true,(53543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 17, 46, 715, 764, 762, 4],⟨areaIndex (0,1,8),true,(14017/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 18, 707, 54, 43, 42, 52],⟨areaIndex (0,2,8),true,(339411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, false⟩,[3, 19, 708, 55, 698, 22],⟨areaIndex (0,5,8),false,(426703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 20, 709, 56, 73, 72, 27],⟨areaIndex (1,2,8),true,(33347/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, false⟩,[5, 21, 710, 57, 691, 22],⟨areaIndex (1,5,8),false,(28797/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[683, 705, 18, 58, 67, 5, 704],⟨areaIndex (6,7,8),true,(69987/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(69987/500000)⟩, ⟨areaIndex (1,5,8),false,(28797/62500)⟩, ⟨areaIndex (1,2,8),true,(33347/100000)⟩,
   ⟨areaIndex (0,5,8),false,(426703/1000000)⟩, ⟨areaIndex (0,2,8),true,(339411/1000000)⟩, ⟨areaIndex (0,1,8),true,(14017/125000)⟩,
   ⟨areaIndex (5,6,7),true,(53543/500000)⟩, ⟨areaIndex (4,5,7),false,(410763/1000000)⟩, ⟨areaIndex (3,5,7),false,(37893/62500)⟩,
   ⟨areaIndex (2,5,7),true,(44801/250000)⟩, ⟨areaIndex (0,1,7),true,(22267/200000)⟩, ⟨areaIndex (0,6,9),false,(31451/50000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 54,[727, 23],⟨areaIndex (2,3,5),true,(726331/1000000)⟩⟩, .regular ⟨.polynomial 78,[5, 17, 733],⟨areaIndex (0,2,4),true,(66257/125000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 56, 714],⟨areaIndex (0,4,7),true,(9099/20000)⟩⟩, .regular ⟨.polynomial 94,[0, 756, 64],⟨areaIndex (0,4,9),true,(71127/100000)⟩⟩,
   .regular ⟨.polynomial 56,[760, 22, 10],⟨areaIndex (0,5,7),true,(15411/31250)⟩⟩, .regular ⟨.polynomial 57,[761, 20, 714],⟨areaIndex (0,5,8),true,(160017/500000)⟩⟩,
   .regular ⟨.polynomial 58,[24, 759, 711],⟨areaIndex (0,6,9),true,(239533/500000)⟩⟩, .regular ⟨.polynomial 2,[9, 753, 739],⟨areaIndex (1,2,4),true,(51947/100000)⟩⟩,
   .regular ⟨.polynomial 3,[36, 752, 738],⟨areaIndex (1,2,5),true,(492377/1000000)⟩⟩, .regular ⟨.polynomial 79,[43, 753, 21],⟨areaIndex (1,4,5),true,(83409/250000)⟩⟩,
   .regular ⟨.polynomial 5,[754, 65, 16],⟨areaIndex (1,5,7),true,(504883/1000000)⟩⟩, .regular ⟨.polynomial 59,[755, 42, 720],⟨areaIndex (1,5,8),true,(340721/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(340721/1000000)⟩, ⟨areaIndex (1,5,7),true,(504883/1000000)⟩, ⟨areaIndex (1,4,5),true,(83409/250000)⟩,
   ⟨areaIndex (1,2,5),true,(492377/1000000)⟩, ⟨areaIndex (1,2,4),true,(51947/100000)⟩, ⟨areaIndex (0,6,9),true,(239533/500000)⟩,
   ⟨areaIndex (0,5,8),true,(160017/500000)⟩, ⟨areaIndex (0,5,7),true,(15411/31250)⟩, ⟨areaIndex (0,4,9),true,(71127/100000)⟩,
   ⟨areaIndex (0,4,7),true,(9099/20000)⟩, ⟨areaIndex (0,2,4),true,(66257/125000)⟩, ⟨areaIndex (2,3,5),true,(726331/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 62,[21, 738, 72],⟨areaIndex (2,5,9),true,(79503/200000)⟩⟩, .regular ⟨.polynomial 64,[734, 65, 36],⟨areaIndex (3,5,7),true,(396493/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[73, 726, 37],⟨areaIndex (4,5,7),true,(83001/250000)⟩⟩, .regular ⟨.polynomial 65,[729, 727, 15],⟨areaIndex (4,6,7),true,(162987/500000)⟩⟩,
   .regular ⟨.polynomial 66,[730, 35, 38],⟨areaIndex (4,6,9),true,(395243/1000000)⟩⟩, .regular ⟨.polynomial 95,[788, 59, 786, 767, 713],⟨areaIndex (0,1,9),true,(1586/15625)⟩⟩,
   .regular ⟨.polynomial 96,[787, 37, 14, 764, 710],⟨areaIndex (0,4,8),true,(19537/200000)⟩⟩, .regular ⟨.polynomial 9,[767, 749, 763, 18, 714],⟨areaIndex (3,5,6),true,(44257/250000)⟩⟩,
   .regular ⟨.polynomial 91,[10, 26, 764, 5, 44],⟨areaIndex (4,5,6),true,(97017/1000000)⟩⟩, .regular ⟨.polynomial 86,[31, 82, 774, 64, 48],⟨areaIndex (1,7,9),true,(99531/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[19, 727, 775, 6, 35],⟨areaIndex (4,7,9),true,(32787/200000)⟩⟩, .regular ⟨.polynomial 98,[18, 728, 776, 29, 36],⟨areaIndex (5,7,9),true,(25201/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(25201/200000)⟩, ⟨areaIndex (4,7,9),true,(32787/200000)⟩, ⟨areaIndex (1,7,9),true,(99531/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(97017/1000000)⟩, ⟨areaIndex (3,5,6),true,(44257/250000)⟩, ⟨areaIndex (0,4,8),true,(19537/200000)⟩,
   ⟨areaIndex (0,1,9),true,(1586/15625)⟩, ⟨areaIndex (4,6,9),true,(395243/1000000)⟩, ⟨areaIndex (4,6,7),true,(162987/500000)⟩,
   ⟨areaIndex (4,5,7),true,(83001/250000)⟩, ⟨areaIndex (3,5,7),true,(396493/1000000)⟩, ⟨areaIndex (2,5,9),true,(79503/200000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 67,[770, 47, 12, 736, 44],⟨areaIndex (4,5,8),true,(112663/1000000)⟩⟩, .regular ⟨.polynomial 97,[16, 18, 12, 792, 775, 781, 715],⟨areaIndex (0,2,6),true,(295451/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[18, 779, 63, 36, 776, 23, 718],⟨areaIndex (0,2,7),true,(1863/12500)⟩⟩, .regular ⟨.polynomial 69,[733, 19, 752, 17, 14, 773, 719],⟨areaIndex (2,5,8),true,(205257/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[787, 6, 11, 38, 21, 71, 729],⟨areaIndex (1,6,7),true,(307321/1000000)⟩⟩, .regular ⟨.polynomial 71,[24, 761, 52, 27, 23, 762, 716],⟨areaIndex (0,7,8),true,(53143/200000)⟩⟩,
   .regular ⟨.polynomial 72,[19, 762, 53, 22, 18, 763, 717],⟨areaIndex (1,7,8),true,(67209/250000)⟩⟩, .regular ⟨.polynomial 22,[17, 763, 54, 71, 752, 764, 718],⟨areaIndex (3,7,8),true,(88701/500000)⟩⟩,
   .regular ⟨.polynomial 23,[753, 69, 738, 72, 68, 764, 719],⟨areaIndex (3,8,9),true,(97219/500000)⟩⟩, .regular ⟨.polynomial 27,[70, 777, 75, 763, 783, 12, 729],⟨areaIndex (5,6,9),true,(139299/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[74, 57, 767, 755, 770, 9, 72],⟨areaIndex (3,4,7),true,(207771/1000000)⟩⟩, .regular ⟨.polynomial 83,[39, 16, 767],⟨areaIndex (0,2,4),true,(33131/62500)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(33131/62500)⟩, ⟨areaIndex (3,4,7),true,(207771/1000000)⟩, ⟨areaIndex (5,6,9),true,(139299/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(97219/500000)⟩, ⟨areaIndex (3,7,8),true,(88701/500000)⟩, ⟨areaIndex (1,7,8),true,(67209/250000)⟩,
   ⟨areaIndex (0,7,8),true,(53143/200000)⟩, ⟨areaIndex (1,6,7),true,(307321/1000000)⟩, ⟨areaIndex (2,5,8),true,(205257/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1863/12500)⟩, ⟨areaIndex (0,2,6),true,(295451/1000000)⟩, ⟨areaIndex (4,5,8),true,(112663/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 75,[10, 792, 766],⟨areaIndex (0,2,5),true,(481451/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 7, 749],⟨areaIndex (0,4,7),true,(1141/2500)⟩⟩,
   .regular ⟨.polynomial 76,[0, 791, 15],⟨areaIndex (0,4,9),true,(142667/200000)⟩⟩, .regular ⟨.polynomial 38,[73, 783, 18],⟨areaIndex (1,4,5),true,(66741/200000)⟩⟩,
   .regular ⟨.polynomial 39,[786, 9, 752],⟨areaIndex (1,4,7),true,(113709/250000)⟩⟩, .regular ⟨.polynomial 87,[0, 19, 18],⟨areaIndex (1,4,9),true,(359151/500000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 20, 746],⟨areaIndex (1,8,9),true,(461367/1000000)⟩⟩, .regular ⟨.polynomial 84,[779, 776, 8],⟨areaIndex (2,3,4),true,(393771/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[776, 16, 19],⟨areaIndex (2,4,5),true,(10273/25000)⟩⟩, .regular ⟨.polynomial 43,[732, 777, 20],⟨areaIndex (2,5,8),false,(16563/50000)⟩⟩,
   .regular ⟨.polynomial 45,[779, 772, 23],⟨areaIndex (2,4,9),true,(69987/200000)⟩⟩, .regular ⟨.polynomial 47,[768, 14, 753],⟨areaIndex (3,5,9),true,(190219/500000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(190219/500000)⟩, ⟨areaIndex (2,4,9),true,(69987/200000)⟩, ⟨areaIndex (2,5,8),false,(16563/50000)⟩,
   ⟨areaIndex (2,4,5),true,(10273/25000)⟩, ⟨areaIndex (2,3,4),true,(393771/1000000)⟩, ⟨areaIndex (1,8,9),true,(461367/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(359151/500000)⟩, ⟨areaIndex (1,4,7),true,(113709/250000)⟩, ⟨areaIndex (1,4,5),true,(66741/200000)⟩,
   ⟨areaIndex (0,4,9),true,(142667/200000)⟩, ⟨areaIndex (0,4,7),true,(1141/2500)⟩, ⟨areaIndex (0,2,5),true,(481451/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 85,[23, 760, 71],⟨areaIndex (4,5,7),true,(20759/62500)⟩⟩, .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [33, 74] ⟨areaIndex (1,4,6),true,(143817/1000000)⟩,
   .regular ⟨.polynomial 50,[49],⟨areaIndex (3,4,5),false,(273669/1000000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,3,4),false,(14727/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[754, 31, 808, 811, 57, 798, 40],⟨areaIndex (1,6,8),true,(19343/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[754, 30, 806, 15, 824, 45, 803],⟨areaIndex (1,2,7),true,(138063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,1,5, false⟩,[57, 763, 69, 810, 822, 55],⟨areaIndex (1,5,6),false,(195333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 6,1,2, false⟩,[754, 21, 48, 811, 826, 46, 805],⟨areaIndex (1,2,6),true,(19399/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,0,4, false⟩,[67, 761, 809, 74, 815, 757],⟨areaIndex (0,4,7),false,(606133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[68, 762, 810, 75, 826, 7, 749],⟨areaIndex (1,4,7),false,(571389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,6), 7,1,5, false⟩,[69, 763, 811, 76, 826, 3, 748],⟨areaIndex (1,5,7),false,(686173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,5,8, true⟩,[70, 764, 812, 77, 53, 768, 765],⟨areaIndex (5,7,8),true,(63283/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(63283/500000)⟩, ⟨areaIndex (1,5,7),false,(686173/1000000)⟩, ⟨areaIndex (1,4,7),false,(571389/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(606133/1000000)⟩, ⟨areaIndex (1,2,6),true,(19399/62500)⟩, ⟨areaIndex (1,5,6),false,(195333/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(138063/1000000)⟩, ⟨areaIndex (1,6,8),true,(19343/125000)⟩, ⟨areaIndex (2,3,4),false,(14727/25000)⟩,
   ⟨areaIndex (3,4,5),false,(273669/1000000)⟩, ⟨areaIndex (1,4,6),true,(143817/1000000)⟩, ⟨areaIndex (4,5,7),true,(20759/62500)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,9, true⟩,[2, 772, 29, 806, 42, 761, 77],⟨areaIndex (0,8,9),false,(615599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[3, 773, 30, 807, 3],⟨areaIndex (1,7,8),false,(385389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[4, 774, 31, 808, 20, 39],⟨areaIndex (4,8,9),true,(71797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,6, true⟩,[755, 40, 41, 22, 830, 822, 56],⟨areaIndex (0,6,7),true,(9221/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[756, 1, 21, 810, 833, 25],⟨areaIndex (0,4,8),true,(97993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[757, 2, 22, 811, 832, 824, 58],⟨areaIndex (0,6,8),true,(134317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[758, 3, 23, 812, 763, 14, 801],⟨areaIndex (2,3,8),false,(554069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,4,5, false⟩,[8, 73, 38, 811, 27, 18],⟨areaIndex (4,5,6),true,(19419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,0,9, true⟩,[69, 777, 15, 812, 50, 767, 7],⟨areaIndex (0,6,9),false,(157151/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[17, 34, 802, 805, 840, 839, 838],⟨areaIndex (0,1,7),true,(27839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[18, 35, 803, 806, 69, 25],⟨areaIndex (2,5,7),true,(179541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[19, 36, 804, 807, 758, 20],⟨areaIndex (4,5,7),false,(102649/250000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(102649/250000)⟩, ⟨areaIndex (2,5,7),true,(179541/1000000)⟩, ⟨areaIndex (0,1,7),true,(27839/250000)⟩,
   ⟨areaIndex (0,6,9),false,(157151/250000)⟩, ⟨areaIndex (4,5,6),true,(19419/200000)⟩, ⟨areaIndex (2,3,8),false,(554069/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(134317/1000000)⟩, ⟨areaIndex (0,4,8),true,(97993/1000000)⟩, ⟨areaIndex (0,6,7),true,(9221/31250)⟩,
   ⟨areaIndex (4,8,9),true,(71797/500000)⟩, ⟨areaIndex (1,7,8),false,(385389/1000000)⟩, ⟨areaIndex (0,8,9),false,(615599/1000000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,5,6, false⟩,[5, 40, 799, 808, 802, 52, 781],⟨areaIndex (5,6,7),true,(3347/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 13, 785, 48, 37, 36, 46],⟨areaIndex (0,2,8),true,(341791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 14, 786, 49, 66, 65, 20],⟨areaIndex (1,2,8),true,(335883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,6,7, false⟩,[759, 781, 12, 50, 59, 2, 780],⟨areaIndex (6,7,8),true,(70001/500000)⟩⟩,
   .regular ⟨.polynomial 78,[2, 11, 808],⟨areaIndex (0,2,4),true,(33299/62500)⟩⟩, .regular ⟨.polynomial 55,[12, 47, 789],⟨areaIndex (0,4,7),true,(114177/250000)⟩⟩,
   .regular ⟨.polynomial 94,[0, 831, 55],⟨areaIndex (0,4,9),true,(713643/1000000)⟩⟩, .regular ⟨.polynomial 56,[835, 15, 6],⟨areaIndex (0,5,7),true,(61897/125000)⟩⟩,
   .regular ⟨.polynomial 57,[836, 14, 789],⟨areaIndex (0,5,8),true,(320317/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 834, 786],⟨areaIndex (0,6,9),true,(30067/62500)⟩⟩,
   .regular ⟨.polynomial 58,[13, 835, 787],⟨areaIndex (0,6,7),false,(110651/250000)⟩⟩, .regular ⟨.polynomial 2,[8, 829, 815],⟨areaIndex (1,2,4),true,(521883/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(521883/1000000)⟩, ⟨areaIndex (0,6,7),false,(110651/250000)⟩, ⟨areaIndex (0,6,9),true,(30067/62500)⟩,
   ⟨areaIndex (0,5,8),true,(320317/1000000)⟩, ⟨areaIndex (0,5,7),true,(61897/125000)⟩, ⟨areaIndex (0,4,9),true,(713643/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(114177/250000)⟩, ⟨areaIndex (0,2,4),true,(33299/62500)⟩, ⟨areaIndex (6,7,8),true,(70001/500000)⟩,
   ⟨areaIndex (1,2,8),true,(335883/1000000)⟩, ⟨areaIndex (0,2,8),true,(341791/1000000)⟩, ⟨areaIndex (5,6,7),true,(3347/31250)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 3,[28, 828, 814],⟨areaIndex (1,2,5),true,(7756/15625)⟩⟩, .regular ⟨.polynomial 79,[35, 829, 17],⟨areaIndex (1,4,5),true,(41739/125000)⟩⟩,
   .regular ⟨.polynomial 5,[830, 57, 13],⟨areaIndex (1,5,7),true,(20297/40000)⟩⟩, .regular ⟨.polynomial 59,[831, 34, 796],⟨areaIndex (1,5,8),true,(42593/125000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 814, 64],⟨areaIndex (2,5,9),true,(199273/500000)⟩⟩, .regular ⟨.polynomial 89,[64, 801, 29],⟨areaIndex (4,5,7),true,(332229/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[804, 802, 14],⟨areaIndex (4,6,7),true,(163001/500000)⟩⟩, .regular ⟨.polynomial 96,[860, 28, 12, 837, 783],⟨areaIndex (0,4,8),true,(49013/500000)⟩⟩,
   .regular ⟨.polynomial 91,[6, 19, 836, 2, 33],⟨areaIndex (4,5,6),true,(24287/250000)⟩⟩, .regular ⟨.polynomial 86,[23, 70, 846, 52, 36],⟨areaIndex (1,7,9),true,(99903/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[16, 799, 847, 3, 11],⟨areaIndex (4,7,9),true,(164463/1000000)⟩⟩, .regular ⟨.polynomial 98,[15, 800, 848, 22, 12],⟨areaIndex (5,7,9),true,(126551/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(126551/1000000)⟩, ⟨areaIndex (4,7,9),true,(164463/1000000)⟩, ⟨areaIndex (1,7,9),true,(99903/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(24287/250000)⟩, ⟨areaIndex (0,4,8),true,(49013/500000)⟩, ⟨areaIndex (4,6,7),true,(163001/500000)⟩,
   ⟨areaIndex (4,5,7),true,(332229/1000000)⟩, ⟨areaIndex (2,5,9),true,(199273/500000)⟩, ⟨areaIndex (1,5,8),true,(42593/125000)⟩,
   ⟨areaIndex (1,5,7),true,(20297/40000)⟩, ⟨areaIndex (1,4,5),true,(41739/125000)⟩, ⟨areaIndex (1,2,5),true,(7756/15625)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 67,[842, 36, 8, 808, 34],⟨areaIndex (4,5,8),true,(1762/15625)⟩⟩, .regular ⟨.polynomial 97,[12, 15, 8, 864, 847, 853, 787],⟨areaIndex (0,2,6),true,(298611/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 830, 38, 21, 17, 831, 785],⟨areaIndex (0,7,8),true,(266841/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 831, 39, 15, 11, 832, 786],⟨areaIndex (1,7,8),true,(269931/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[821, 53, 806, 56, 52, 832, 787],⟨areaIndex (3,8,9),true,(24339/125000)⟩⟩, .regular ⟨.polynomial 74,[57, 41, 834, 822, 837, 4, 55],⟨areaIndex (3,4,7),true,(104109/500000)⟩⟩,
   .regular ⟨.polynomial 83,[28, 10, 834],⟨areaIndex (0,2,4),true,(532817/1000000)⟩⟩, .regular ⟨.polynomial 75,[5, 859, 833],⟨areaIndex (0,2,5),true,(484611/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[863, 860, 11],⟨areaIndex (0,4,5),true,(70787/250000)⟩⟩, .regular ⟨.polynomial 100,[25, 858, 9],⟨areaIndex (0,5,9),true,(714727/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 859, 810],⟨areaIndex (0,8,9),true,(452841/1000000)⟩⟩, .regular ⟨.polynomial 38,[57, 851, 14],⟨areaIndex (1,4,5),true,(66793/200000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(66793/200000)⟩, ⟨areaIndex (0,8,9),true,(452841/1000000)⟩, ⟨areaIndex (0,5,9),true,(714727/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(70787/250000)⟩, ⟨areaIndex (0,2,5),true,(484611/1000000)⟩, ⟨areaIndex (0,2,4),true,(532817/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(104109/500000)⟩, ⟨areaIndex (3,8,9),true,(24339/125000)⟩, ⟨areaIndex (1,7,8),true,(269931/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(266841/1000000)⟩, ⟨areaIndex (0,2,6),true,(298611/1000000)⟩, ⟨areaIndex (4,5,8),true,(1762/15625)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 39,[854, 8, 820],⟨areaIndex (1,4,7),true,(455931/1000000)⟩⟩, .regular ⟨.polynomial 87,[0, 15, 14],⟨areaIndex (1,4,9),true,(720297/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 16, 814],⟨areaIndex (1,8,9),true,(231417/500000)⟩⟩, .regular ⟨.polynomial 47,[832, 10, 817],⟨areaIndex (3,5,9),true,(47589/125000)⟩⟩,
   .regular ⟨.polynomial 85,[15, 824, 52],⟨areaIndex (4,5,7),true,(166167/500000)⟩⟩, .regular ⟨.polynomial 48,[16, 50, 819],⟨areaIndex (4,5,9),true,(174681/500000)⟩⟩,
   .support 77 ⟨areaIndex (4,6,7), areaIndex (1,4,7), areaIndex (1,4,6), (1023/1000)⟩ [23, 56] ⟨areaIndex (1,4,6),true,(35979/250000)⟩, .regular ⟨.barycentric ⟨(0,9,6), 7,1,4, false⟩,[46, 820, 868, 51, 884, 0, 807],⟨areaIndex (1,4,7),false,(571177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,3,4, false⟩,[0, 828, 16, 862, 865, 14],⟨areaIndex (3,4,8),true,(124461/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(124461/1000000)⟩, ⟨areaIndex (1,4,7),false,(571177/1000000)⟩, ⟨areaIndex (1,4,6),true,(35979/250000)⟩,
   ⟨areaIndex (4,5,9),true,(174681/500000)⟩, ⟨areaIndex (4,5,7),true,(166167/500000)⟩, ⟨areaIndex (3,5,9),true,(47589/125000)⟩,
   ⟨areaIndex (1,8,9),true,(231417/500000)⟩, ⟨areaIndex (1,4,9),true,(720297/1000000)⟩, ⟨areaIndex (1,4,7),true,(455931/1000000)⟩] ++ state65

theorem steps66_checked : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(532817/1000000)⟩, ⟨areaIndex (0,2,5),true,(484611/1000000)⟩, ⟨areaIndex (0,4,5),true,(70787/250000)⟩,
   ⟨areaIndex (0,5,7),true,(61897/125000)⟩, ⟨areaIndex (0,5,8),true,(320317/1000000)⟩, ⟨areaIndex (0,5,9),true,(714727/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(30067/62500)⟩, ⟨areaIndex (0,8,9),true,(452841/1000000)⟩, ⟨areaIndex (1,2,4),true,(521883/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(66793/200000)⟩, ⟨areaIndex (1,4,7),true,(455931/1000000)⟩, ⟨areaIndex (1,4,9),true,(720297/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(42593/125000)⟩, ⟨areaIndex (1,8,9),true,(231417/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(124461/1000000)⟩, ⟨areaIndex (3,5,9),true,(47589/125000)⟩,
   ⟨areaIndex (4,5,7),true,(166167/500000)⟩, ⟨areaIndex (4,5,8),true,(1762/15625)⟩, ⟨areaIndex (4,5,9),true,(174681/500000)⟩,
   ⟨areaIndex (4,6,7),true,(163001/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  have hb65 := replayFast_sound hs hx hr hb64 steps64_checked
  have hb66 := replayFast_sound hs hx hr hb65 steps65_checked
  have hb67 := replayFast_sound hs hx hr hb66 steps66_checked
  have hsub : exported.all (state66.contains) = true := by decide +kernel
  intro e he
  exact hb67 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlpStage1
