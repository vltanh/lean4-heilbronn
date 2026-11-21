module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((29401/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(78551/200000)), ((614811/1000000),(1)), ((21133/200000),(621323/1000000)), ((70439/500000),(774649/1000000)), ((291553/500000),(87903/100000)), ((81109/250000),(340161/500000)), ((39739/200000),(314767/500000)), ((77367/250000),(807089/1000000)), ((436289/500000),(1)), ((119863/1000000),(497159/1000000))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(25215971759/40000000000)⟩, ⟨areaIndex (2,4,5),false,(290521928679/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(37265707/40000000)⟩, ⟨areaIndex (2,3,4),false,(83577731/100000000)⟩, ⟨areaIndex (1,5,9),false,(189370444101/200000000000)⟩,
   ⟨areaIndex (1,5,8),false,(121828854371/200000000000)⟩, ⟨areaIndex (1,4,7),false,(154667/200000)⟩, ⟨areaIndex (1,4,5),false,(78551/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(6016355871/8000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩, ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩,
   ⟨areaIndex (0,1,7),false,(90117070787/200000000000)⟩, ⟨areaIndex (0,1,4),false,(78551/200000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(2776117743/25000000000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩, ⟨areaIndex (0,2,9),true,(51137367037/500000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(9544613699/20000000000)⟩, ⟨areaIndex (0,1,9),true,(52294908407/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (25215971759/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (290521928679/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37265707/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (83577731/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189370444101/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (121828854371/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (154667/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (6016355871/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (411492664307/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844250376029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (90117070787/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (2776117743/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82953031773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (51137367037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (9544613699/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (52294908407/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,6,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 1 3 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 4 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 3 1 5 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 3 4 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 3 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 6 1 5 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 7 0 1 2 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 2 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 9 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,2,4)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,5,7)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,6,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,5,8,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,4,7,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (3,5,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def terms36 : SignedPoly := [((-1),[(0,2,4),(0,4,7)]), ((-105741/100000),[(0,2,4)]), ((105741/100000),[(0,2,7)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 2 9 7 4 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((-1),[(1,5,7),(1,4,5)]), ((105741/100000),[(1,5,7)]), ((-105741/100000),[(1,4,7)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 7 3 4 5 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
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

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (1,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,6) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,5,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 9 0 1 3 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 7 9 0 2 3 4

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,8,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 1 3 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,3,5,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (3,6,9) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[61, 57, 47],⟨areaIndex (1,2,3),true,(74261/250000)⟩⟩, .regular ⟨.polynomial 0,[15, 58, 48],⟨areaIndex (1,2,7),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 1,[5, 49, 44],⟨areaIndex (3,5,7),false,(559643/1000000)⟩⟩, .regular ⟨.polynomial 2,[83, 56, 80, 64, 15],⟨areaIndex (0,1,7),true,(19299/200000)⟩⟩,
   .regular ⟨.polynomial 3,[78, 45, 77, 48, 6],⟨areaIndex (0,2,8),true,(31147/200000)⟩⟩, .regular ⟨.polynomial 4,[55, 48, 53, 50, 8],⟨areaIndex (2,4,6),true,(124947/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 46, 52, 51, 9],⟨areaIndex (2,4,9),true,(30407/200000)⟩⟩, .regular ⟨.polynomial 6,[66, 54, 64, 57, 21],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 55, 65, 57, 22],⟨areaIndex (3,5,7),true,(93/500)⟩⟩, .regular ⟨.polynomial 8,[87, 53, 83, 64, 22],⟨areaIndex (0,4,8),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 9,[73, 34, 62, 51, 11],⟨areaIndex (1,5,8),true,(71771/500000)⟩⟩, .regular ⟨.polynomial 10,[65, 37, 64, 38, 17],⟨areaIndex (5,6,7),true,(120153/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(120153/1000000)⟩, ⟨areaIndex (1,5,8),true,(71771/500000)⟩, ⟨areaIndex (0,4,8),true,(47927/500000)⟩,
   ⟨areaIndex (3,5,7),true,(93/500)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩, ⟨areaIndex (2,4,9),true,(30407/200000)⟩,
   ⟨areaIndex (2,4,6),true,(124947/1000000)⟩, ⟨areaIndex (0,2,8),true,(31147/200000)⟩, ⟨areaIndex (0,1,7),true,(19299/200000)⟩,
   ⟨areaIndex (3,5,7),false,(559643/1000000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (1,2,3),true,(74261/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[57, 48, 52, 49, 15],⟨areaIndex (4,5,9),true,(111403/1000000)⟩⟩, .regular ⟨.polynomial 12,[62, 37, 54, 49, 14],⟨areaIndex (3,5,8),true,(71771/500000)⟩⟩,
   .regular ⟨.polynomial 13,[71, 56, 67, 61, 11],⟨areaIndex (1,2,7),true,(16169/100000)⟩⟩, .regular ⟨.polynomial 14,[72, 40, 68, 48, 12],⟨areaIndex (1,7,9),true,(130781/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[69, 44, 0, 47, 23],⟨areaIndex (5,7,9),true,(49593/500000)⟩⟩, .regular ⟨.polynomial 16,[58, 85, 41, 92, 57, 86, 35],⟨areaIndex (2,8,9),true,(27347/250000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 96, 71, 88, 75, 85, 28],⟨areaIndex (0,4,7),true,(319293/1000000)⟩⟩, .regular ⟨.polynomial 18,[47, 18, 57, 78, 12, 76, 28],⟨areaIndex (2,4,7),true,(69777/500000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 66, 3, 19, 72, 67, 23],⟨areaIndex (1,7,9),true,(170179/1000000)⟩⟩, .regular ⟨.polynomial 20,[52, 67, 49, 70, 8, 68, 25],⟨areaIndex (5,7,9),true,(1562/15625)⟩⟩,
   .regular ⟨.polynomial 21,[91, 62, 54, 95, 90, 63, 25],⟨areaIndex (0,8,9),true,(69627/500000)⟩⟩, .regular ⟨.polynomial 22,[76, 62, 1, 85, 2, 66, 28],⟨areaIndex (2,6,7),true,(47349/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(47349/500000)⟩, ⟨areaIndex (0,8,9),true,(69627/500000)⟩, ⟨areaIndex (5,7,9),true,(1562/15625)⟩,
   ⟨areaIndex (1,7,9),true,(170179/1000000)⟩, ⟨areaIndex (2,4,7),true,(69777/500000)⟩, ⟨areaIndex (0,4,7),true,(319293/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(27347/250000)⟩, ⟨areaIndex (5,7,9),true,(49593/500000)⟩, ⟨areaIndex (1,7,9),true,(130781/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(16169/100000)⟩, ⟨areaIndex (3,5,8),true,(71771/500000)⟩, ⟨areaIndex (4,5,9),true,(111403/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[104, 16, 98, 81, 102, 71, 37],⟨areaIndex (0,3,7),true,(28067/250000)⟩⟩, .regular ⟨.polynomial 24,[99, 48, 18, 89, 96, 54, 41],⟨areaIndex (2,7,8),true,(100203/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 64, 71, 59, 75, 54, 30],⟨areaIndex (5,7,9),true,(118617/1000000)⟩⟩, .regular ⟨.polynomial 26,[107, 49, 101],⟨areaIndex (1,2,4),true,(78849/200000)⟩⟩,
   .regular ⟨.polynomial 27,[105, 49, 81],⟨areaIndex (0,5,7),true,(168207/500000)⟩⟩, .regular ⟨.polynomial 28,[14, 86, 76],⟨areaIndex (1,2,3),true,(34769/100000)⟩⟩,
   .regular ⟨.polynomial 29,[87, 9, 63],⟨areaIndex (1,3,9),true,(356179/1000000)⟩⟩, .regular ⟨.polynomial 30,[78, 7, 66],⟨areaIndex (2,3,6),true,(140349/500000)⟩⟩,
   .regular ⟨.polynomial 31,[79, 6, 66],⟨areaIndex (2,3,8),true,(286203/1000000)⟩⟩, .regular ⟨.polynomial 32,[74, 7, 59],⟨areaIndex (2,5,7),true,(286203/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[75, 16, 58],⟨areaIndex (2,5,9),true,(73847/250000)⟩⟩, .regular ⟨.polynomial 34,[27, 68, 63],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(73847/250000)⟩, ⟨areaIndex (2,5,7),true,(286203/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(286203/1000000)⟩, ⟨areaIndex (2,3,6),true,(140349/500000)⟩, ⟨areaIndex (1,3,9),true,(356179/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(34769/100000)⟩, ⟨areaIndex (0,5,7),true,(168207/500000)⟩, ⟨areaIndex (1,2,4),true,(78849/200000)⟩,
   ⟨areaIndex (5,7,9),true,(118617/1000000)⟩, ⟨areaIndex (2,7,8),true,(100203/1000000)⟩, ⟨areaIndex (0,3,7),true,(28067/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[27, 69, 9],⟨areaIndex (3,5,9),true,(397617/1000000)⟩⟩, .support 36 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (105741/100000)⟩ [111, 54] ⟨areaIndex (0,2,7),true,(200417/1000000)⟩,
   .support 37 ⟨areaIndex (1,5,7), areaIndex (1,4,5), areaIndex (1,4,7), (105741/100000)⟩ [91, 46] ⟨areaIndex (1,4,7),true,(218113/500000)⟩, .regular ⟨.polynomial 38,[9],⟨areaIndex (1,2,5),true,(34769/100000)⟩⟩,
   .regular ⟨.polynomial 39,[77],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 40,[86],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[62, 89, 17, 4, 109, 87, 79],⟨areaIndex (4,5,7),true,(58867/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[61, 29, 108, 112, 39, 100, 96],⟨areaIndex (1,7,8),true,(78537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[62, 30, 109, 113, 120, 13, 96],⟨areaIndex (1,8,9),true,(96727/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[60, 69, 22, 110, 26, 2, 73],⟨areaIndex (4,7,8),true,(15103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[60, 93, 103, 31, 59, 57],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[61, 94, 104, 32, 59, 57],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (4,7,8),true,(15103/125000)⟩,
   ⟨areaIndex (1,8,9),true,(96727/500000)⟩, ⟨areaIndex (1,7,8),true,(78537/500000)⟩, ⟨areaIndex (4,5,7),true,(58867/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(34769/100000)⟩,
   ⟨areaIndex (1,4,7),true,(218113/500000)⟩, ⟨areaIndex (0,2,7),true,(200417/1000000)⟩, ⟨areaIndex (3,5,9),true,(397617/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[62, 95, 105, 33, 8, 7],⟨areaIndex (2,5,7),false,(308661/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[63, 96, 106, 34, 105, 94, 86],⟨areaIndex (4,5,7),true,(59813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 4, 6, 105, 127, 117, 21],⟨areaIndex (0,5,8),true,(122841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 39, 102, 105, 111, 16, 89],⟨areaIndex (2,6,9),true,(11571/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[4, 78, 8, 41, 112, 17, 90],⟨areaIndex (2,8,9),true,(65679/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[58, 77, 8, 42, 14, 3, 81],⟨areaIndex (4,7,8),true,(132151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[12, 46, 34, 101, 67, 65],⟨areaIndex (1,4,7),false,(756459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 46, 21, 102, 135, 134, 132],⟨areaIndex (0,1,7),true,(29423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 42, 97, 23, 136, 135, 133],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[58, 81, 4, 98, 106, 20],⟨areaIndex (3,5,8),true,(161041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[58, 86, 91, 50, 28, 30, 118],⟨areaIndex (1,2,7),true,(83749/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[59, 87, 92, 51, 108, 104, 24],⟨areaIndex (2,5,7),true,(168923/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(168923/500000)⟩, ⟨areaIndex (1,2,7),true,(83749/500000)⟩, ⟨areaIndex (3,5,8),true,(161041/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(29423/250000)⟩, ⟨areaIndex (1,4,7),false,(756459/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(132151/1000000)⟩, ⟨areaIndex (2,8,9),true,(65679/500000)⟩, ⟨areaIndex (2,6,9),true,(11571/100000)⟩,
   ⟨areaIndex (0,5,8),true,(122841/1000000)⟩, ⟨areaIndex (4,5,7),true,(59813/500000)⟩, ⟨areaIndex (2,5,7),false,(308661/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[60, 88, 93, 52, 28, 54, 8],⟨areaIndex (2,6,7),true,(139057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[61, 89, 94, 53, 28, 105, 8],⟨areaIndex (2,7,8),true,(126459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[62, 90, 95, 54, 4, 92, 86],⟨areaIndex (5,7,8),true,(102117/1000000)⟩⟩, .regular ⟨.polynomial 41,[97, 0],⟨areaIndex (2,3,5),true,(701967/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 121, 111],⟨areaIndex (1,2,3),true,(176749/500000)⟩⟩, .regular ⟨.polynomial 42,[17, 21, 2],⟨areaIndex (1,5,8),false,(22783/40000)⟩⟩,
   .regular ⟨.polynomial 1,[25, 113, 6],⟨areaIndex (3,5,7),false,(238077/500000)⟩⟩, .regular ⟨.polynomial 43,[114, 6, 102],⟨areaIndex (2,3,6),true,(325057/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[115, 6, 102],⟨areaIndex (2,3,8),true,(312459/1000000)⟩⟩, .regular ⟨.polynomial 45,[110, 16, 93],⟨areaIndex (2,5,9),true,(158679/500000)⟩⟩,
   .regular ⟨.polynomial 4,[120, 113, 2, 115, 29],⟨areaIndex (2,4,6),true,(142509/1000000)⟩⟩, .regular ⟨.polynomial 46,[31, 8, 124, 112, 22],⟨areaIndex (1,5,8),true,(81033/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(81033/500000)⟩, ⟨areaIndex (2,4,6),true,(142509/1000000)⟩, ⟨areaIndex (2,5,9),true,(158679/500000)⟩,
   ⟨areaIndex (2,3,8),true,(312459/1000000)⟩, ⟨areaIndex (2,3,6),true,(325057/1000000)⟩, ⟨areaIndex (3,5,7),false,(238077/500000)⟩,
   ⟨areaIndex (1,5,8),false,(22783/40000)⟩, ⟨areaIndex (1,2,3),true,(176749/500000)⟩, ⟨areaIndex (2,3,5),true,(701967/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(102117/1000000)⟩, ⟨areaIndex (2,7,8),true,(126459/1000000)⟩, ⟨areaIndex (2,6,7),true,(139057/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[126, 9, 125, 99, 6],⟨areaIndex (5,6,7),true,(129989/1000000)⟩⟩, .regular ⟨.polynomial 12,[9, 97, 114, 36, 74],⟨areaIndex (3,5,8),true,(20277/125000)⟩⟩,
   .regular ⟨.polynomial 13,[131, 14, 127, 121, 7],⟨areaIndex (1,2,7),true,(100767/500000)⟩⟩, .regular ⟨.polynomial 13,[132, 15, 128, 122, 73],⟨areaIndex (3,5,7),true,(1889/10000)⟩⟩,
   .regular ⟨.polynomial 19,[129, 122, 49, 11, 128, 123, 35],⟨areaIndex (1,7,9),true,(3771/20000)⟩⟩, .regular ⟨.polynomial 47,[156, 101, 146, 129, 20, 40, 92],⟨areaIndex (1,3,8),true,(68533/500000)⟩⟩,
   .regular ⟨.polynomial 48,[153, 106, 148, 116, 152, 111, 36],⟨areaIndex (0,7,9),true,(204573/1000000)⟩⟩, .regular ⟨.polynomial 25,[116, 117, 124, 112, 15, 107, 37],⟨areaIndex (5,7,9),true,(4329/31250)⟩⟩,
   .regular ⟨.polynomial 28,[5, 137, 127],⟨areaIndex (1,2,3),true,(193767/500000)⟩⟩, .regular ⟨.polynomial 29,[138, 4, 114],⟨areaIndex (1,3,9),true,(7491/20000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 115, 2],⟨areaIndex (3,5,9),true,(105107/250000)⟩⟩, .regular ⟨.polynomial 38,[2],⟨areaIndex (1,2,5),true,(193767/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(193767/500000)⟩, ⟨areaIndex (3,5,9),true,(105107/250000)⟩, ⟨areaIndex (1,3,9),true,(7491/20000)⟩,
   ⟨areaIndex (1,2,3),true,(193767/500000)⟩, ⟨areaIndex (5,7,9),true,(4329/31250)⟩, ⟨areaIndex (0,7,9),true,(204573/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(68533/500000)⟩, ⟨areaIndex (1,7,9),true,(3771/20000)⟩, ⟨areaIndex (3,5,7),true,(1889/10000)⟩,
   ⟨areaIndex (1,2,7),true,(100767/500000)⟩, ⟨areaIndex (3,5,8),true,(20277/125000)⟩, ⟨areaIndex (5,6,7),true,(129989/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[103, 128, 74, 79, 5, 122, 112],⟨areaIndex (7,8,9),true,(13201/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[103, 11, 34, 154, 29, 142, 138],⟨areaIndex (1,7,8),true,(32211/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[104, 12, 35, 155, 162, 4, 138],⟨areaIndex (1,8,9),true,(51137/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[101, 134, 144, 12, 3, 46],⟨areaIndex (2,5,7),false,(305991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[33, 34, 2, 143, 165, 155, 59],⟨areaIndex (0,5,8),true,(4917/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[41, 16, 140, 143, 149, 19, 127],⟨areaIndex (2,6,9),true,(3693/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[42, 27, 4, 18, 150, 20, 128],⟨areaIndex (2,8,9),true,(136599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[96, 115, 4, 19, 150, 128, 55],⟨areaIndex (3,4,8),true,(91433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[51, 16, 32, 139, 172, 171, 169],⟨areaIndex (0,1,7),true,(122147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[94, 117, 2, 134, 29, 10],⟨areaIndex (3,5,8),true,(165581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[94, 122, 127, 86, 30, 139, 24],⟨areaIndex (2,5,7),true,(21453/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[95, 123, 128, 87, 27, 24, 5],⟨areaIndex (2,6,7),true,(3729/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(3729/25000)⟩, ⟨areaIndex (2,5,7),true,(21453/62500)⟩, ⟨areaIndex (3,5,8),true,(165581/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122147/1000000)⟩, ⟨areaIndex (3,4,8),true,(91433/500000)⟩, ⟨areaIndex (2,8,9),true,(136599/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(3693/31250)⟩, ⟨areaIndex (0,5,8),true,(4917/40000)⟩, ⟨areaIndex (2,5,7),false,(305991/500000)⟩,
   ⟨areaIndex (1,8,9),true,(51137/250000)⟩, ⟨areaIndex (1,7,8),true,(32211/200000)⟩, ⟨areaIndex (7,8,9),true,(13201/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[96, 124, 129, 88, 27, 140, 5],⟨areaIndex (2,7,8),true,(131011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[97, 125, 130, 89, 3, 127, 121],⟨areaIndex (5,7,8),true,(51363/500000)⟩⟩,
   .regular ⟨.polynomial 41,[132, 0],⟨areaIndex (2,3,5),true,(43911/62500)⟩⟩, .regular ⟨.polynomial 42,[51, 13, 1],⟨areaIndex (1,5,8),false,(112997/200000)⟩⟩,
   .regular ⟨.polynomial 1,[59, 147, 5],⟨areaIndex (3,5,7),false,(14711/31250)⟩⟩, .regular ⟨.polynomial 43,[148, 5, 136],⟨areaIndex (2,3,6),true,(8379/25000)⟩⟩,
   .regular ⟨.polynomial 44,[149, 5, 136],⟨areaIndex (2,3,8),true,(317011/1000000)⟩⟩, .regular ⟨.polynomial 45,[144, 12, 127],⟨areaIndex (2,5,9),true,(322599/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[138, 137, 19],⟨areaIndex (3,8,9),true,(36451/125000)⟩⟩, .regular ⟨.polynomial 50,[24, 146, 21, 2, 64],⟨areaIndex (1,2,8),true,(35037/200000)⟩⟩,
   .regular ⟨.polynomial 4,[156, 149, 4, 151, 65],⟨areaIndex (2,4,6),true,(145617/1000000)⟩⟩, .regular ⟨.polynomial 46,[23, 9, 160, 148, 19],⟨areaIndex (1,5,8),true,(85257/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(85257/500000)⟩, ⟨areaIndex (2,4,6),true,(145617/1000000)⟩, ⟨areaIndex (1,2,8),true,(35037/200000)⟩,
   ⟨areaIndex (3,8,9),true,(36451/125000)⟩, ⟨areaIndex (2,5,9),true,(322599/1000000)⟩, ⟨areaIndex (2,3,8),true,(317011/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(8379/25000)⟩, ⟨areaIndex (3,5,7),false,(14711/31250)⟩, ⟨areaIndex (1,5,8),false,(112997/200000)⟩,
   ⟨areaIndex (2,3,5),true,(43911/62500)⟩, ⟨areaIndex (5,7,8),true,(51363/500000)⟩, ⟨areaIndex (2,7,8),true,(131011/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[162, 10, 161, 135, 8],⟨areaIndex (5,6,7),true,(26229/200000)⟩⟩, .regular ⟨.polynomial 12,[10, 133, 150, 26, 110],⟨areaIndex (3,5,8),true,(165671/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[167, 15, 163, 157, 9],⟨areaIndex (1,2,7),true,(102457/500000)⟩⟩, .regular ⟨.polynomial 13,[168, 16, 164, 158, 109],⟨areaIndex (3,5,7),true,(189889/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[165, 158, 32, 31, 164, 159, 71],⟨areaIndex (1,7,9),true,(50377/250000)⟩⟩, .regular ⟨.polynomial 51,[35, 9, 8, 29, 31, 154, 72],⟨areaIndex (1,8,9),true,(211751/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[193, 138, 183, 166, 57, 31, 129],⟨areaIndex (1,3,8),true,(34921/250000)⟩⟩, .regular ⟨.polynomial 25,[152, 153, 160, 148, 16, 143, 73],⟨areaIndex (5,7,9),true,(69303/500000)⟩⟩,
   .regular ⟨.polynomial 52,[185, 27, 6],⟨areaIndex (0,3,5),true,(95399/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 174, 164],⟨areaIndex (1,2,3),true,(195457/500000)⟩⟩,
   .regular ⟨.polynomial 29,[175, 5, 151],⟨areaIndex (1,3,9),true,(96877/250000)⟩⟩, .regular ⟨.polynomial 35,[7, 152, 3],⟨areaIndex (3,5,9),true,(84299/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(84299/200000)⟩, ⟨areaIndex (1,3,9),true,(96877/250000)⟩, ⟨areaIndex (1,2,3),true,(195457/500000)⟩,
   ⟨areaIndex (0,3,5),true,(95399/250000)⟩, ⟨areaIndex (5,7,9),true,(69303/500000)⟩, ⟨areaIndex (1,3,8),true,(34921/250000)⟩,
   ⟨areaIndex (1,8,9),true,(211751/1000000)⟩, ⟨areaIndex (1,7,9),true,(50377/250000)⟩, ⟨areaIndex (3,5,7),true,(189889/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(102457/500000)⟩, ⟨areaIndex (3,5,8),true,(165671/1000000)⟩, ⟨areaIndex (5,6,7),true,(26229/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[2],⟨areaIndex (1,2,5),true,(195457/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[139, 11, 32, 190, 28, 178, 174],⟨areaIndex (1,7,8),true,(161991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[136, 169, 179, 11, 1, 81],⟨areaIndex (2,5,7),false,(611529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[136, 167, 178, 17, 10, 161, 151],⟨areaIndex (7,8,9),true,(53003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[135, 32, 179, 9, 201, 7, 191],⟨areaIndex (0,5,8),true,(123011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[77, 16, 176, 179, 185, 21, 163],⟨areaIndex (2,6,9),true,(29691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[78, 28, 4, 18, 186, 22, 164],⟨areaIndex (2,8,9),true,(137877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[132, 151, 13, 19, 186, 164, 91],⟨areaIndex (3,4,8),true,(92459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[87, 16, 33, 175, 208, 207, 205],⟨areaIndex (0,1,7),true,(122613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[130, 153, 2, 170, 30, 9],⟨areaIndex (3,5,8),true,(165829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[130, 158, 163, 122, 31, 175, 26],⟨areaIndex (2,5,7),true,(86091/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[131, 159, 164, 123, 29, 24, 5],⟨areaIndex (2,6,7),true,(473/3125)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(473/3125)⟩, ⟨areaIndex (2,5,7),true,(86091/250000)⟩, ⟨areaIndex (3,5,8),true,(165829/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122613/1000000)⟩, ⟨areaIndex (3,4,8),true,(92459/500000)⟩, ⟨areaIndex (2,8,9),true,(137877/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(29691/250000)⟩, ⟨areaIndex (0,5,8),true,(123011/1000000)⟩, ⟨areaIndex (7,8,9),true,(53003/500000)⟩,
   ⟨areaIndex (2,5,7),false,(611529/1000000)⟩, ⟨areaIndex (1,7,8),true,(161991/1000000)⟩, ⟨areaIndex (1,2,5),true,(195457/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[132, 160, 165, 124, 29, 176, 5],⟨areaIndex (2,7,8),true,(65937/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[133, 161, 166, 125, 3, 163, 157],⟨areaIndex (5,7,8),true,(102759/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[168, 0],⟨areaIndex (2,3,5),true,(702609/1000000)⟩⟩, .regular ⟨.polynomial 42,[87, 13, 1],⟨areaIndex (1,5,8),false,(35251/62500)⟩⟩,
   .regular ⟨.polynomial 1,[95, 183, 5],⟨areaIndex (3,5,7),false,(117409/250000)⟩⟩, .regular ⟨.polynomial 43,[184, 5, 172],⟨areaIndex (2,3,6),true,(4217/12500)⟩⟩,
   .regular ⟨.polynomial 44,[185, 5, 172],⟨areaIndex (2,3,8),true,(158937/500000)⟩⟩, .regular ⟨.polynomial 45,[180, 12, 163],⟨areaIndex (2,5,9),true,(323877/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[174, 173, 16],⟨areaIndex (3,8,9),true,(146003/500000)⟩⟩, .regular ⟨.polynomial 50,[23, 182, 20, 2, 100],⟨areaIndex (1,2,8),true,(35417/200000)⟩⟩,
   .regular ⟨.polynomial 4,[192, 185, 4, 187, 101],⟨areaIndex (2,4,6),true,(146293/1000000)⟩⟩, .regular ⟨.polynomial 46,[22, 9, 196, 184, 20],⟨areaIndex (1,5,8),true,(171229/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(171229/1000000)⟩, ⟨areaIndex (2,4,6),true,(146293/1000000)⟩, ⟨areaIndex (1,2,8),true,(35417/200000)⟩,
   ⟨areaIndex (3,8,9),true,(146003/500000)⟩, ⟨areaIndex (2,5,9),true,(323877/1000000)⟩, ⟨areaIndex (2,3,8),true,(158937/500000)⟩,
   ⟨areaIndex (2,3,6),true,(4217/12500)⟩, ⟨areaIndex (3,5,7),false,(117409/250000)⟩, ⟨areaIndex (1,5,8),false,(35251/62500)⟩,
   ⟨areaIndex (2,3,5),true,(702609/1000000)⟩, ⟨areaIndex (5,7,8),true,(102759/1000000)⟩, ⟨areaIndex (2,7,8),true,(65937/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[198, 10, 197, 171, 8],⟨areaIndex (5,6,7),true,(8211/62500)⟩⟩, .regular ⟨.polynomial 12,[10, 169, 186, 25, 146],⟨areaIndex (3,5,8),true,(82917/500000)⟩⟩,
   .regular ⟨.polynomial 13,[203, 15, 199, 193, 9],⟨areaIndex (1,2,7),true,(102811/500000)⟩⟩, .regular ⟨.polynomial 13,[204, 16, 200, 194, 145],⟨areaIndex (3,5,7),true,(95047/500000)⟩⟩,
   .regular ⟨.polynomial 19,[201, 194, 32, 30, 200, 195, 107],⟨areaIndex (1,7,9),true,(101029/500000)⟩⟩, .regular ⟨.polynomial 51,[34, 9, 8, 28, 30, 190, 108],⟨areaIndex (1,8,9),true,(107733/500000)⟩⟩,
   .regular ⟨.polynomial 47,[229, 174, 219, 202, 93, 30, 165],⟨areaIndex (1,3,8),true,(69903/500000)⟩⟩, .regular ⟨.polynomial 25,[188, 189, 196, 184, 16, 179, 109],⟨areaIndex (5,7,9),true,(138611/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[221, 27, 6],⟨areaIndex (0,3,5),true,(76369/200000)⟩⟩, .regular ⟨.polynomial 28,[6, 210, 200],⟨areaIndex (1,2,3),true,(195811/500000)⟩⟩,
   .regular ⟨.polynomial 29,[211, 5, 187],⟨areaIndex (1,3,9),true,(194029/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 188, 3],⟨areaIndex (3,5,9),true,(84341/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(84341/200000)⟩, ⟨areaIndex (1,3,9),true,(194029/500000)⟩, ⟨areaIndex (1,2,3),true,(195811/500000)⟩,
   ⟨areaIndex (0,3,5),true,(76369/200000)⟩, ⟨areaIndex (5,7,9),true,(138611/1000000)⟩, ⟨areaIndex (1,3,8),true,(69903/500000)⟩,
   ⟨areaIndex (1,8,9),true,(107733/500000)⟩, ⟨areaIndex (1,7,9),true,(101029/500000)⟩, ⟨areaIndex (3,5,7),true,(95047/500000)⟩,
   ⟨areaIndex (1,2,7),true,(102811/500000)⟩, ⟨areaIndex (3,5,8),true,(82917/500000)⟩, ⟨areaIndex (5,6,7),true,(8211/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 38,[2],⟨areaIndex (1,2,5),true,(195811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[175, 11, 32, 226, 28, 214, 210],⟨areaIndex (1,7,8),true,(40521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[172, 205, 215, 11, 1, 117],⟨areaIndex (2,5,7),false,(305717/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[172, 203, 214, 17, 10, 197, 187],⟨areaIndex (7,8,9),true,(13259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[171, 32, 215, 9, 237, 7, 227],⟨areaIndex (0,5,8),true,(123037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[113, 16, 212, 215, 221, 21, 199],⟨areaIndex (2,6,9),true,(118907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[114, 28, 4, 18, 222, 22, 200],⟨areaIndex (2,8,9),true,(138153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[168, 187, 13, 19, 222, 200, 127],⟨areaIndex (3,4,8),true,(46273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[123, 16, 33, 211, 244, 243, 241],⟨areaIndex (0,1,7),true,(12271/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[166, 189, 2, 206, 30, 9],⟨areaIndex (3,5,8),true,(33173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[166, 194, 199, 158, 31, 211, 26],⟨areaIndex (2,5,7),true,(344621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[167, 195, 200, 159, 29, 24, 5],⟨areaIndex (2,6,7),true,(3037/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(3037/20000)⟩, ⟨areaIndex (2,5,7),true,(344621/1000000)⟩, ⟨areaIndex (3,5,8),true,(33173/200000)⟩,
   ⟨areaIndex (0,1,7),true,(12271/100000)⟩, ⟨areaIndex (3,4,8),true,(46273/250000)⟩, ⟨areaIndex (2,8,9),true,(138153/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(118907/1000000)⟩, ⟨areaIndex (0,5,8),true,(123037/1000000)⟩, ⟨areaIndex (7,8,9),true,(13259/125000)⟩,
   ⟨areaIndex (2,5,7),false,(305717/500000)⟩, ⟨areaIndex (1,7,8),true,(40521/250000)⟩, ⟨areaIndex (1,2,5),true,(195811/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[168, 196, 201, 160, 29, 212, 5],⟨areaIndex (2,7,8),true,(33011/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[169, 197, 202, 161, 3, 199, 193],⟨areaIndex (5,7,8),true,(25691/250000)⟩⟩,
   .regular ⟨.polynomial 41,[204, 0],⟨areaIndex (2,3,5),true,(351307/500000)⟩⟩, .regular ⟨.polynomial 53,[240, 10, 5],⟨areaIndex (0,3,5),true,(190951/500000)⟩⟩,
   .regular ⟨.polynomial 42,[124, 14, 2],⟨areaIndex (1,5,8),false,(281959/500000)⟩⟩, .regular ⟨.polynomial 1,[132, 220, 6],⟨areaIndex (3,5,7),false,(469379/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[221, 6, 209],⟨areaIndex (2,3,6),true,(6757/20000)⟩⟩, .regular ⟨.polynomial 44,[222, 6, 209],⟨areaIndex (2,3,8),true,(79511/250000)⟩⟩,
   .regular ⟨.polynomial 45,[217, 13, 200],⟨areaIndex (2,5,9),true,(324153/1000000)⟩⟩, .regular ⟨.polynomial 49,[211, 210, 17],⟨areaIndex (3,8,9),true,(36509/125000)⟩⟩,
   .regular ⟨.polynomial 4,[228, 221, 3, 223, 137],⟨areaIndex (2,4,6),true,(36611/250000)⟩⟩, .regular ⟨.polynomial 46,[22, 9, 232, 220, 20],⟨areaIndex (1,5,8),true,(85689/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(85689/500000)⟩, ⟨areaIndex (2,4,6),true,(36611/250000)⟩, ⟨areaIndex (3,8,9),true,(36509/125000)⟩,
   ⟨areaIndex (2,5,9),true,(324153/1000000)⟩, ⟨areaIndex (2,3,8),true,(79511/250000)⟩, ⟨areaIndex (2,3,6),true,(6757/20000)⟩,
   ⟨areaIndex (3,5,7),false,(469379/1000000)⟩, ⟨areaIndex (1,5,8),false,(281959/500000)⟩, ⟨areaIndex (0,3,5),true,(190951/500000)⟩,
   ⟨areaIndex (2,3,5),true,(351307/500000)⟩, ⟨areaIndex (5,7,8),true,(25691/250000)⟩, ⟨areaIndex (2,7,8),true,(33011/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 10,[234, 10, 233, 207, 7],⟨areaIndex (5,6,7),true,(657/5000)⟩⟩, .regular ⟨.polynomial 13,[238, 14, 234, 228, 7],⟨areaIndex (1,2,7),true,(102893/500000)⟩⟩,
   .regular ⟨.polynomial 13,[239, 15, 235, 229, 180],⟨areaIndex (3,5,7),true,(190141/1000000)⟩⟩, .regular ⟨.polynomial 51,[32, 6, 5, 26, 28, 224, 142],⟨areaIndex (1,8,9),true,(43173/200000)⟩⟩,
   .regular ⟨.polynomial 47,[263, 208, 253, 236, 127, 28, 199],⟨areaIndex (1,3,8),true,(13983/100000)⟩⟩, .regular ⟨.polynomial 28,[3, 242, 232],⟨areaIndex (1,2,3),true,(195893/500000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 219, 34],⟨areaIndex (3,5,9),true,(52719/125000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (1,2,5),true,(195893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[206, 22, 27, 257, 23, 245, 241],⟨areaIndex (1,7,8),true,(162103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[203, 236, 246, 7, 1, 148],⟨areaIndex (2,5,7),false,(152853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[201, 26, 245, 5, 267, 18, 257],⟨areaIndex (0,5,8),true,(123043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[143, 10, 242, 245, 251, 14, 229],⟨areaIndex (2,6,9),true,(59469/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(59469/500000)⟩, ⟨areaIndex (0,5,8),true,(123043/1000000)⟩, ⟨areaIndex (2,5,7),false,(152853/250000)⟩,
   ⟨areaIndex (1,7,8),true,(162103/1000000)⟩, ⟨areaIndex (1,2,5),true,(195893/500000)⟩, ⟨areaIndex (3,5,9),true,(52719/125000)⟩,
   ⟨areaIndex (1,2,3),true,(195893/500000)⟩, ⟨areaIndex (1,3,8),true,(13983/100000)⟩, ⟨areaIndex (1,8,9),true,(43173/200000)⟩,
   ⟨areaIndex (3,5,7),true,(190141/1000000)⟩, ⟨areaIndex (1,2,7),true,(102893/500000)⟩, ⟨areaIndex (5,6,7),true,(657/5000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[144, 22, 3, 12, 252, 15, 230],⟨areaIndex (2,8,9),true,(34553/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[198, 217, 9, 13, 252, 230, 157],⟨areaIndex (3,4,8),true,(23141/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[153, 11, 27, 241, 274, 273, 271],⟨areaIndex (0,1,7),true,(30683/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[5, 25, 26, 236, 7, 248],⟨areaIndex (1,5,8),true,(42853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[197, 220, 3, 237, 25, 9],⟨areaIndex (3,5,8),true,(10367/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[197, 225, 230, 189, 26, 242, 20],⟨areaIndex (2,5,7),true,(86169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[198, 226, 231, 190, 23, 19, 6],⟨areaIndex (2,6,7),true,(151959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[199, 227, 232, 191, 23, 243, 6],⟨areaIndex (2,7,8),true,(66039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[200, 228, 233, 192, 3, 230, 224],⟨areaIndex (5,7,8),true,(20553/200000)⟩⟩, .regular ⟨.polynomial 41,[235, 0],⟨areaIndex (2,3,5),true,(140523/200000)⟩⟩,
   .regular ⟨.polynomial 53,[271, 11, 5],⟨areaIndex (0,3,5),true,(76383/200000)⟩⟩, .regular ⟨.polynomial 42,[155, 14, 2],⟨areaIndex (1,5,8),false,(281949/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(281949/500000)⟩, ⟨areaIndex (0,3,5),true,(76383/200000)⟩, ⟨areaIndex (2,3,5),true,(140523/200000)⟩,
   ⟨areaIndex (5,7,8),true,(20553/200000)⟩, ⟨areaIndex (2,7,8),true,(66039/500000)⟩, ⟨areaIndex (2,6,7),true,(151959/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(86169/250000)⟩, ⟨areaIndex (3,5,8),true,(10367/62500)⟩, ⟨areaIndex (1,5,8),true,(42853/250000)⟩,
   ⟨areaIndex (0,1,7),true,(30683/250000)⟩, ⟨areaIndex (3,4,8),true,(23141/125000)⟩, ⟨areaIndex (2,8,9),true,(34553/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 1,[163, 251, 6],⟨areaIndex (3,5,7),false,(117331/250000)⟩⟩, .regular ⟨.polynomial 43,[252, 6, 240],⟨areaIndex (2,3,6),true,(337959/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[253, 6, 240],⟨areaIndex (2,3,8),true,(159039/500000)⟩⟩, .regular ⟨.polynomial 45,[248, 14, 231],⟨areaIndex (2,5,9),true,(81053/250000)⟩⟩,
   .regular ⟨.polynomial 4,[258, 251, 2, 253, 167],⟨areaIndex (2,4,6),true,(73239/500000)⟩⟩, .regular ⟨.polynomial 10,[263, 8, 262, 236, 5],⟨areaIndex (5,6,7),true,(26281/200000)⟩⟩,
   .regular ⟨.polynomial 13,[267, 12, 263, 257, 5],⟨areaIndex (1,2,7),true,(205821/1000000)⟩⟩, .regular ⟨.polynomial 13,[268, 13, 264, 258, 209],⟨areaIndex (3,5,7),true,(190151/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[291, 236, 281, 264, 155, 25, 227],⟨areaIndex (1,3,8),true,(34959/250000)⟩⟩, .regular ⟨.polynomial 28,[2, 270, 260],⟨areaIndex (1,2,3),true,(391821/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 247, 62],⟨areaIndex (3,5,9),true,(210881/500000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (1,2,5),true,(391821/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(391821/1000000)⟩, ⟨areaIndex (3,5,9),true,(210881/500000)⟩, ⟨areaIndex (1,2,3),true,(391821/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(34959/250000)⟩, ⟨areaIndex (3,5,7),true,(190151/1000000)⟩, ⟨areaIndex (1,2,7),true,(205821/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(26281/200000)⟩, ⟨areaIndex (2,4,6),true,(73239/500000)⟩, ⟨areaIndex (2,5,9),true,(81053/250000)⟩,
   ⟨areaIndex (2,3,8),true,(159039/500000)⟩, ⟨areaIndex (2,3,6),true,(337959/1000000)⟩, ⟨areaIndex (3,5,7),false,(117331/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[234, 19, 25, 285, 21, 273, 269],⟨areaIndex (1,7,8),true,(40527/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[231, 264, 274, 6, 1, 176],⟨areaIndex (2,5,7),false,(38213/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[229, 24, 273, 5, 295, 15, 285],⟨areaIndex (0,5,8),true,(30761/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[171, 9, 270, 273, 279, 11, 257],⟨areaIndex (2,6,9),true,(23789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[172, 19, 3, 24, 172],⟨areaIndex (1,5,8),false,(563893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[173, 20, 4, 25, 281, 13, 259],⟨areaIndex (2,8,9),true,(5529/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[181, 10, 24, 269, 302, 301, 299],⟨areaIndex (0,1,7),true,(122737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[5, 22, 23, 264, 7, 276],⟨areaIndex (1,5,8),true,(171419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[225, 248, 2, 265, 22, 9],⟨areaIndex (3,5,8),true,(82937/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[225, 253, 258, 217, 23, 270, 17],⟨areaIndex (2,5,7),true,(21543/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[226, 254, 259, 218, 20, 17, 6],⟨areaIndex (2,6,7),true,(151983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[227, 255, 260, 219, 20, 271, 5],⟨areaIndex (2,7,8),true,(26417/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(26417/200000)⟩, ⟨areaIndex (2,6,7),true,(151983/1000000)⟩, ⟨areaIndex (2,5,7),true,(21543/62500)⟩,
   ⟨areaIndex (3,5,8),true,(82937/500000)⟩, ⟨areaIndex (1,5,8),true,(171419/1000000)⟩, ⟨areaIndex (0,1,7),true,(122737/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(5529/40000)⟩, ⟨areaIndex (1,5,8),false,(563893/1000000)⟩, ⟨areaIndex (2,6,9),true,(23789/200000)⟩,
   ⟨areaIndex (0,5,8),true,(30761/250000)⟩, ⟨areaIndex (2,5,7),false,(38213/62500)⟩, ⟨areaIndex (1,7,8),true,(40527/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 1,[187, 275, 2],⟨areaIndex (3,5,7),false,(7333/15625)⟩⟩, .regular ⟨.polynomial 43,[276, 2, 264],⟨areaIndex (2,3,6),true,(337983/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[277, 2, 264],⟨areaIndex (2,3,8),true,(63617/200000)⟩⟩, .regular ⟨.polynomial 45,[272, 9, 255],⟨areaIndex (2,5,9),true,(12969/40000)⟩⟩,
   .regular ⟨.polynomial 4,[282, 275, 2, 277, 191],⟨areaIndex (2,4,6),true,(29297/200000)⟩⟩, .regular ⟨.polynomial 10,[287, 32, 286, 260, 12],⟨areaIndex (5,6,7),true,(65703/500000)⟩⟩,
   .regular ⟨.polynomial 13,[291, 8, 287, 281, 5],⟨areaIndex (1,2,7),true,(51457/250000)⟩⟩, .regular ⟨.polynomial 28,[0, 292, 282],⟨areaIndex (1,2,3),true,(97957/250000)⟩⟩,
   .regular ⟨.polynomial 38,[0],⟨areaIndex (1,2,5),true,(97957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,7,9, true⟩,[256, 4, 303, 309, 158, 275, 265],⟨areaIndex (6,7,9),true,(112859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[256, 13, 19, 307, 15, 295, 291],⟨areaIndex (1,7,8),true,(162109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[191, 5, 290, 293, 299, 7, 277],⟨areaIndex (2,6,9),true,(59473/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(59473/500000)⟩, ⟨areaIndex (1,7,8),true,(162109/1000000)⟩, ⟨areaIndex (6,7,9),true,(112859/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(97957/250000)⟩, ⟨areaIndex (1,2,3),true,(97957/250000)⟩, ⟨areaIndex (1,2,7),true,(51457/250000)⟩,
   ⟨areaIndex (5,6,7),true,(65703/500000)⟩, ⟨areaIndex (2,4,6),true,(29297/200000)⟩, ⟨areaIndex (2,5,9),true,(12969/40000)⟩,
   ⟨areaIndex (2,3,8),true,(63617/200000)⟩, ⟨areaIndex (2,3,6),true,(337983/1000000)⟩, ⟨areaIndex (3,5,7),false,(7333/15625)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[192, 39, 1, 16, 300, 8, 278],⟨areaIndex (2,8,9),true,(34557/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[241, 269, 274, 233, 11, 8, 1],⟨areaIndex (2,6,7),true,(37997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[242, 270, 275, 234, 11, 286, 1],⟨areaIndex (2,7,8),true,(132087/1000000)⟩⟩, .regular ⟨.polynomial 43,[290, 1, 278],⟨areaIndex (2,3,6),true,(84497/250000)⟩⟩,
   .regular ⟨.polynomial 44,[291, 1, 278],⟨areaIndex (2,3,8),true,(318087/1000000)⟩⟩, .regular ⟨.polynomial 45,[286, 4, 269],⟨areaIndex (2,5,9),true,(81057/250000)⟩⟩,
   .regular ⟨.polynomial 54,[281, 279, 8],⟨areaIndex (3,6,9),true,(298859/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 288, 10, 2, 206],⟨areaIndex (1,2,8),true,(177591/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[298, 291, 4, 293, 207],⟨areaIndex (2,4,6),true,(146487/1000000)⟩⟩, .regular ⟨.polynomial 19,[302, 295, 97, 13, 301, 296, 208],⟨areaIndex (1,7,9),true,(1011/5000)⟩⟩,
   .regular ⟨.polynomial 29,[307, 0, 283],⟨areaIndex (1,3,9),true,(1941/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[264, 295, 306, 3, 1, 289, 279],⟨areaIndex (7,8,9),true,(106089/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(106089/1000000)⟩, ⟨areaIndex (1,3,9),true,(1941/5000)⟩, ⟨areaIndex (1,7,9),true,(1011/5000)⟩,
   ⟨areaIndex (2,4,6),true,(146487/1000000)⟩, ⟨areaIndex (1,2,8),true,(177591/1000000)⟩, ⟨areaIndex (3,6,9),true,(298859/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(81057/250000)⟩, ⟨areaIndex (2,3,8),true,(318087/1000000)⟩, ⟨areaIndex (2,3,6),true,(84497/250000)⟩,
   ⟨areaIndex (2,7,8),true,(132087/1000000)⟩, ⟨areaIndex (2,6,7),true,(37997/250000)⟩, ⟨areaIndex (2,8,9),true,(34557/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[204, 18, 303, 306, 312, 6, 290],⟨areaIndex (2,6,9),true,(118947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[253, 281, 286, 245, 9, 4, 0],⟨areaIndex (2,6,7),true,(15199/100000)⟩⟩,
   .regular ⟨.polynomial 43,[301, 0, 289],⟨areaIndex (2,3,6),true,(33799/100000)⟩⟩, .regular ⟨.polynomial 49,[289, 288, 3],⟨areaIndex (3,8,9),true,(292089/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(292089/1000000)⟩, ⟨areaIndex (2,3,6),true,(33799/100000)⟩, ⟨areaIndex (2,6,7),true,(15199/100000)⟩,
   ⟨areaIndex (2,6,9),true,(118947/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(1941/5000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (2,3,6),true,(33799/100000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,6,9),true,(298859/1000000)⟩, ⟨areaIndex (3,8,9),true,(292089/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmStage0
