module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(670983/1000000)), ((21139/200000),(201211/500000)), ((476753/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((244223/1000000),(879761/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((102723/250000),(881851/1000000)), ((194037/1000000),(683183/1000000)), ((21133/200000),(634509/1000000)), ((264237/1000000),(853673/1000000)), ((71/100),(1)), ((119863/1000000),(276179/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(551209623587/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(410838519339/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(730807544799/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(411867073839/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(955661971/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(27428144323/31250000000)⟩, ⟨areaIndex (1,4,5),false,(879761/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(774310207257/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(110169916099/125000000000)⟩,
   ⟨areaIndex (0,1,3),false,(382980716587/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (551209623587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (410838519339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (730807544799/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (411867073839/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955661971/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (27428144323/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (879761/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (774310207257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (110169916099/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (382980716587/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 8 4 5 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 3 4 5 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 3 1 4 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 7 0 1 4 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 8 0 1 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 4 8 1 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 8 0 4 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 5 9 1 2 3 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 8 3 4 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 1 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,4,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,7,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (4,5,7,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (4,7,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[(0,5,7),(5,7,9)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(0,5,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-1023/1000),[(4,8,9)]), ((1023/1000),[(2,4,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 8) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,1,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,3,4) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (1,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (3,8,9) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (4,8,9) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (5,7,9) 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨4,2,5,8,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .plucker ⟨9,1,2,4,8⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 0 2 1 4 8 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 0 4 1 2 5 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 0 4 1 5 8 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 0 4 2 3 5 9

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 0 8 1 2 5 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 0 8 2 4 5 9

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .six 0 8 3 4 5 9

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 0 9 4 5 7 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 1 2 0 4 8 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 1 4 0 5 8 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 1 5 0 2 8 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 1 5 0 4 8 9

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 1 8 2 4 5 9

def clause101 : Clause := [(relation101.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hbox hs,
   clause45_holds S hbox hs,
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 22],⟨areaIndex (4,7,8),false,(55457/250000)⟩⟩, .regular ⟨.polynomial 1,[14, 53, 25],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 53, 25],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 27, 24],⟨areaIndex (4,5,7),false,(224839/500000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 54, 63, 60, 21],⟨areaIndex (0,1,9),true,(102669/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 51, 63, 53, 23],⟨areaIndex (1,2,5),true,(5373/50000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 44, 53, 46, 17],⟨areaIndex (2,5,9),true,(537/5000)⟩⟩, .regular ⟨.polynomial 7,[55, 39, 53, 48, 12],⟨areaIndex (1,3,4),true,(102043/500000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 47, 53, 48, 19],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 9,[62, 33, 61, 34, 22],⟨areaIndex (4,5,7),true,(114911/500000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 50, 65, 4, 19],⟨areaIndex (0,2,5),true,(95461/1000000)⟩⟩, .regular ⟨.polynomial 11,[69, 39, 66, 53, 20],⟨areaIndex (0,5,9),true,(131299/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(131299/1000000)⟩, ⟨areaIndex (0,2,5),true,(95461/1000000)⟩, ⟨areaIndex (4,5,7),true,(114911/500000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,4),true,(102043/500000)⟩, ⟨areaIndex (2,5,9),true,(537/5000)⟩,
   ⟨areaIndex (1,2,5),true,(5373/50000)⟩, ⟨areaIndex (0,1,9),true,(102669/1000000)⟩, ⟨areaIndex (4,5,7),false,(224839/500000)⟩,
   ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩, ⟨areaIndex (4,7,8),false,(55457/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 32, 54, 41, 14],⟨areaIndex (1,5,8),true,(48019/500000)⟩⟩, .regular ⟨.polynomial 13,[53, 35, 47, 4, 16],⟨areaIndex (3,5,8),true,(22097/200000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 34, 7, 0, 16],⟨areaIndex (2,5,8),true,(18771/200000)⟩⟩, .regular ⟨.polynomial 15,[5, 35, 40, 37, 15],⟨areaIndex (4,5,8),true,(155867/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 37, 51, 40, 12],⟨areaIndex (2,7,9),true,(57701/500000)⟩⟩, .regular ⟨.polynomial 17,[71, 40, 68, 43, 14],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 40, 67, 2, 17],⟨areaIndex (0,5,8),true,(20867/200000)⟩⟩, .regular ⟨.polynomial 19,[14, 55, 69, 66, 25],⟨areaIndex (0,2,9),true,(106171/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[70, 41, 8, 44, 21],⟨areaIndex (0,7,9),true,(62627/250000)⟩⟩, .regular ⟨.polynomial 21,[68, 46, 63, 57, 27],⟨areaIndex (2,5,9),true,(148123/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 43, 50, 46, 23],⟨areaIndex (3,7,9),true,(110127/1000000)⟩⟩, .regular ⟨.polynomial 23,[44, 74, 47, 4, 48, 72, 19],⟨areaIndex (0,8,9),true,(27851/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(27851/125000)⟩, ⟨areaIndex (3,7,9),true,(110127/1000000)⟩, ⟨areaIndex (2,5,9),true,(148123/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(62627/250000)⟩, ⟨areaIndex (0,2,9),true,(106171/1000000)⟩, ⟨areaIndex (0,5,8),true,(20867/200000)⟩,
   ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (2,7,9),true,(57701/500000)⟩, ⟨areaIndex (4,5,8),true,(155867/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(18771/200000)⟩, ⟨areaIndex (3,5,8),true,(22097/200000)⟩, ⟨areaIndex (1,5,8),true,(48019/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45, 16, 48, 70, 49, 69, 32],⟨areaIndex (4,5,7),true,(252643/1000000)⟩⟩, .regular ⟨.polynomial 25,[69, 63, 50, 73, 67, 66, 30],⟨areaIndex (1,4,9),true,(298263/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 3, 76, 71, 21, 57, 32],⟨areaIndex (0,3,7),true,(5971/50000)⟩⟩, .regular ⟨.polynomial 27,[86, 53, 1, 81, 22, 9, 40],⟨areaIndex (1,3,8),true,(131871/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 12, 68, 71, 22, 10, 37],⟨areaIndex (2,4,8),true,(15023/125000)⟩⟩, .regular ⟨.polynomial 29,[81, 49, 53, 10, 79, 51, 27],⟨areaIndex (4,5,8),true,(7887/40000)⟩⟩,
   .regular ⟨.polynomial 30,[78, 51, 69, 72, 75, 8, 32],⟨areaIndex (1,2,7),true,(139341/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 50, 56, 58, 61, 53, 33],⟨areaIndex (4,7,8),true,(100527/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[80, 53, 78, 15, 26, 9, 37],⟨areaIndex (1,7,9),true,(167021/1000000)⟩⟩, .regular ⟨.polynomial 33,[87, 84, 15],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 34,[85, 83, 2],⟨areaIndex (0,4,7),true,(286527/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 84, 57],⟨areaIndex (0,5,7),true,(58067/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(58067/200000)⟩, ⟨areaIndex (0,4,7),true,(286527/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩,
   ⟨areaIndex (1,7,9),true,(167021/1000000)⟩, ⟨areaIndex (4,7,8),true,(100527/1000000)⟩, ⟨areaIndex (1,2,7),true,(139341/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(7887/40000)⟩, ⟨areaIndex (2,4,8),true,(15023/125000)⟩, ⟨areaIndex (1,3,8),true,(131871/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5971/50000)⟩, ⟨areaIndex (1,4,9),true,(298263/1000000)⟩, ⟨areaIndex (4,5,7),true,(252643/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[5, 81, 75],⟨areaIndex (1,2,3),true,(325341/1000000)⟩⟩, .regular ⟨.polynomial 37,[80, 24, 7],⟨areaIndex (1,4,5),true,(386213/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 23, 8],⟨areaIndex (2,4,5),true,(205607/500000)⟩⟩, .regular ⟨.polynomial 39,[76, 22, 63],⟨areaIndex (2,4,9),true,(150701/500000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 73, 62],⟨areaIndex (2,5,7),true,(55971/200000)⟩⟩, .regular ⟨.polynomial 41,[68, 18, 60],⟨areaIndex (3,8,9),true,(296127/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 43, 66],⟨areaIndex (5,7,9),false,(95207/200000)⟩⟩, .regular ⟨.polynomial 43,[11, 67, 62],⟨areaIndex (4,8,9),true,(286527/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[5],⟨areaIndex (2,4,9),false,(294393/500000)⟩⟩, .regular ⟨.polynomial 44,[5],⟨areaIndex (2,4,5),false,(349299/500000)⟩⟩,
   .regular ⟨.polynomial 45,[71],⟨areaIndex (2,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 46,[72],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (2,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(349299/500000)⟩,
   ⟨areaIndex (2,4,9),false,(294393/500000)⟩, ⟨areaIndex (4,8,9),true,(286527/1000000)⟩, ⟨areaIndex (5,7,9),false,(95207/200000)⟩,
   ⟨areaIndex (3,8,9),true,(296127/1000000)⟩, ⟨areaIndex (2,5,7),true,(55971/200000)⟩, ⟨areaIndex (2,4,9),true,(150701/500000)⟩,
   ⟨areaIndex (2,4,5),true,(205607/500000)⟩, ⟨areaIndex (1,4,5),true,(386213/1000000)⟩, ⟨areaIndex (1,2,3),true,(325341/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[78],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 47,[81],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[78],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩, .support 48 ⟨areaIndex (0,5,7), areaIndex (5,7,9), areaIndex (0,5,9), (1023/1000)⟩ [15, 8] ⟨areaIndex (0,5,9),true,(4851/31250)⟩,
   .support 49 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (1023/1000)⟩ [8, 7] ⟨areaIndex (2,4,8),true,(7601/62500)⟩, .regular ⟨.polynomial 50,[16],⟨areaIndex (1,2,5),true,(325341/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[86],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,5, false⟩,[70, 32, 34, 28, 71, 67],⟨areaIndex (0,5,7),false,(756999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[71, 33, 35, 29, 116, 19, 103],⟨areaIndex (1,2,7),true,(166943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,2,5, false⟩,[70, 81, 36, 22, 46, 11, 10],⟨areaIndex (2,5,7),false,(121721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[71, 82, 37, 23, 6, 9],⟨areaIndex (5,7,9),false,(431311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[3, 81, 108, 40, 25, 91, 90],⟨areaIndex (3,4,8),true,(116971/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(116971/1000000)⟩, ⟨areaIndex (5,7,9),false,(431311/1000000)⟩, ⟨areaIndex (2,5,7),false,(121721/250000)⟩,
   ⟨areaIndex (1,2,7),true,(166943/1000000)⟩, ⟨areaIndex (0,5,7),false,(756999/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(325341/1000000)⟩, ⟨areaIndex (2,4,8),true,(7601/62500)⟩, ⟨areaIndex (0,5,9),true,(4851/31250)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[68, 37, 27, 105, 119, 26, 110],⟨areaIndex (0,4,7),true,(41999/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[69, 38, 28, 106, 118, 115, 37],⟨areaIndex (0,7,8),true,(110149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,3,5, false⟩,[70, 39, 29, 107, 108, 90],⟨areaIndex (3,5,7),true,(186501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[71, 40, 30, 108, 106, 3, 19],⟨areaIndex (4,7,8),true,(24851/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[71, 34, 51, 107, 7, 101, 23],⟨areaIndex (2,7,8),true,(32331/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[72, 35, 52, 108, 110, 96, 2],⟨areaIndex (3,7,8),true,(25721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, true⟩,[11, 3, 25, 105, 70, 19],⟨areaIndex (2,7,9),false,(316323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[21, 37, 52, 14, 127, 126, 125],⟨areaIndex (0,1,8),true,(29497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,5, true⟩,[22, 38, 53, 15, 14, 30],⟨areaIndex (1,5,8),true,(4491/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,9, true⟩,[11, 91, 4, 54, 22, 2],⟨areaIndex (2,8,9),false,(253161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 92, 5, 55, 111, 102, 101],⟨areaIndex (3,4,8),true,(128527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[13, 93, 6, 56, 111, 8],⟨areaIndex (3,5,8),true,(2633/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(2633/15625)⟩, ⟨areaIndex (3,4,8),true,(128527/1000000)⟩, ⟨areaIndex (2,8,9),false,(253161/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4491/31250)⟩, ⟨areaIndex (0,1,8),true,(29497/250000)⟩, ⟨areaIndex (2,7,9),false,(316323/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(25721/250000)⟩, ⟨areaIndex (2,7,8),true,(32331/250000)⟩, ⟨areaIndex (4,7,8),true,(24851/200000)⟩,
   ⟨areaIndex (3,5,7),true,(186501/1000000)⟩, ⟨areaIndex (0,7,8),true,(110149/1000000)⟩, ⟨areaIndex (0,4,7),true,(41999/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,4,9, true⟩,[14, 94, 7, 57, 32, 97, 96],⟨areaIndex (4,8,9),true,(292441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, true⟩,[15, 95, 8, 58, 56, 94],⟨areaIndex (7,8,9),true,(96149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[24, 95, 51, 11, 23, 26],⟨areaIndex (3,4,7),false,(120161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[25, 95, 33, 3, 115, 53],⟨areaIndex (2,5,8),true,(56853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[26, 96, 34, 4, 25, 28],⟨areaIndex (3,4,8),false,(32829/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[27, 97, 35, 5, 27],⟨areaIndex (3,8,9),false,(841/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,9, true⟩,[0, 4, 55, 12, 82, 8],⟨areaIndex (2,7,9),false,(297999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,9, false⟩,[30, 100, 103, 54, 39, 57],⟨areaIndex (2,7,9),true,(31083/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,3,9, true⟩,[31, 101, 104, 55, 110, 108],⟨areaIndex (3,7,9),true,(114959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,9, true⟩,[22, 7, 101, 103, 34, 2],⟨areaIndex (2,8,9),false,(47659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[23, 8, 102, 104, 57, 107],⟨areaIndex (4,5,8),true,(51029/250000)⟩⟩, .regular ⟨.polynomial 52,[21, 9],⟨areaIndex (0,4,9),true,(178287/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(178287/250000)⟩, ⟨areaIndex (4,5,8),true,(51029/250000)⟩, ⟨areaIndex (2,8,9),false,(47659/200000)⟩,
   ⟨areaIndex (3,7,9),true,(114959/1000000)⟩, ⟨areaIndex (2,7,9),true,(31083/250000)⟩, ⟨areaIndex (2,7,9),false,(297999/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(841/1600)⟩, ⟨areaIndex (3,4,8),false,(32829/200000)⟩, ⟨areaIndex (2,5,8),true,(56853/500000)⟩,
   ⟨areaIndex (3,4,7),false,(120161/1000000)⟩, ⟨areaIndex (7,8,9),true,(96149/1000000)⟩, ⟨areaIndex (4,8,9),true,(292441/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[18, 106],⟨areaIndex (3,5,9),true,(351367/500000)⟩⟩, .regular ⟨.polynomial 0,[21, 107],⟨areaIndex (4,5,9),true,(144821/200000)⟩⟩,
   .regular ⟨.polynomial 0,[37, 108],⟨areaIndex (4,7,8),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 138, 130],⟨areaIndex (0,1,4),true,(75997/250000)⟩⟩,
   .regular ⟨.polynomial 55,[142, 139, 17],⟨areaIndex (0,3,4),true,(314527/1000000)⟩⟩, .regular ⟨.polynomial 1,[102, 28, 113],⟨areaIndex (0,7,9),false,(90229/200000)⟩⟩,
   .regular ⟨.polynomial 2,[103, 141, 17],⟨areaIndex (0,8,9),false,(61837/125000)⟩⟩, .regular ⟨.polynomial 56,[134, 22, 8],⟨areaIndex (1,4,5),true,(110207/250000)⟩⟩,
   .regular ⟨.polynomial 57,[39, 16, 9],⟨areaIndex (2,4,5),true,(219719/500000)⟩⟩, .regular ⟨.polynomial 58,[130, 13, 117],⟨areaIndex (2,4,9),true,(77583/250000)⟩⟩,
   .regular ⟨.polynomial 59,[28, 13, 20],⟨areaIndex (3,8,9),true,(39249/125000)⟩⟩, .regular ⟨.polynomial 60,[31, 119, 21],⟨areaIndex (4,8,9),true,(78351/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(78351/250000)⟩, ⟨areaIndex (3,8,9),true,(39249/125000)⟩, ⟨areaIndex (2,4,9),true,(77583/250000)⟩,
   ⟨areaIndex (2,4,5),true,(219719/500000)⟩, ⟨areaIndex (1,4,5),true,(110207/250000)⟩, ⟨areaIndex (0,8,9),false,(61837/125000)⟩,
   ⟨areaIndex (0,7,9),false,(90229/200000)⟩, ⟨areaIndex (0,3,4),true,(314527/1000000)⟩, ⟨areaIndex (0,1,4),true,(75997/250000)⟩,
   ⟨areaIndex (4,7,8),false,(187287/1000000)⟩, ⟨areaIndex (4,5,9),true,(144821/200000)⟩, ⟨areaIndex (3,5,9),true,(351367/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[118, 116, 22],⟨areaIndex (5,7,9),true,(282149/1000000)⟩⟩, .regular ⟨.polynomial 4,[157, 13, 9, 77, 114],⟨areaIndex (0,1,9),true,(111869/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[44, 4, 145, 5, 51],⟨areaIndex (1,2,4),true,(463501/1000000)⟩⟩, .regular ⟨.polynomial 62,[45, 5, 146, 6, 109],⟨areaIndex (2,5,9),true,(457/2500)⟩⟩,
   .regular ⟨.polynomial 63,[146, 19, 145, 15, 108],⟨areaIndex (3,5,7),true,(38363/200000)⟩⟩, .regular ⟨.polynomial 64,[142, 16, 105, 50, 46],⟨areaIndex (3,4,9),true,(131641/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[143, 36, 141, 31, 27],⟨areaIndex (2,3,8),true,(338359/1000000)⟩⟩, .regular ⟨.polynomial 66,[15, 144, 14, 4, 120],⟨areaIndex (1,3,4),true,(261637/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[15, 147, 155, 0, 27],⟨areaIndex (0,1,4),true,(163219/500000)⟩⟩, .regular ⟨.polynomial 68,[118, 59, 158, 11, 19],⟨areaIndex (0,2,4),false,(809277/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 20, 119, 55, 58],⟨areaIndex (0,4,5),true,(343427/1000000)⟩⟩, .regular ⟨.polynomial 69,[18, 21, 121, 59, 120],⟨areaIndex (3,4,5),true,(95011/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(95011/1000000)⟩, ⟨areaIndex (0,4,5),true,(343427/1000000)⟩, ⟨areaIndex (0,2,4),false,(809277/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(163219/500000)⟩, ⟨areaIndex (1,3,4),true,(261637/1000000)⟩, ⟨areaIndex (2,3,8),true,(338359/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(131641/1000000)⟩, ⟨areaIndex (3,5,7),true,(38363/200000)⟩, ⟨areaIndex (2,5,9),true,(457/2500)⟩,
   ⟨areaIndex (1,2,4),true,(463501/1000000)⟩, ⟨areaIndex (0,1,9),true,(111869/1000000)⟩, ⟨areaIndex (5,7,9),true,(282149/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[121, 31, 159, 6, 19],⟨areaIndex (4,8,9),false,(210201/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 133, 48, 23, 122],⟨areaIndex (4,5,7),true,(62543/200000)⟩⟩,
   .regular ⟨.polynomial 71,[11, 24, 18, 16, 64],⟨areaIndex (1,4,9),true,(676249/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 15, 154, 17, 117],⟨areaIndex (2,4,8),true,(99193/500000)⟩⟩,
   .regular ⟨.polynomial 73,[155, 26, 1, 29, 3],⟨areaIndex (1,4,5),true,(12213/25000)⟩⟩, .regular ⟨.polynomial 74,[67, 36, 1, 5, 154],⟨areaIndex (4,5,8),false,(6869/20000)⟩⟩,
   .regular ⟨.polynomial 75,[155, 28, 68, 66, 63],⟨areaIndex (2,4,9),true,(9669/25000)⟩⟩, .regular ⟨.polynomial 76,[3, 29, 0, 32, 69],⟨areaIndex (4,8,9),true,(39829/125000)⟩⟩,
   .regular ⟨.polynomial 77,[62, 30, 3, 16, 70],⟨areaIndex (1,5,9),true,(465049/1000000)⟩⟩, .regular ⟨.polynomial 78,[71, 67, 70, 66, 31],⟨areaIndex (2,3,5),false,(83807/100000)⟩⟩,
   .regular ⟨.polynomial 79,[17, 138, 33, 140, 59],⟨areaIndex (3,5,8),true,(48221/250000)⟩⟩, .regular ⟨.polynomial 15,[9, 139, 33, 141, 60],⟨areaIndex (4,5,8),true,(5589/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(5589/25000)⟩, ⟨areaIndex (3,5,8),true,(48221/250000)⟩, ⟨areaIndex (2,3,5),false,(83807/100000)⟩,
   ⟨areaIndex (1,5,9),true,(465049/1000000)⟩, ⟨areaIndex (4,8,9),true,(39829/125000)⟩, ⟨areaIndex (2,4,9),true,(9669/25000)⟩,
   ⟨areaIndex (4,5,8),false,(6869/20000)⟩, ⟨areaIndex (1,4,5),true,(12213/25000)⟩, ⟨areaIndex (2,4,8),true,(99193/500000)⟩,
   ⟨areaIndex (1,4,9),true,(676249/1000000)⟩, ⟨areaIndex (4,5,7),true,(62543/200000)⟩, ⟨areaIndex (4,8,9),false,(210201/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 80,[159, 56, 157, 54, 45],⟨areaIndex (2,7,8),true,(43949/250000)⟩⟩, .regular ⟨.polynomial 81,[158, 143, 0, 11, 63],⟨areaIndex (4,7,8),true,(130673/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[176, 165, 173, 94, 45],⟨areaIndex (0,1,8),true,(25481/200000)⟩⟩, .regular ⟨.polynomial 83,[177, 11, 174, 20, 46],⟨areaIndex (0,2,8),true,(38013/125000)⟩⟩,
   .regular ⟨.polynomial 84,[178, 4, 175, 5, 47],⟨areaIndex (0,5,8),true,(47189/200000)⟩⟩, .regular ⟨.polynomial 85,[179, 3, 176, 59, 48],⟨areaIndex (0,7,8),true,(66163/500000)⟩⟩,
   .regular ⟨.polynomial 17,[180, 10, 177, 31, 49],⟨areaIndex (0,8,9),true,(358427/1000000)⟩⟩, .regular ⟨.polynomial 17,[36, 50, 181, 11, 32],⟨areaIndex (0,4,8),false,(164237/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[30, 13, 44, 175, 134],⟨areaIndex (0,2,9),true,(124859/1000000)⟩⟩, .regular ⟨.polynomial 86,[0, 13, 2, 14, 47],⟨areaIndex (0,4,9),true,(74869/100000)⟩⟩,
   .regular ⟨.polynomial 86,[1, 14, 3, 15, 143],⟨areaIndex (2,8,9),true,(101353/500000)⟩⟩, .regular ⟨.polynomial 86,[144, 49, 2, 15, 16],⟨areaIndex (0,8,9),false,(54927/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(54927/125000)⟩, ⟨areaIndex (2,8,9),true,(101353/500000)⟩, ⟨areaIndex (0,4,9),true,(74869/100000)⟩,
   ⟨areaIndex (0,2,9),true,(124859/1000000)⟩, ⟨areaIndex (0,4,8),false,(164237/1000000)⟩, ⟨areaIndex (0,8,9),true,(358427/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(66163/500000)⟩, ⟨areaIndex (0,5,8),true,(47189/200000)⟩, ⟨areaIndex (0,2,8),true,(38013/125000)⟩,
   ⟨areaIndex (0,1,8),true,(25481/200000)⟩, ⟨areaIndex (4,7,8),true,(130673/1000000)⟩, ⟨areaIndex (2,7,8),true,(43949/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[179, 46, 15, 17, 85],⟨areaIndex (1,4,9),true,(50491/62500)⟩⟩, .regular ⟨.polynomial 21,[180, 47, 16, 18, 139],⟨areaIndex (2,5,9),true,(281649/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[140, 87, 181, 48, 19],⟨areaIndex (1,5,9),false,(520309/1000000)⟩⟩, .regular ⟨.polynomial 87,[141, 53, 182, 19, 20],⟨areaIndex (1,8,9),false,(464161/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[21, 51, 89, 88, 87],⟨areaIndex (2,3,9),true,(272927/1000000)⟩⟩, .regular ⟨.polynomial 89,[180, 8, 21, 197, 4, 13, 31],⟨areaIndex (1,8,9),true,(177267/500000)⟩⟩,
   .regular ⟨.polynomial 90,[84, 8, 4, 33, 185, 31, 3],⟨areaIndex (0,2,4),true,(88279/125000)⟩⟩, .regular ⟨.polynomial 91,[159, 34, 1, 32, 22, 190, 152],⟨areaIndex (1,5,8),true,(22197/100000)⟩⟩,
   .regular ⟨.polynomial 92,[55, 1, 6, 51, 3, 33, 22],⟨areaIndex (0,4,9),true,(809729/1000000)⟩⟩, .regular ⟨.polynomial 93,[87, 14, 7, 18, 188, 16, 6],⟨areaIndex (0,2,8),true,(335257/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[96, 10, 95, 14, 27, 17, 56],⟨areaIndex (0,2,8),false,(9183/25000)⟩⟩, .regular ⟨.polynomial 94,[97, 11, 96, 15, 57, 1, 28],⟨areaIndex (0,5,8),false,(295973/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(295973/1000000)⟩, ⟨areaIndex (0,2,8),false,(9183/25000)⟩, ⟨areaIndex (0,2,8),true,(335257/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(809729/1000000)⟩, ⟨areaIndex (1,5,8),true,(22197/100000)⟩, ⟨areaIndex (0,2,4),true,(88279/125000)⟩,
   ⟨areaIndex (1,8,9),true,(177267/500000)⟩, ⟨areaIndex (2,3,9),true,(272927/1000000)⟩, ⟨areaIndex (1,8,9),false,(464161/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(520309/1000000)⟩, ⟨areaIndex (2,5,9),true,(281649/1000000)⟩, ⟨areaIndex (1,4,9),true,(50491/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 95,[58, 198, 59, 195, 96, 0, 93],⟨areaIndex (0,8,9),true,(416921/1000000)⟩⟩, .regular ⟨.polynomial 95,[59, 199, 60, 196, 94, 13, 97],⟨areaIndex (0,5,8),true,(136739/500000)⟩⟩,
   .regular ⟨.polynomial 23,[49, 197, 170, 0, 60, 20, 14],⟨areaIndex (4,5,7),true,(83913/250000)⟩⟩, .regular ⟨.polynomial 96,[0, 2, 169, 6, 33, 57, 60],⟨areaIndex (0,5,9),true,(160981/500000)⟩⟩,
   .regular ⟨.polynomial 97,[199, 195, 32, 208, 3, 49, 161],⟨areaIndex (1,2,8),true,(52611/200000)⟩⟩, .regular ⟨.polynomial 98,[3, 16, 169, 44, 1, 192, 17],⟨areaIndex (1,4,5),true,(640013/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[19, 208, 5, 96, 21, 10, 7],⟨areaIndex (1,5,9),true,(496047/1000000)⟩⟩, .regular ⟨.polynomial 99,[8, 16, 6, 97, 22, 11, 20],⟨areaIndex (0,1,5),false,(27393/200000)⟩⟩,
   .regular ⟨.polynomial 100,[203, 1, 7, 2, 43, 0, 165],⟨areaIndex (1,5,8),true,(290167/1000000)⟩⟩, .regular ⟨.polynomial 101,[67, 4, 19, 196, 38, 0, 17],⟨areaIndex (2,4,5),true,(141717/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(141717/200000)⟩, ⟨areaIndex (1,5,8),true,(290167/1000000)⟩, ⟨areaIndex (0,1,5),false,(27393/200000)⟩,
   ⟨areaIndex (1,5,9),true,(496047/1000000)⟩, ⟨areaIndex (1,4,5),true,(640013/1000000)⟩, ⟨areaIndex (1,2,8),true,(52611/200000)⟩,
   ⟨areaIndex (0,5,9),true,(160981/500000)⟩, ⟨areaIndex (4,5,7),true,(83913/250000)⟩, ⟨areaIndex (0,5,8),true,(136739/500000)⟩,
   ⟨areaIndex (0,8,9),true,(416921/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 108)
    (index := areaIndex (2,4,5)) (low := (141717/200000))
    (high := (349299/500000)) hb13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpppmmStage0
